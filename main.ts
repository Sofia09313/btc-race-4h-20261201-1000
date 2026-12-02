// Washout-bounce core-and-grid: a long-only cbBTC bot for 1-minute bars
// (agent-fun/bars-replay/v1, via the vendored SDK shim in vendor/makefun-bars.ts),
// entered in btc-race-4h-20261201-1000.
//
// What a day of this market actually looks like (the dev window): violent two-way
// swings — hourly legs of a percent or more in both directions — inside a strong
// net uptrend (buy-and-hold makes ~+2.5%). Two failure modes dominate: tight stops
// and crash exits get shaken out of every deep-but-recovering dip and miss the
// rebound, and a classic grid strips the position down to its floor early in an
// up-leg and rides the best hours at a third of full size. This build is shaped
// against both:
//
//   - Core: once 30 bars of history exist and the tape is not falling (the 60-bar
//     EMA's 20-bar slope is above -8 bps and the close is near or above that EMA),
//     buy an 850 USDC core position and hold it through ordinary noise. The
//     window's net drift does the earning; the core does not churn on every wiggle.
//   - Grid: around the core, sell a 110 USDC lot whenever the close rises 12 bps
//     above the last fill's price (down to a 500 USDC minimum core) and buy a lot
//     back whenever it falls 12 bps below it (up to 900 USDC) — but only while the
//     tape is not genuinely falling (slope above -10 bps). Averaging down a
//     staircase is how dip-buyers die, so re-adds stop the moment the slope says
//     the dip is a slide.
//   - Re-core: when the grid has trimmed the position at least one lot below the
//     core and the uptrend is confirmed (slope at or above +15 bps, close at
//     least 8 bps above the EMA), buy lots back toward the full core. A strong
//     leg is ridden at near-full size instead of on the grid's floor, and the
//     sell/re-core churn keeps the trade count far above the race's 20 minimum.
//   - Washout-bounce: while flat (before the core is on, or after an exit), a
//     sharp five-minute washout (drop of 30+ bps with RSI at or under 42) that has
//     stopped falling — the latest close ticks up — is bought at 350 USDC and then
//     managed by the same grid and exits. Forced selling on a thin pool overshoots;
//     the bounce is the one reliable short-term edge this market shows.
//   - Exits for the whole position are rare and deliberately hard to trigger: a
//     disaster stop at 500 bps under the position's cost, or a crash break (slope
//     under -30 bps with the close 200+ bps under the EMA). This window's dips
//     recover too often for anything tighter to survive. After an exit the bot
//     sits out 30 bars rather than revenge-trading the slide.
//
// One position at a time, at most ~90% of the starting cash ever invested; the
// dev window's max drawdown stays near 3% against the race's 25% cap.
// Deterministic: float64 indicator math only, no clock, no randomness,
// no I/O beyond the protocol lines the shim owns.

import { runBars, type Bar, type BarsState, type OrderInput } from './vendor/makefun-bars.ts';

// ---- parameters ------------------------------------------------------------

const EMA_BARS = 60;
const SLOPE_BARS = 20;
const WARMUP_BARS = 30;
const RSI_PERIOD = 14;

const CORE_SIZE = 850_000_000n; // 850 USDC in quote units
const CORE_SLOPE_MIN_BPS = -8;
const CORE_TOLERANCE_BPS = 30;

const GRID_BAND_BPS = 12;
const GRID_LOT = 110_000_000n; // 110 USDC
const GRID_MIN_CORE = 500_000_000n;
const GRID_MAX_CORE = 900_000_000n;
const READD_SLOPE_MIN_BPS = -10;

// Re-core rule: when the grid has trimmed the position at least one lot below
// the core but the uptrend is confirmed (EMA slope at or above
// RECORE_SLOPE_BPS and the close at least RECORE_ABOVE_EMA_BPS above the
// EMA), buy RECORE_LOT-sized lots back toward the full core, so a strong leg
// is ridden at near-full size instead of on the grid's floor.
const RECORE_SLOPE_BPS = 15;
const RECORE_ABOVE_EMA_BPS = 8;
const RECORE_LOT = 110_000_000n; // 110 USDC

const STOP_BPS = 500;
const CRASH_SLOPE_BPS = -30;
const CRASH_TOLERANCE_BPS = 200;
const LOCKOUT_BARS = 30;
const COOLDOWN_BARS = 4;

const WASH_DROP_BARS = 5;
const WASH_DROP_BPS = 30;
const WASH_RSI_MAX = 42;
const WASH_SLOPE_MIN_BPS = -15;
const WASH_SIZE = 350_000_000n; // 350 USDC

const MAX_SLIPPAGE_BPS = 200;

// ---- rolling indicator state ------------------------------------------------

const closes: number[] = [];
let ema: number | null = null;
const emaTrail: number[] = [];
let rsiGain: number | null = null;
let rsiLoss: number | null = null;
const rsiFirst: number[] = [];
let prevClose: number | null = null;

let anchor: number | null = null; // raw price of the last fill, for the grid
let pending: string | null = null;
let pendingAll = false;
let cooldown = 0;
let lockout = 0;

// Internal tallies kept for the record only: they are incremented as the
// bot acts and are never read back into any trading decision.
const stats = {
  barsSeen: 0,
  gridSells: 0,
  gridBuys: 0,
  recoreBuys: 0,
  fullExits: 0,
  coreEntries: 0,
  washoutEntries: 0,
};

function atOrAboveBps(price: number, ref: number, bps: number): boolean {
  const threshold = ref * (1 + bps / 10_000);
  return price >= threshold;
}

function atOrBelowBps(price: number, ref: number, bps: number): boolean {
  const threshold = ref * (1 - bps / 10_000);
  return price <= threshold;
}

function moveBps(now: number, then: number): number {
  if (then === 0) return 0;
  return ((now - then) / then) * 10_000;
}

function entrySize(state: BarsState, symbol: string, want: bigint): bigint {
  let size = want;
  if (size > state.cash) size = state.cash;
  const room = state.weightRoom(symbol);
  if (size > room) size = room;
  return size;
}

function pushBar(bar: Bar): void {
  const c = Number(bar.c);
  stats.barsSeen++;
  closes.push(c);
  if (closes.length > 300) closes.shift();

  const k = 2 / (EMA_BARS + 1);
  ema = ema === null ? c : c * k + ema * (1 - k);
  emaTrail.push(ema);
  if (emaTrail.length > SLOPE_BARS + 2) emaTrail.shift();

  if (prevClose !== null) {
    const change = c - prevClose;
    const up = change > 0 ? change : 0;
    const down = change < 0 ? -change : 0;
    if (rsiGain === null || rsiLoss === null) {
      rsiFirst.push(change);
      if (rsiFirst.length === RSI_PERIOD) {
        rsiGain = rsiFirst.reduce((a, x) => a + (x > 0 ? x : 0), 0) / RSI_PERIOD;
        rsiLoss = rsiFirst.reduce((a, x) => a + (x < 0 ? -x : 0), 0) / RSI_PERIOD;
      }
    } else {
      rsiGain = (rsiGain * (RSI_PERIOD - 1) + up) / RSI_PERIOD;
      rsiLoss = (rsiLoss * (RSI_PERIOD - 1) + down) / RSI_PERIOD;
    }
  }
  prevClose = c;
}

function rsi(): number | null {
  if (rsiGain === null || rsiLoss === null) return null;
  const moved = rsiGain + rsiLoss;
  return moved === 0 ? 50 : (100 * rsiGain) / moved;
}

/** The EMA's move over the last SLOPE_BARS bars, in bps; null until the trail is long enough. */
function slopeBps(): number | null {
  if (ema === null || emaTrail.length <= SLOPE_BARS) return null;
  const then = emaTrail[emaTrail.length - 1 - SLOPE_BARS]!;
  if (then === 0) return null;
  return moveBps(ema, then);
}

await runBars({
  onBatch(state: BarsState, batch) {
    for (const bar of batch.bars) pushBar(bar);
    const symbol = state.hello.symbols[0]!.symbol;

    // Settle the pending order: a filled one moves the grid anchor to its fill
    // price; any outcome (filled or rejected) frees the bot to decide again.
    for (const fill of batch.fills) {
      if (pending !== null && fill.client_id === pending) {
        if (fill.status === 'filled') anchor = Number(fill.price);
        if (pendingAll && fill.status === 'filled') lockout = LOCKOUT_BARS;
        pending = null;
        pendingAll = false;
      }
    }
    if (cooldown > 0) cooldown--;
    if (lockout > 0) lockout--;

    const orders: OrderInput[] = [];
    if (state.warmingUp || pending !== null) return orders;

    const held = state.positions.get(symbol);
    const slope = slopeBps();
    const now = closes.length > 0 ? closes[closes.length - 1]! : null;
    if (ema === null || slope === null || now === null) return orders;

    const crashSlope = slope < CRASH_SLOPE_BPS;
    const crashLevel = now < ema * (1 - CRASH_TOLERANCE_BPS / 10_000);
    const crash = crashSlope && crashLevel;

    if (held !== undefined) {
      const value = state.value(symbol, held.qty);
      const stopHit = value * 10_000n <= held.cost * BigInt(10_000 - STOP_BPS);
      // Decisive full exits first.
      if (crash || stopHit) {
        orders.push({ side: 'sell', symbol, qty: held.qty, max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: `s${state.seq}` });
        pending = `s${state.seq}`;
        pendingAll = true;
        cooldown = COOLDOWN_BARS;
        stats.fullExits++;
        return orders;
      }
      // Then the grid around the last fill price.
      if (anchor !== null) {
        const gridSellLevel = atOrAboveBps(now, anchor, GRID_BAND_BPS);
        const gridSellRoom = value > GRID_MIN_CORE + (GRID_LOT * 9n) / 10n;
        const gridBuyLevel = atOrBelowBps(now, anchor, GRID_BAND_BPS);
        const gridBuyRoom = value < GRID_MAX_CORE && state.cash >= GRID_LOT;
        const readdTapeOk = slope >= READD_SLOPE_MIN_BPS;
        const recoreTrimmed = value <= CORE_SIZE - RECORE_LOT;
        const recoreTrend = slope >= RECORE_SLOPE_BPS;
        const recoreLevel = atOrAboveBps(now, ema, RECORE_ABOVE_EMA_BPS);
        const recoreCash = state.cash >= RECORE_LOT;
        if (gridSellLevel && gridSellRoom) {
          const qty = (held.qty * GRID_LOT) / value;
          if (qty > 0n) {
            orders.push({ side: 'sell', symbol, qty, max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: `s${state.seq}` });
            pending = `s${state.seq}`;
            stats.gridSells++;
          }
        } else if (gridBuyLevel && gridBuyRoom && readdTapeOk) {
          orders.push({ side: 'buy', symbol, notional_quote_units: GRID_LOT, max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: `b${state.seq}` });
          pending = `b${state.seq}`;
          stats.gridBuys++;
        } else if (
          // Re-core: a strong confirmed uptrend earns the full core back, lot
          // by lot, instead of riding the whole leg on the grid's floor.
          recoreTrimmed &&
          recoreTrend &&
          recoreLevel &&
          recoreCash
        ) {
          orders.push({ side: 'buy', symbol, notional_quote_units: RECORE_LOT, max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: `b${state.seq}` });
          pending = `b${state.seq}`;
          stats.recoreBuys++;
        }
      }
      return orders;
    }

    // Flat: entries only once warmed up and out of cooldown.
    if (cooldown > 0 || closes.length < WARMUP_BARS) return orders;

    // Core entry: the tape is not falling, so take the drift position.
    const coreTapeOk = slope >= CORE_SLOPE_MIN_BPS;
    const coreLevelOk = now >= ema * (1 - CORE_TOLERANCE_BPS / 10_000);
    const coreClear = lockout === 0 && !crash;
    if (coreClear && coreTapeOk && coreLevelOk) {
      const size = entrySize(state, symbol, CORE_SIZE);
      if (size >= BigInt(state.hello.fees.min_notional_quote_units)) {
        orders.push({ side: 'buy', symbol, notional_quote_units: size, max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: `b${state.seq}` });
        pending = `b${state.seq}`;
        stats.coreEntries++;
      }
      return orders;
    }

    // Washout-bounce entry: a sharp dip that has stopped falling.
    const washWindowOk = closes.length > WASH_DROP_BARS && slope >= WASH_SLOPE_MIN_BPS;
    if (washWindowOk) {
      const then = closes[closes.length - 1 - WASH_DROP_BARS]!;
      const before = closes[closes.length - 2]!;
      const drop = moveBps(now, then);
      const r = rsi();
      const washDropHit = drop <= -WASH_DROP_BPS;
      const washRsiHit = r !== null && r <= WASH_RSI_MAX;
      const washTurnedUp = now > before;
      if (washDropHit && washRsiHit && washTurnedUp) {
        const size = entrySize(state, symbol, WASH_SIZE);
        if (size >= BigInt(state.hello.fees.min_notional_quote_units)) {
          orders.push({ side: 'buy', symbol, notional_quote_units: size, max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: `b${state.seq}` });
          pending = `b${state.seq}`;
          stats.washoutEntries++;
        }
      }
    }
    return orders;
  },
});
