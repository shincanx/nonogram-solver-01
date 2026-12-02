// Nonogram solver — entry 1 for make.fun's "Build the best nonogram solver, 2 December 2026".
//
// Reads every instance under MAKEFUN_INPUT_DIR (default /input): each <id>/puzzle.txt
// holds "<width> <height>", then one line of block lengths per row (top to bottom),
// then one per column (left to right); an empty clue is "0". Writes, for each id,
// <id>/solution.txt under MAKEFUN_OUTPUT_DIR (default /output): one line per row,
// '#' filled and '.' empty.
//
// Method (written from the puzzle spec, no copied solver code):
//   1. Exact line solving: for one line, a forward/backward DP over its blocks
//      decides which cells are forced in every consistent placement.
//   2. Propagation to a fixed point over dirty rows/columns only.
//   3. Probing at the root: try both values for an unknown cell; a contradiction
//      forces the other value, and cells forced the same way by both trials are
//      adopted. Bounded by a deterministic work budget.
//   4. Depth-first search: branch on the line with the fewest consistent
//      placements (counted by a capped DP), trying each of its placements in turn
//      with propagation after every step; a single-cell branch is the fallback
//      when a line has too many placements. Work budgets are counted in line
//      solves, never in wall-clock time, so two runs write identical bytes.
//   5. A puzzle that exhausts its budget still gets a well-formed answer:
//      the partial grid with unknown cells written as '.'.
//
// Usage (practice set):
//   MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Deterministic work budgets, counted in line solves (see solvePuzzle).
// Per-puzzle probe/DFS caps are sized by puzzle inside solvePuzzle;
// NONO_PROBE_WORK / NONO_DFS_WORK override them flat when set (testing).
// The grader runs with no extra environment set, so the sized defaults are
// what runs there. TOTAL_WORK caps the whole set.
const PROBE_PASSES = Number(process.env.NONO_PROBE_PASSES ?? 10);
const TOTAL_WORK = Number(process.env.NONO_TOTAL_WORK ?? 300000);
const MAX_PLACEMENTS = 64; // branch on whole-line placements while at most this many
const COUNT_CAP = 64; // placement counts above this are treated as "many"
const NODE_PROBE = process.env.NONO_NODE_PROBE === '1'; // probe branch-line cells at DFS nodes
const NODE_PROBE_DEPTH = Number(process.env.NONO_NODE_PROBE_DEPTH ?? 1000000);
const ORDER = process.env.NONO_ORDER ?? 'center'; // placement trial order: 'center' or 'lex'
const DEBUG = process.env.NONO_DEBUG === '1';

// ---------------------------------------------------------------------------
// Line analysis: exact DP over one line's blocks.
//
// clue: block lengths (number[]). cells: Int8Array of UNKNOWN/EMPTY/FILLED.
// Returns null when no placement is consistent with the known cells, else
// { forced, count } where forced[k] is FILLED/EMPTY when every consistent
// placement agrees on cell k (UNKNOWN otherwise), and count is the number of
// consistent placements, capped at cap + 1. When needCount is false the count
// is skipped (propagation does not need it).
// ---------------------------------------------------------------------------
function analyzeLine(clue, cells, cap, needCount) {
  const n = cells.length;
  const m = clue.length;
  const W = m + 1;

  // Prefix counts of known-empty cells, for O(1) "block interior has no
  // known-empty cell" checks.
  const pe = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) pe[i + 1] = pe[i] + (cells[i] === EMPTY ? 1 : 0);
  const blockOk = (s, len) => pe[s + len] - pe[s] === 0;

  // pref[i * W + j]: the first j blocks fit inside the first i cells.
  const pref = new Uint8Array((n + 1) * W);
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    pref[i * W] = cells[i - 1] !== FILLED && pref[(i - 1) * W] ? 1 : 0;
  }
  for (let j = 1; j <= m; j++) {
    const L = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== FILLED && pref[(i - 1) * W + j]) {
        v = 1; // cell i-1 is an empty gap
      } else {
        const s = i - L; // block j-1 ends exactly at cell i-1
        if (
          s >= 0 &&
          blockOk(s, L) &&
          (s === 0 || cells[s - 1] !== FILLED) &&
          pref[(s === 0 ? 0 : s - 1) * W + (j - 1)]
        ) {
          v = 1;
        }
      }
      pref[i * W + j] = v;
    }
  }

  // suff[i * W + j]: blocks j..m-1 fit inside cells i..n-1.
  const suff = new Uint8Array((n + 1) * W);
  suff[n * W + m] = 1;
  for (let i = n - 1; i >= 0; i--) {
    suff[i * W + m] = cells[i] !== FILLED && suff[(i + 1) * W + m] ? 1 : 0;
  }
  for (let j = m - 1; j >= 0; j--) {
    const L = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (cells[i] !== FILLED && suff[(i + 1) * W + j]) {
        v = 1; // cell i is an empty gap
      } else {
        const e = i + L; // block j starts exactly at cell i
        if (
          e <= n &&
          blockOk(i, L) &&
          (e === n || cells[e] !== FILLED) &&
          suff[(e === n ? n : e + 1) * W + (j + 1)]
        ) {
          v = 1;
        }
      }
      suff[i * W + j] = v;
    }
  }

  if (!pref[n * W + m]) return null;

  // canFill[k]: some consistent placement fills cell k. Found by scanning
  // every feasible start of every block and marking the cells it covers.
  const canFill = new Uint8Array(n);
  for (let j = 0; j < m; j++) {
    const L = clue[j];
    for (let s = 0; s + L <= n; s++) {
      const e = s + L;
      if (!blockOk(s, L)) continue;
      if (s > 0 && cells[s - 1] === FILLED) continue;
      if (e < n && cells[e] === FILLED) continue;
      if (!pref[(s === 0 ? 0 : s - 1) * W + j]) continue;
      if (!suff[(e === n ? n : e + 1) * W + (j + 1)]) continue;
      for (let k = s; k < e; k++) canFill[k] = 1;
    }
  }

  const forced = new Int8Array(n).fill(UNKNOWN);
  for (let k = 0; k < n; k++) {
    // canEmpty[k]: some consistent placement leaves cell k empty, i.e. the
    // first j blocks fit before it and the rest fit after it.
    let canEmpty = 0;
    if (cells[k] !== FILLED) {
      for (let j = 0; j <= m; j++) {
        if (pref[k * W + j] && suff[(k + 1) * W + j]) {
          canEmpty = 1;
          break;
        }
      }
    }
    if (canFill[k] && !canEmpty) forced[k] = FILLED;
    else if (canEmpty && !canFill[k]) forced[k] = EMPTY;
    else if (!canFill[k] && !canEmpty) return null; // no placement covers k
  }

  let count = 0;
  if (needCount) {
    // cnt[i * W + j]: placements of the first j blocks in the first i cells,
    // capped at cap + 1. Gap step and block-ends-here step are disjoint.
    const cnt = new Int32Array((n + 1) * W);
    cnt[0] = 1;
    for (let i = 1; i <= n; i++) {
      cnt[i * W] = cells[i - 1] !== FILLED ? cnt[(i - 1) * W] : 0;
    }
    for (let j = 1; j <= m; j++) {
      const L = clue[j - 1];
      for (let i = 1; i <= n; i++) {
        let v = cells[i - 1] !== FILLED ? cnt[(i - 1) * W + j] : 0;
        const s = i - L;
        if (
          s >= 0 &&
          blockOk(s, L) &&
          (s === 0 || cells[s - 1] !== FILLED)
        ) {
          v += cnt[(s === 0 ? 0 : s - 1) * W + (j - 1)];
          if (v > cap) v = cap + 1;
        }
        cnt[i * W + j] = v;
      }
    }
    count = cnt[n * W + m];
  }
  return { forced, count };
}

// Enumerate every placement of one line consistent with its known cells,
// as arrays of block starts. Returns null when there are more than cap.
// Uses the same feasibility DP as analyzeLine, recomputed here.
function enumeratePlacements(clue, cells, cap) {
  const n = cells.length;
  const m = clue.length;
  const W = m + 1;
  const pe = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) pe[i + 1] = pe[i] + (cells[i] === EMPTY ? 1 : 0);
  const blockOk = (s, len) => pe[s + len] - pe[s] === 0;
  // Prefix counts of known-filled cells: every filled cell must end up
  // covered by some block, so the gap before a block (and the tail after the
  // last block) may hold no filled cell.
  const pf = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) pf[i + 1] = pf[i] + (cells[i] === FILLED ? 1 : 0);

  const pref = new Uint8Array((n + 1) * W);
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    pref[i * W] = cells[i - 1] !== FILLED && pref[(i - 1) * W] ? 1 : 0;
  }
  for (let j = 1; j <= m; j++) {
    const L = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== FILLED && pref[(i - 1) * W + j]) v = 1;
      else {
        const s = i - L;
        if (
          s >= 0 &&
          blockOk(s, L) &&
          (s === 0 || cells[s - 1] !== FILLED) &&
          pref[(s === 0 ? 0 : s - 1) * W + (j - 1)]
        ) {
          v = 1;
        }
      }
      pref[i * W + j] = v;
    }
  }
  const suff = new Uint8Array((n + 1) * W);
  suff[n * W + m] = 1;
  for (let i = n - 1; i >= 0; i--) {
    suff[i * W + m] = cells[i] !== FILLED && suff[(i + 1) * W + m] ? 1 : 0;
  }
  for (let j = m - 1; j >= 0; j--) {
    const L = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (cells[i] !== FILLED && suff[(i + 1) * W + j]) v = 1;
      else {
        const e = i + L;
        if (
          e <= n &&
          blockOk(i, L) &&
          (e === n || cells[e] !== FILLED) &&
          suff[(e === n ? n : e + 1) * W + (j + 1)]
        ) {
          v = 1;
        }
      }
      suff[i * W + j] = v;
    }
  }
  if (!pref[n * W + m]) return null;

  const out = [];
  const starts = new Int32Array(m);
  // gapFrom: first index of the empty gap before block j (the separator cell
  // after the previous block, or 0 for the first block).
  const rec = (j, gapFrom) => {
    if (out.length > cap) return;
    if (j === m) {
      if (pf[n] - pf[gapFrom] !== 0) return; // tail gap must hold no filled cell
      out.push(Array.from(starts));
      return;
    }
    const L = clue[j];
    const minStart = j === 0 ? 0 : gapFrom + 1;
    for (let s = minStart; s + L <= n; s++) {
      const e = s + L;
      if (!blockOk(s, L)) continue;
      if (pf[s] - pf[gapFrom] !== 0) continue; // gap holds a filled cell
      if (s > 0 && cells[s - 1] === FILLED) continue;
      if (e < n && cells[e] === FILLED) continue;
      if (!pref[(s === 0 ? 0 : s - 1) * W + j]) continue;
      if (!suff[(e === n ? n : e + 1) * W + (j + 1)]) continue;
      starts[j] = s;
      rec(j + 1, e);
      if (out.length > cap) return;
    }
  };
  rec(0, 0);
  return out.length > cap ? null : out;
}

// ---------------------------------------------------------------------------
// Propagation. grid is a flat Int8Array (row-major, UNKNOWN/EMPTY/FILLED).
// seedRows/seedCols are the lines to (re)solve; every other line is already
// at a fixed point, so only lines touched by a change are ever re-solved.
// changed, when given, collects the flat indices set by this call.
// Returns false on contradiction.
// ---------------------------------------------------------------------------
function propagate(puz, grid, seedRows, seedCols, changed) {
  const W = puz.width;
  const H = puz.height;
  const dR = new Uint8Array(H);
  const dC = new Uint8Array(W);
  const qR = [];
  const qC = [];
  const pushR = (y) => {
    if (!dR[y]) {
      dR[y] = 1;
      qR.push(y);
    }
  };
  const pushC = (x) => {
    if (!dC[x]) {
      dC[x] = 1;
      qC.push(x);
    }
  };
  for (const y of seedRows) pushR(y);
  for (const x of seedCols) pushC(x);
  let hr = 0;
  let hc = 0;
  const rowCells = new Int8Array(W);
  const colCells = new Int8Array(H);
  while (hr < qR.length || hc < qC.length) {
    while (hr < qR.length) {
      const y = qR[hr++];
      dR[y] = 0;
      const base = y * W;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowCells[x] = grid[base + x];
        if (rowCells[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) {
        if (!lineMatches(puz.rows[y], rowCells)) return false;
        continue;
      }
      const res = analyzeLine(puz.rows[y], rowCells, 1, false);
      puz.work++;
      if (!res) return false;
      for (let x = 0; x < W; x++) {
        const f = res.forced[x];
        if (f !== UNKNOWN && grid[base + x] === UNKNOWN) {
          grid[base + x] = f;
          if (changed) changed.push(base + x);
          pushC(x);
        }
      }
    }
    while (hc < qC.length) {
      const x = qC[hc++];
      dC[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colCells[y] = grid[y * W + x];
        if (colCells[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) {
        if (!lineMatches(puz.cols[x], colCells)) return false;
        continue;
      }
      const res = analyzeLine(puz.cols[x], colCells, 1, false);
      puz.work++;
      if (!res) return false;
      for (let y = 0; y < H; y++) {
        const f = res.forced[y];
        if (f !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = f;
          if (changed) changed.push(y * W + x);
          pushR(y);
        }
      }
    }
  }
  return true;
}

// Exact clue check for a fully-known line (cheap, O(n)).
function lineMatches(clue, cells) {
  let j = 0;
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) {
      if (j >= clue.length || clue[j] !== run) return false;
      j++;
      run = 0;
    }
  }
  if (run > 0) {
    if (j >= clue.length || clue[j] !== run) return false;
    j++;
  }
  return j === clue.length;
}

function countUnknown(grid) {
  let u = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++;
  return u;
}

function allRows(puz) {
  const out = [];
  for (let y = 0; y < puz.height; y++) out.push(y);
  return out;
}
function allCols(puz) {
  const out = [];
  for (let x = 0; x < puz.width; x++) out.push(x);
  return out;
}

// ---------------------------------------------------------------------------
// Probing at the root. For each unknown cell, try both values (with
// propagation); a contradiction forces the other value, and cells forced the
// same way by both trials are adopted. Stops when the work budget is spent
// or a full pass adopts nothing. Returns false only if the puzzle itself is
// contradictory (cannot happen for a generated puzzle).
// ---------------------------------------------------------------------------
function probeRoot(puz, grid, workCap) {
  const W = puz.width;
  const startWork = puz.work;
  for (let pass = 0; pass < PROBE_PASSES; pass++) {
    let adopted = 0;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNKNOWN) continue;
      if (puz.work - startWork > workCap) return true;
      const y = Math.floor(i / W);
      const x = i - y * W;
      const trialFilled = grid.slice();
      trialFilled[i] = FILLED;
      const changedFilled = [];
      const okFilled = propagate(puz, trialFilled, [y], [x], changedFilled);
      const trialEmpty = grid.slice();
      trialEmpty[i] = EMPTY;
      const changedEmpty = [];
      const okEmpty = propagate(puz, trialEmpty, [y], [x], changedEmpty);
      if (!okFilled && !okEmpty) return false;
      if (!okFilled || !okEmpty) {
        // Exactly one trial contradicted: the cell must take the other value.
        grid[i] = okFilled ? FILLED : EMPTY;
        adopted++;
        if (!propagate(puz, grid, [y], [x])) return false;
        continue;
      }
      // Adopt cells forced identically by both trials.
      const filledSet = new Map();
      for (const idx of changedFilled) filledSet.set(idx, trialFilled[idx]);
      const newly = [];
      for (const idx of changedEmpty) {
        if (grid[idx] === UNKNOWN && filledSet.get(idx) === trialEmpty[idx]) {
          grid[idx] = trialEmpty[idx];
          newly.push(idx);
          adopted++;
        }
      }
      if (newly.length > 0) {
        const rows = new Set();
        const cols = new Set();
        for (const idx of newly) {
          rows.add(Math.floor(idx / W));
          cols.add(idx - Math.floor(idx / W) * W);
        }
        if (!propagate(puz, grid, [...rows], [...cols])) return false;
      }
    }
    if (adopted === 0) break;
  }
  return true;
}

// Pick the branch line: among lines with unknown cells, take the few with
// the smallest slack (fewest consistent placements, cheap proxy), compute
// their exact capped placement counts, and return the one with the fewest
// placements. Returns { isRow, idx, cells, count } or null.
function pickBranchLine(puz, grid) {
  const W = puz.width;
  const H = puz.height;
  const cands = [];
  for (let y = 0; y < H; y++) {
    let u = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) u++;
    if (u > 0) cands.push({ isRow: true, idx: y, u, slack: puz.rowSlack[y] });
  }
  for (let x = 0; x < W; x++) {
    let u = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) u++;
    if (u > 0) cands.push({ isRow: false, idx: x, u, slack: puz.colSlack[x] });
  }
  if (cands.length === 0) return null;
  cands.sort((a, b) => a.slack - b.slack || a.u - b.u || (a.isRow === b.isRow ? 0 : a.isRow ? -1 : 1) || a.idx - b.idx);
  const shortlist = cands.slice(0, 8);
  const rowCells = new Int8Array(W);
  const colCells = new Int8Array(H);
  let best = null;
  let bestCount = Infinity;
  let bestCells = null;
  for (const c of shortlist) {
    let cells;
    let clue;
    if (c.isRow) {
      for (let x = 0; x < W; x++) rowCells[x] = grid[c.idx * W + x];
      cells = rowCells;
      clue = puz.rows[c.idx];
    } else {
      for (let y = 0; y < H; y++) colCells[y] = grid[y * W + c.idx];
      cells = colCells;
      clue = puz.cols[c.idx];
    }
    const res = analyzeLine(clue, cells, COUNT_CAP, true);
    puz.work++;
    if (!res) return { contradiction: true };
    if (res.count < bestCount) {
      bestCount = res.count;
      best = c;
      bestCells = cells.slice();
    }
  }
  return { isRow: best.isRow, idx: best.idx, cells: bestCells, count: bestCount };
}

// Probe every unknown cell of one line (both values, with propagation).
// A contradiction forces the other value; cells forced identically by both
// trials are adopted. This is root probing restricted to a single line, used
// at DFS nodes where full probing would be far too expensive. Returns false
// on contradiction, true otherwise. The grid is mutated in place.
function probeLineCells(puz, grid, isRow, idx) {
  const W = puz.width;
  const len = isRow ? W : puz.height;
  for (let k = 0; k < len; k++) {
    const flat = isRow ? idx * W + k : k * W + idx;
    if (grid[flat] !== UNKNOWN) continue;
    const y = Math.floor(flat / W);
    const x = flat - y * W;
    const trialFilled = grid.slice();
    trialFilled[flat] = FILLED;
    const changedFilled = [];
    const okFilled = propagate(puz, trialFilled, [y], [x], changedFilled);
    const trialEmpty = grid.slice();
    trialEmpty[flat] = EMPTY;
    const changedEmpty = [];
    const okEmpty = propagate(puz, trialEmpty, [y], [x], changedEmpty);
    if (!okFilled && !okEmpty) return false;
    if (!okFilled || !okEmpty) {
      grid[flat] = okFilled ? FILLED : EMPTY;
      if (!propagate(puz, grid, [y], [x])) return false;
      continue;
    }
    const filledSet = new Map();
    for (const i of changedFilled) filledSet.set(i, trialFilled[i]);
    const newly = [];
    for (const i of changedEmpty) {
      if (grid[i] === UNKNOWN && filledSet.get(i) === trialEmpty[i]) {
        grid[i] = trialEmpty[i];
        newly.push(i);
      }
    }
    if (newly.length > 0) {
      const rows = new Set();
      const cols = new Set();
      for (const i of newly) {
        rows.add(Math.floor(i / W));
        cols.add(i - Math.floor(i / W) * W);
      }
      if (!propagate(puz, grid, [...rows], [...cols])) return false;
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// Depth-first search with propagation at every node. Branches on the line
// with the fewest consistent placements, trying each placement in turn;
// falls back to a single-cell branch when a line has too many placements.
// At each node (up to NODE_PROBE_DEPTH) the branch line's cells are probed
// first, which often forces cells line solving alone cannot see. budget is
// a work cap (line solves); exceeding it abandons the search.
// Returns a solved grid, or null.
// ---------------------------------------------------------------------------
function dfs(puz, grid, budget, depth) {
  if (puz.work > budget) return null;
  if (countUnknown(grid) === 0) return grid;
  puz.nodes++;
  if (depth > puz.maxDepth) puz.maxDepth = depth;

  const W = puz.width;

  let pick = pickBranchLine(puz, grid);
  if (!pick || pick.contradiction) return null;

  // Probe the branch line's cells before branching: contradictions and
  // agreements found here prune the tree far more cheaply than deeper search.
  if (NODE_PROBE && depth <= NODE_PROBE_DEPTH) {
    if (!probeLineCells(puz, grid, pick.isRow, pick.idx)) return null;
    if (countUnknown(grid) === 0) return grid;
    if (puz.work > budget) return null;
    pick = pickBranchLine(puz, grid);
    if (!pick || pick.contradiction) return null;
  }

  const best = pick;
  const bestCells = pick.cells;
  const clue = best.isRow ? puz.rows[best.idx] : puz.cols[best.idx];
  const placements = enumeratePlacements(clue, bestCells, MAX_PLACEMENTS);
  if (placements && placements.length > 0) {
    if (ORDER === 'center') {
      // Try placements whose filled cells sit nearest the line's middle
      // first: the planted grid is uniform random, so a centered placement
      // is a priori the most typical, while lexicographic order wastes the
      // first tries on bunched-to-one-side placements.
      const mid = (bestCells.length - 1) / 2;
      const filled = clue.reduce((a, b) => a + b, 0);
      const centerOf = (starts) => {
        let s = 0;
        for (let j = 0; j < clue.length; j++) {
          const L = clue[j];
          s += L * starts[j] + (L * (L - 1)) / 2;
        }
        return s / filled;
      };
      placements.sort((a, b) => Math.abs(centerOf(a) - mid) - Math.abs(centerOf(b) - mid));
    }
    for (const starts of placements) {
      if (puz.work > budget) return null;
      const next = grid.slice();
      const changed = [];
      // Apply the placement: covered cells filled, the rest empty.
      const covered = new Uint8Array(bestCells.length);
      for (let j = 0; j < clue.length; j++) {
        for (let k = starts[j]; k < starts[j] + clue[j]; k++) covered[k] = 1;
      }
      for (let k = 0; k < bestCells.length; k++) {
        const v = covered[k] ? FILLED : EMPTY;
        const flat = best.isRow ? best.idx * W + k : k * W + best.idx;
        if (next[flat] === UNKNOWN) {
          next[flat] = v;
          changed.push(flat);
        }
      }
      const rows = new Set();
      const cols = new Set();
      for (const flat of changed) {
        rows.add(Math.floor(flat / W));
        cols.add(flat - Math.floor(flat / W) * W);
      }
      if (!propagate(puz, next, [...rows], [...cols])) continue;
      const solved = dfs(puz, next, budget, depth + 1);
      if (solved) return solved;
    }
    return null;
  }

  // Fallback: branch on a single unknown cell of the chosen line — take the
  // first unknown cell and try FILLED first (planted densities are ~0.5).
  let cell = -1;
  for (let k = 0; k < bestCells.length; k++) {
    if (bestCells[k] === UNKNOWN) {
      cell = best.isRow ? best.idx * W + k : k * W + best.idx;
      break;
    }
  }
  if (cell < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    if (puz.work > budget) return null;
    const next = grid.slice();
    next[cell] = v;
    const y = Math.floor(cell / W);
    const x = cell - y * W;
    if (!propagate(puz, next, [y], [x])) continue;
    const solved = dfs(puz, next, budget, depth + 1);
    if (solved) return solved;
  }
  return null;
}

// ---------------------------------------------------------------------------
// One puzzle, end to end. Work caps are sized by puzzle: small puzzles are
// cheap, medium ones get the probing budget that cracks them, and large
// ones get a modest lottery ticket — even a 2M-work search did not crack a
// 60-70 puzzle, so burning the clock on them only risks the 60 s wall.
// ---------------------------------------------------------------------------
function solvePuzzle(puz, globalBudgetLeft) {
  const W = puz.width;
  const H = puz.height;
  const grid = new Int8Array(W * H).fill(UNKNOWN);
  const workAtStart = puz.work;
  if (!propagate(puz, grid, allRows(puz), allCols(puz))) {
    return { grid, solved: false };
  }
  if (countUnknown(grid) === 0) return { grid, solved: true };

  const cells = W * H;
  const probeCap0 = cells <= 800 ? 10000 : cells <= 2500 ? 100000 : 8000;
  const dfsCap0 = cells <= 800 ? 20000 : cells <= 2500 ? 30000 : 25000;
  const probeCap = Math.min(process.env.NONO_PROBE_WORK ? Number(process.env.NONO_PROBE_WORK) : probeCap0, globalBudgetLeft);
  if (probeCap > 0 && process.env.NONO_NO_PROBE !== '1') {
    if (!probeRoot(puz, grid, probeCap)) return { grid, solved: false };
    if (DEBUG) process.stderr.write(`  probe done work=${puz.work} unknown=${countUnknown(grid)}\n`);
    if (countUnknown(grid) === 0) return { grid, solved: true };
  }

  const dfsCap = process.env.NONO_DFS_WORK ? Number(process.env.NONO_DFS_WORK) : dfsCap0;
  const dfsBudget = Math.min(puz.work + dfsCap, puz.work + globalBudgetLeft);
  const solved = dfs(puz, grid, dfsBudget, 0);
  if (solved) return { grid: solved, solved: true };
  return { grid, solved: false };
}

// ---------------------------------------------------------------------------
// Driver: parse puzzles, solve, write solutions.
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  // slack[line] = free cells = length - (filled cells + mandatory separators).
  // A small slack means few consistent placements, so it is a good cheap
  // proxy for "most constrained line" when picking a branch line.
  const slackOf = (c, len) => len - (c.reduce((a, b) => a + b, 0) + Math.max(0, c.length - 1));
  const rowSlack = rows.map((c) => slackOf(c, width));
  const colSlack = cols.map((c) => slackOf(c, height));
  return { width, height, rows, cols, rowSlack, colSlack, work: 0, nodes: 0, maxDepth: 0 };
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const ids = readdirSync(inputDir).sort();
  let totalWork = 0;
  let solvedCount = 0;
  for (const id of ids) {
    const puz = parsePuzzle(readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8'));
    const budgetLeft = Math.max(0, TOTAL_WORK - totalWork);
    const { grid, solved } = solvePuzzle(puz, budgetLeft);
    totalWork += puz.work;
    if (solved) solvedCount++;
    const lines = [];
    for (let y = 0; y < puz.height; y++) {
      let row = '';
      for (let x = 0; x < puz.width; x++) {
        row += grid[y * puz.width + x] === FILLED ? '#' : '.';
      }
      lines.push(row);
    }
    mkdirSync(join(process.env.MAKEFUN_OUTPUT_DIR ?? '/output', id), { recursive: true });
    writeFileSync(join(process.env.MAKEFUN_OUTPUT_DIR ?? '/output', id, 'solution.txt'), lines.join('\n') + '\n');
    process.stderr.write(
      `${id} ${puz.width}x${puz.height} ${solved ? 'SOLVED' : 'unsolved'} work=${puz.work} unknown=${countUnknown(grid)}${DEBUG ? ` nodes=${puz.nodes} maxDepth=${puz.maxDepth}` : ''}\n`,
    );
  }
  process.stderr.write(`solved ${solvedCount}/${ids.length} totalWork=${totalWork}\n`);
}

if (process.argv[1] && /main\.ts$/.test(process.argv[1])) main();

export { analyzeLine, enumeratePlacements, propagate, lineMatches, solvePuzzle, parsePuzzle };
