// Deterministic nonogram solver. Line solving, then probing, then depth-first
// search. Work is counted in line solves, never in wall-clock time.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function makeBuffers(maxLen) {
  const span = maxLen + 1;
  return {
    emptyBefore: new Int32Array(span),
    filledBefore: new Int32Array(span),
    forward: new Uint8Array(span * span),
    backward: new Uint8Array(span * span),
    canEmpty: new Uint8Array(maxLen),
    diff: new Int32Array(span),
    line: new Int8Array(maxLen),
    out: new Int8Array(maxLen),
  };
}

// Exact line settlement. Writes every cell that all placements agree on.
// Returns false when the clue and the known cells cannot be satisfied.
function settleLine(line, clue, out, buffers) {
  const length = line.length;
  const blocks = clue.length;
  const { emptyBefore, filledBefore, forward, backward, canEmpty, diff } = buffers;
  for (let i = 0; i < length; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const stride = length + 1;
  forward.fill(0);
  for (let i = 0; i <= length && filledBefore[i] === 0; i++) forward[i] = 1;
  for (let block = 1; block <= blocks; block++) {
    const size = clue[block - 1];
    const previous = (block - 1) * stride;
    const current = block * stride;
    for (let end = 1; end <= length; end++) {
      let ok = forward[current + end - 1] && line[end - 1] !== FILLED ? 1 : 0;
      const start = end - size;
      if (!ok && start >= 0 && emptyBefore[end] === emptyBefore[start]) {
        if (block === 1) ok = forward[start];
        else if (start >= 1 && line[start - 1] !== FILLED) ok = forward[previous + start - 1];
      }
      forward[current + end] = ok ? 1 : 0;
    }
  }
  if (!forward[blocks * stride + length]) return false;
  backward.fill(0);
  for (let i = length; i >= 0 && filledBefore[length] === filledBefore[i]; i--) {
    backward[blocks * stride + i] = 1;
  }
  for (let block = blocks - 1; block >= 0; block--) {
    const size = clue[block];
    const current = block * stride;
    const next = (block + 1) * stride;
    for (let start = length - 1; start >= 0; start--) {
      let ok = line[start] !== FILLED && backward[current + start + 1] ? 1 : 0;
      const end = start + size;
      if (!ok && end <= length && emptyBefore[end] === emptyBefore[start]) {
        if (block === blocks - 1) ok = backward[blocks * stride + end];
        else if (end < length && line[end] !== FILLED) ok = backward[next + end + 1];
      }
      backward[current + start] = ok ? 1 : 0;
    }
  }
  canEmpty.fill(0);
  for (let cell = 0; cell < length; cell++) {
    if (line[cell] === FILLED) continue;
    for (let block = 0; block <= blocks; block++) {
      if (forward[block * stride + cell] && backward[block * stride + cell + 1]) {
        canEmpty[cell] = 1;
        break;
      }
    }
  }
  diff.fill(0);
  for (let block = 0; block < blocks; block++) {
    const size = clue[block];
    for (let start = 0; start + size <= length; start++) {
      if (emptyBefore[start + size] !== emptyBefore[start]) continue;
      const left = block === 0
        ? forward[start]
        : start >= 1 && line[start - 1] !== FILLED && forward[block * stride + start - 1];
      if (!left) continue;
      const end = start + size;
      const right = block === blocks - 1
        ? backward[blocks * stride + end]
        : end < length && line[end] !== FILLED && backward[(block + 1) * stride + end + 1];
      if (!right) continue;
      diff[start]++;
      diff[end]--;
    }
  }
  let cover = 0;
  for (let cell = 0; cell < length; cell++) {
    cover += diff[cell];
    const canFill = cover > 0;
    const mayEmpty = canEmpty[cell] === 1;
    if (line[cell] === FILLED) {
      if (!canFill) return false;
      out[cell] = FILLED;
      continue;
    }
    if (line[cell] === EMPTY) {
      if (!mayEmpty) return false;
      out[cell] = EMPTY;
      continue;
    }
    if (!canFill && !mayEmpty) return false;
    out[cell] = canFill && mayEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

// Conflict-driven search for the large boards. Each contradiction is reduced to
// the cells on that line that actually cause it, then turned into a clause.
// The conflict budget is a fixed count, so the search does not read the clock.
function learnPuzzle(puzzle, conflictCap) {
  const width = puzzle.width;
  const height = puzzle.height;
  const cells = width * height;
  const buffers = makeBuffers(Math.max(width, height));
  const grid = new Int8Array(cells);
  const levelOf = new Int16Array(cells);
  levelOf.fill(-1);
  const reason = new Array(cells);
  const activity = new Float64Array(cells);
  const phase = new Int8Array(cells);
  phase.fill(FILLED);
  const trail = [];
  const trailLimit = [0];
  let depth = 0;
  const clauses = [];
  const rowDirty = new Uint8Array(height);
  const colDirty = new Uint8Array(width);
  const seen = new Uint8Array(cells);
  const seenList = [];
  let conflicts = 0;

  function literalValue(lit) {
    const value = grid[Math.abs(lit) - 1];
    if (value === UNKNOWN) return 0;
    return (value === FILLED) === (lit > 0) ? 1 : -1;
  }

  function assign(lit, why) {
    const index = Math.abs(lit) - 1;
    const want = lit > 0 ? FILLED : EMPTY;
    if (grid[index] === want) return null;
    if (grid[index] !== UNKNOWN) {
      if (why && why.lits) return why.lits.slice();
      const current = grid[index] === FILLED ? index + 1 : -(index + 1);
      return [-current, -lit];
    }
    grid[index] = want;
    levelOf[index] = depth;
    reason[index] = why;
    trail.push(lit);
    rowDirty[(index / width) | 0] = 1;
    colDirty[index % width] = 1;
    return null;
  }

  function undo(toDepth) {
    while (depth > toDepth) {
      const mark = trailLimit[depth];
      while (trail.length > mark) {
        const lit = trail.pop();
        const index = Math.abs(lit) - 1;
        phase[index] = lit > 0 ? FILLED : EMPTY;
        grid[index] = UNKNOWN;
        levelOf[index] = -1;
        reason[index] = null;
      }
      trailLimit.pop();
      depth--;
    }
  }

  function minimizeConflict(isRow, index) {
    const length = isRow ? width : height;
    const clue = isRow ? puzzle.rows[index] : puzzle.cols[index];
    const line = new Int8Array(length);
    const known = [];
    for (let i = 0; i < length; i++) {
      const cell = isRow ? index * width + i : i * width + index;
      if (grid[cell] !== UNKNOWN) {
        line[i] = grid[cell];
        known.push(i);
      }
    }
    known.sort((a, b) => {
      const cellA = isRow ? index * width + a : a * width + index;
      const cellB = isRow ? index * width + b : b * width + index;
      return levelOf[cellB] - levelOf[cellA];
    });
    for (const i of known) {
      const saved = line[i];
      line[i] = UNKNOWN;
      if (settleLine(line, clue, buffers.out, buffers)) line[i] = saved;
    }
    const clause = [];
    for (let i = 0; i < length; i++) {
      if (line[i] === UNKNOWN) continue;
      const cell = isRow ? index * width + i : i * width + index;
      const lit = line[i] === FILLED ? cell + 1 : -(cell + 1);
      clause.push(-lit);
    }
    return clause;
  }

  function theory() {
    for (;;) {
      let changed = false;
      for (let y = 0; y < height; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        const known = [];
        let unknown = 0;
        for (let x = 0; x < width; x++) {
          const value = grid[y * width + x];
          buffers.line[x] = value;
          if (value === UNKNOWN) unknown++;
          else known.push(value === FILLED ? y * width + x + 1 : -(y * width + x + 1));
        }
        if (!settleLine(buffers.line.subarray(0, width), puzzle.rows[y], buffers.out, buffers)) {
          return minimizeConflict(true, y);
        }
        if (!unknown) continue;
        for (let x = 0; x < width; x++) {
          if (buffers.out[x] === buffers.line[x]) continue;
          const cell = y * width + x;
          const lit = buffers.out[x] === FILLED ? cell + 1 : -(cell + 1);
          const lits = [lit];
          for (const knownLit of known) lits.push(-knownLit);
          const clash = assign(lit, { theory: true, isRow: true, idx: y, lits, min: false });
          if (clash) return clash;
          changed = true;
        }
      }
      for (let x = 0; x < width; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        const known = [];
        let unknown = 0;
        for (let y = 0; y < height; y++) {
          const value = grid[y * width + x];
          buffers.line[y] = value;
          if (value === UNKNOWN) unknown++;
          else known.push(value === FILLED ? y * width + x + 1 : -(y * width + x + 1));
        }
        if (!settleLine(buffers.line.subarray(0, height), puzzle.cols[x], buffers.out, buffers)) {
          return minimizeConflict(false, x);
        }
        if (!unknown) continue;
        for (let y = 0; y < height; y++) {
          if (buffers.out[y] === buffers.line[y]) continue;
          const cell = y * width + x;
          const lit = buffers.out[y] === FILLED ? cell + 1 : -(cell + 1);
          const lits = [lit];
          for (const knownLit of known) lits.push(-knownLit);
          const clash = assign(lit, { theory: true, isRow: false, idx: x, lits, min: false });
          if (clash) return clash;
          changed = true;
        }
      }
      if (!changed) break;
    }
    return null;
  }

  function shrinkReason(why) {
    if (!why || !why.theory || why.min) return why ? why.lits : null;
    const implied = why.lits[0];
    const cell = Math.abs(implied) - 1;
    const want = implied > 0 ? FILLED : EMPTY;
    const length = why.isRow ? width : height;
    const clue = why.isRow ? puzzle.rows[why.idx] : puzzle.cols[why.idx];
    const line = new Int8Array(length);
    const offsets = [];
    for (let j = 1; j < why.lits.length; j++) {
      const knownLit = -why.lits[j];
      const knownCell = Math.abs(knownLit) - 1;
      const offset = why.isRow ? knownCell % width : (knownCell / width) | 0;
      line[offset] = knownLit > 0 ? FILLED : EMPTY;
      offsets.push(offset);
    }
    const position = why.isRow ? cell % width : (cell / width) | 0;
    const at = (offset) => (why.isRow ? why.idx * width + offset : offset * width + why.idx);
    offsets.sort((a, b) => levelOf[at(b)] - levelOf[at(a)]);
    for (const offset of offsets) {
      const saved = line[offset];
      line[offset] = UNKNOWN;
      const forces = settleLine(line, clue, buffers.out, buffers) && buffers.out[position] === want;
      if (!forces) line[offset] = saved;
    }
    const lits = [implied];
    for (let offset = 0; offset < length; offset++) {
      if (line[offset] === UNKNOWN) continue;
      const index = at(offset);
      lits.push(line[offset] === FILLED ? -(index + 1) : index + 1);
    }
    why.lits = lits;
    why.min = true;
    return lits;
  }

  function clauseOf(index) {
    const entry = reason[index];
    if (!entry) return null;
    if (Array.isArray(entry)) return entry;
    return shrinkReason(entry);
  }

  function analyze(conflict) {
    const learned = [];
    let open = 0;
    let index = trail.length - 1;
    let clause = conflict;
    let first = true;
    let pivot = 0;
    while (true) {
      for (let j = first ? 0 : 1; j < clause.length; j++) {
        const lit = clause[j];
        const variable = Math.abs(lit) - 1;
        if (!seen[variable] && levelOf[variable] > 0) {
          seen[variable] = 1;
          seenList.push(variable);
          activity[variable] += 1;
          if (levelOf[variable] >= depth) open++;
          else learned.push(lit);
        }
      }
      first = false;
      while (index >= 0 && !seen[Math.abs(trail[index]) - 1]) index--;
      if (index < 0) break;
      pivot = trail[index--];
      const variable = Math.abs(pivot) - 1;
      seen[variable] = 0;
      open--;
      if (open <= 0) break;
      const next = clauseOf(variable);
      if (!next) break;
      clause = next;
    }
    for (const variable of seenList) seen[variable] = 0;
    seenList.length = 0;
    let back = 0;
    if (learned.length) {
      let maxAt = 0;
      for (let i = 1; i < learned.length; i++) {
        const level = levelOf[Math.abs(learned[i]) - 1];
        if (level > levelOf[Math.abs(learned[maxAt]) - 1]) maxAt = i;
      }
      const swap = learned[0];
      learned[0] = learned[maxAt];
      learned[maxAt] = swap;
      back = levelOf[Math.abs(learned[0]) - 1];
    }
    learned.unshift(-pivot);
    return { learned, back };
  }

  function scanClauses() {
    for (let guard = 0; guard < clauses.length + 5; guard++) {
      let moved = false;
      for (const clause of clauses) {
        let unknown = 0;
        let last = 0;
        let satisfied = false;
        for (const lit of clause) {
          const value = literalValue(lit);
          if (value === 1) {
            satisfied = true;
            break;
          }
          if (value === 0) {
            unknown++;
            last = lit;
          }
        }
        if (satisfied) continue;
        if (unknown === 0) return clause;
        if (unknown === 1) {
          const at = clause.indexOf(last);
          if (at > 0) {
            clause[at] = clause[0];
            clause[0] = last;
          }
          const clash = assign(last, clause);
          if (clash) return clash;
          moved = true;
        }
      }
      if (!moved) return null;
    }
    return null;
  }

  function propagateAll() {
    for (;;) {
      const fromLines = theory();
      if (fromLines) return fromLines;
      const before = trail.length;
      const fromClauses = scanClauses();
      if (fromClauses) return fromClauses;
      if (trail.length === before) return null;
    }
  }

  rowDirty.fill(1);
  colDirty.fill(1);
  if (propagateAll()) return grid;
  for (let y = 0; y < height; y++) {
    let unknown = 0;
    for (let x = 0; x < width; x++) if (!grid[y * width + x]) unknown++;
    if (!unknown) continue;
    const bonus = 1 / unknown;
    for (let x = 0; x < width; x++) if (!grid[y * width + x]) activity[y * width + x] += bonus;
  }
  for (let x = 0; x < width; x++) {
    let unknown = 0;
    for (let y = 0; y < height; y++) if (!grid[y * width + x]) unknown++;
    if (!unknown) continue;
    const bonus = 1 / unknown;
    for (let y = 0; y < height; y++) if (!grid[y * width + x]) activity[y * width + x] += bonus;
  }

  let sinceRestart = 0;
  let restartAt = 32;
  while (conflicts < conflictCap) {
    if (sinceRestart >= restartAt && depth > 20) {
      undo(0);
      rowDirty.fill(1);
      colDirty.fill(1);
      if (propagateAll()) return grid;
      sinceRestart = 0;
      restartAt = Math.min(restartAt * 2, 2048);
    }
    let open = false;
    for (let i = 0; i < cells; i++) if (!grid[i]) {
      open = true;
      break;
    }
    if (!open) return grid;
    let best = -1;
    let bestActivity = -1;
    for (let i = 0; i < cells; i++) {
      if (grid[i]) continue;
      if (activity[i] > bestActivity || (activity[i] === bestActivity && (best < 0 || i < best))) {
        bestActivity = activity[i];
        best = i;
      }
    }
    const guess = phase[best] === FILLED ? best + 1 : -(best + 1);
    depth++;
    trailLimit.push(trail.length);
    assign(guess, null);
    let conflict = propagateAll();
    while (conflict) {
      conflicts++;
      sinceRestart++;
      if (depth === 0) return grid;
      const { learned, back } = analyze(conflict);
      undo(back);
      rowDirty.fill(0);
      colDirty.fill(0);
      clauses.push(learned);
      const clash = assign(learned[0], learned);
      conflict = clash || propagateAll();
      if ((conflicts & 127) === 0) {
        for (let i = 0; i < cells; i++) activity[i] *= 0.5;
      }
      if (conflicts >= conflictCap) return grid;
    }
  }
  return grid;
}

function solvePuzzle(puzzle, limits) {
  const width = puzzle.width;
  const height = puzzle.height;
  const cells = width * height;
  const buffers = makeBuffers(Math.max(width, height));
  const grid = new Int8Array(cells);
  const rowDirty = new Uint8Array(height);
  const colDirty = new Uint8Array(width);
  const undo = [];
  let work = 0;

  function setCell(index, value) {
    if (grid[index] === value) return true;
    if (grid[index] !== UNKNOWN) return false;
    undo.push(index);
    grid[index] = value;
    rowDirty[(index / width) | 0] = 1;
    colDirty[index % width] = 1;
    return true;
  }

  function undoTo(mark) {
    while (undo.length > mark) grid[undo.pop()] = UNKNOWN;
    rowDirty.fill(0);
    colDirty.fill(0);
  }

  function propagate() {
    for (;;) {
      let changed = false;
      for (let y = 0; y < height; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < width; x++) {
          buffers.line[x] = grid[y * width + x];
          if (!buffers.line[x]) unknown++;
        }
        if (!unknown) {
          if (!settleLine(buffers.line.subarray(0, width), puzzle.rows[y], buffers.out, buffers)) return false;
          continue;
        }
        work++;
        if (work > limits.work) return 'cut';
        if (!settleLine(buffers.line.subarray(0, width), puzzle.rows[y], buffers.out, buffers)) return false;
        for (let x = 0; x < width; x++) {
          if (buffers.out[x] === buffers.line[x]) continue;
          undo.push(y * width + x);
          grid[y * width + x] = buffers.out[x];
          colDirty[x] = 1;
          changed = true;
        }
      }
      for (let x = 0; x < width; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < height; y++) {
          buffers.line[y] = grid[y * width + x];
          if (!buffers.line[y]) unknown++;
        }
        if (!unknown) {
          if (!settleLine(buffers.line.subarray(0, height), puzzle.cols[x], buffers.out, buffers)) return false;
          continue;
        }
        work++;
        if (work > limits.work) return 'cut';
        if (!settleLine(buffers.line.subarray(0, height), puzzle.cols[x], buffers.out, buffers)) return false;
        for (let y = 0; y < height; y++) {
          if (buffers.out[y] === buffers.line[y]) continue;
          undo.push(y * width + x);
          grid[y * width + x] = buffers.out[y];
          rowDirty[y] = 1;
          changed = true;
        }
      }
      if (!changed) break;
    }
    return true;
  }

  function solved() {
    for (let i = 0; i < cells; i++) if (!grid[i]) return false;
    return true;
  }

  rowDirty.fill(1);
  colDirty.fill(1);
  if (propagate() !== true) return grid;

  if (limits.probe > 0) {
    let passes = 0;
    while (!solved() && work < limits.probe && passes++ < 100000) {
      let progress = false;
      for (let cell = 0; cell < cells && work < limits.probe; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        const mark = undo.length;
        const snap = new Int8Array(cells);
        const trial = (value) => {
          undoTo(mark);
          const result = setCell(cell, value) ? propagate() : false;
          if (result !== true) return false;
          snap.set(grid);
          return true;
        };
        const filledOk = trial(FILLED);
        const filledSnap = filledOk ? snap.slice() : null;
        const emptyOk = trial(EMPTY);
        const emptySnap = emptyOk ? snap.slice() : null;
        undoTo(mark);
        if (!filledOk && !emptyOk) return grid;
        if (filledOk && !emptyOk) {
          for (let i = 0; i < cells; i++) if (grid[i] !== filledSnap[i]) grid[i] = filledSnap[i];
          progress = true;
          continue;
        }
        if (emptyOk && !filledOk) {
          for (let i = 0; i < cells; i++) if (grid[i] !== emptySnap[i]) grid[i] = emptySnap[i];
          progress = true;
          continue;
        }
        let agreed = false;
        for (let i = 0; i < cells; i++) {
          if (grid[i] === UNKNOWN && filledSnap[i] && filledSnap[i] === emptySnap[i]) {
            grid[i] = filledSnap[i];
            agreed = true;
          }
        }
        if (agreed) {
          rowDirty.fill(1);
          colDirty.fill(1);
          if (propagate() !== true) return grid;
          progress = true;
        }
      }
      if (!progress) break;
      undo.length = 0;
    }
    undo.length = 0;
    rowDirty.fill(0);
    colDirty.fill(0);
  }

  let nodes = 0;
  function branchCell() {
    let bestCount = 1e9;
    let best = -1;
    for (let y = 0; y < height; y++) {
      let count = 0;
      let first = -1;
      for (let x = 0; x < width; x++) {
        if (!grid[y * width + x]) {
          count++;
          if (first < 0) first = y * width + x;
        }
      }
      if (count && count < bestCount) {
        bestCount = count;
        best = first;
      }
    }
    for (let x = 0; x < width; x++) {
      let count = 0;
      let first = -1;
      for (let y = 0; y < height; y++) {
        if (!grid[y * width + x]) {
          count++;
          if (first < 0) first = y * width + x;
        }
      }
      if (count && count < bestCount) {
        bestCount = count;
        best = first;
      }
    }
    return best;
  }

  function search() {
    if (solved()) return true;
    if (nodes++ >= limits.nodes || work > limits.work) return false;
    const cell = branchCell();
    if (cell < 0) return solved();
    for (const value of [FILLED, EMPTY]) {
      const mark = undo.length;
      rowDirty.fill(0);
      colDirty.fill(0);
      if (setCell(cell, value) && propagate() === true && search()) return true;
      undoTo(mark);
    }
    return false;
  }

  search();
  return grid;
}

function render(puzzle, grid) {
  const lines = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (line) => (line.trim() === '0' ? [] : line.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function limitsFor(puzzle) {
  const area = puzzle.width * puzzle.height;
  // Probing finishes the practice boards up to about 50 a side. Larger random
  // boards do not yield to one-cell probes, so the search budget stays small.
  if (area <= 2800) return { work: 500000, probe: 300000, nodes: 100000 };
  return { work: 80000, probe: 0, nodes: 20000 };
}

const ids = readdirSync(INPUT).sort();
for (const id of ids) {
  const puzzle = readPuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  // Large boards are the ones line probing does not shrink. A fixed conflict
  // budget keeps that search inside the shared wall without reading the clock.
  const grid = puzzle.width * puzzle.height > 2800
    ? learnPuzzle(puzzle, 160)
    : solvePuzzle(puzzle, limitsFor(puzzle));
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), render(puzzle, grid));
}
