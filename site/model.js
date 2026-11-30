import { fold } from "./notation.js";

// The model: everything the pages need, worked out once from graph.json.
//
// graph.json holds the edges and not what follows from them, because what follows is quadratic in
// the number of numbers. This file works it out with bit sets: one row of bits for each class of
// equal numbers, saying which classes it is known to be at most. A pair is then looked up in
// constant time, and nothing here makes a list of all pairs.
//
// The browser, static page builder and Node indexes share this model.
const popcount = (x) => {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return Math.imul((x + (x >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24;
};

// Adjacency lists in flat arrays: the edges from v are at start[v] .. start[v + 1] - 1.
function lists(n, from, to) {
  const m = from.length, start = new Int32Array(n + 1);
  for (let e = 0; e < m; e++) start[from[e] + 1]++;
  for (let v = 0; v < n; v++) start[v + 1] += start[v];
  const at = start.slice(0, n), tgt = new Int32Array(m), id = new Int32Array(m);
  for (let e = 0; e < m; e++) { const p = at[from[e]]++; tgt[p] = to[e]; id[p] = e; }
  return { start, tgt, id };
}

// Strongly connected components (Tarjan, without recursion). A component gets a smaller number
// than every component that has an edge into it.
function components(n, { start, tgt }) {
  const index = new Int32Array(n).fill(-1), low = new Int32Array(n), comp = new Int32Array(n);
  const onStack = new Uint8Array(n), stack = new Int32Array(n), callV = new Int32Array(n), callE = new Int32Array(n);
  let sp = 0, next = 0, count = 0;
  for (let r = 0; r < n; r++) {
    if (index[r] !== -1) continue;
    let cp = 1;
    callV[0] = r; callE[0] = start[r];
    index[r] = low[r] = next++; stack[sp++] = r; onStack[r] = 1;
    while (cp) {
      const v = callV[cp - 1], e = callE[cp - 1];
      if (e < start[v + 1]) {
        callE[cp - 1] = e + 1;
        const w = tgt[e];
        if (index[w] === -1) {
          index[w] = low[w] = next++; stack[sp++] = w; onStack[w] = 1;
          callV[cp] = w; callE[cp] = start[w]; cp++;
        } else if (onStack[w] && index[w] < low[v]) low[v] = index[w];
      } else {
        cp--;
        if (cp && low[v] < low[callV[cp - 1]]) low[callV[cp - 1]] = low[v];
        if (low[v] === index[v]) {
          let w;
          do { w = stack[--sp]; onStack[w] = 0; comp[w] = count; } while (w !== v);
          count++;
        }
      }
    }
  }
  return { comp, count };
}

// rows[v] is the set of vertices that v reaches, itself included. `order` must list every vertex
// after all the vertices its edges lead to.
function closure(n, { start, tgt }, order) {
  const W = (n + 31) >>> 5, rows = new Uint32Array(n * W);
  for (let k = 0; k < n; k++) {
    const v = order(k), base = v * W;
    rows[base + (v >>> 5)] |= 1 << (v & 31);
    for (let e = start[v]; e < start[v + 1]; e++) {
      const w = tgt[e];
      if (rows[base + (w >>> 5)] & (1 << (w & 31))) continue;
      for (let x = 0, wb = w * W; x < W; x++) rows[base + x] |= rows[wb + x];
    }
  }
  return rows;
}
const rowCount = (rows, W, v) => { let c = 0; for (let x = v * W, end = x + W; x < end; x++) c += popcount(rows[x]); return c; };
const has = (rows, W, v, w) => (rows[v * W + (w >>> 5)] >>> (w & 31)) & 1;

// More classes than this and the bit sets no longer fit in a browser tab.
const LIMIT = 40000;

function buildModel(g) {
  const enc = encodeURIComponent;
  // Older exports also carried the exact argument in the endpoint ID.
  const nodes = g.nodes.map(n => {
    if (typeof n.natArg !== "number" || Number.isSafeInteger(n.natArg)) return n;
    const digits = / (\d+)$/.exec(n.id);
    return digits ? { ...n, natArg: digits[1] } : n;
  });
  const byId = new Map(nodes.map((n) => [n.id, n]));
  const nums = nodes.filter((n) => n.kind === "num");
  const N = nums.length;
  const at = new Map(nums.map((n, i) => [n.id, i]));
  const isLit = (n) => n.lit != null;

  // The steps a comparison can be built from: declared theorems, their instances, and arithmetic
  // between a numeral and the next larger one.
  const steps = [];
  const symOf = (r) => (r === "lt" ? "<" : r === "eq" ? "=" : "≤");
  const link = (from, to, step) => {
    const a = at.get(from), b = at.get(to);
    if (a != null && b != null) steps.push({ a, b, from, to, ...step });
  };
  for (const e of g.edges) {
    if (e.rel !== "lt" && e.rel !== "le" && e.rel !== "eq") continue;
    const step = { sym: symOf(e.rel), strict: e.rel === "lt", proved: e.status === "proved", decl: e.decl, edge: e };
    link(e.lhs, e.rhs, step);
    if (e.rel === "eq") link(e.rhs, e.lhs, step);
  }
  for (const d of g.derived) {
    const step = { sym: symOf(d.rel), strict: d.rel === "lt", proved: d.status === "proved", decl: d.from, derived: true };
    link(d.lhs, d.rhs, step);
    if (d.rel === "eq") link(d.rhs, d.lhs, step);
  }
  // A numeral can exceed what a JSON number holds, so its value is read from the title.
  const lits = nums.filter(isLit).map((n) => ({ n, v: BigInt(n.title) })).sort((x, y) => (x.v < y.v ? -1 : x.v > y.v ? 1 : 0));
  for (let i = 1; i < lits.length; i++) {
    if (lits[i - 1].v < lits[i].v) link(lits[i - 1].n.id, lits[i].n.id, { sym: "<", strict: true, proved: true, arith: true });
  }
  const out = lists(N, Int32Array.from(steps, (s) => s.a), Int32Array.from(steps, (s) => s.b));
  const provedSteps = steps.filter((s) => s.proved);

  // Numbers proved equal form one class.
  const scc = components(N, lists(N, Int32Array.from(provedSteps, (s) => s.a), Int32Array.from(provedSteps, (s) => s.b)));
  const K = scc.count;
  if (K > LIMIT) throw new Error(`The graph has ${K} numbers, more than this page can compare in a browser (${LIMIT}).`);
  // Numbered first in the order in which the numbers are listed.
  const pre = new Int32Array(N), seenComp = new Int32Array(K).fill(-1), tarjanOf = new Int32Array(K);
  for (let i = 0, c = 0; i < N; i++) {
    if (seenComp[scc.comp[i]] === -1) { seenComp[scc.comp[i]] = c; tarjanOf[scc.comp[i]] = c; c++; }
    pre[i] = seenComp[scc.comp[i]];
  }
  const cross = (list, of) => {
    const f = [], t = [];
    for (const s of list) { const a = of[s.a], b = of[s.b]; if (a !== b) { f.push(a); t.push(b); } }
    return [Int32Array.from(f), Int32Array.from(t)];
  };
  // How many classes are proved smaller, from the set of classes that reach each one.
  const classProofs = provedSteps.filter((s) => pre[s.a] !== pre[s.b]);
  const pf = Int32Array.from(classProofs, (s) => pre[s.a]);
  const pt = Int32Array.from(classProofs, (s) => pre[s.b]);
  const W = (K + 31) >>> 5;
  let down = closure(K, lists(K, pt, pf), (k) => tarjanOf[K - 1 - k]);
  const downPre = new Int32Array(K);
  for (let c = 0; c < K; c++) downPre[c] = rowCount(down, W, c) - 1;
  down = null;

  // With the claims added, classes can merge once more: these are numbers claimed to be equal.
  const [af, at2] = cross(steps, pre);
  const sup = components(K, lists(K, af, at2));
  const SK = sup.count, SW = (SK + 31) >>> 5;
  const supSize = new Int32Array(SK);
  for (let c = 0; c < K; c++) supSize[sup.comp[c]]++;
  const merged = [];
  for (let s = 0; s < SK; s++) if (supSize[s] > 1) merged.push(s);
  const sf = [], st = [];
  for (let e = 0; e < af.length; e++) { const a = sup.comp[af[e]], b = sup.comp[at2[e]]; if (a !== b) { sf.push(a); st.push(b); } }
  const reachC = closure(SK, lists(SK, Int32Array.from(sf), Int32Array.from(st)), (k) => k);
  let downC = closure(SK, lists(SK, Int32Array.from(st), Int32Array.from(sf)), (k) => SK - 1 - k);
  // The classes in a set of merged classes, the set's own classes left out.
  const others = (rows, s) => {
    let c = rowCount(rows, SW, s) - 1;
    for (const t of merged) if (t !== s && has(rows, SW, s, t)) c += supSize[t] - 1;
    return c;
  };
  const upClaimS = new Int32Array(SK), downClaimS = new Int32Array(SK);
  for (let s = 0; s < SK; s++) { upClaimS[s] = others(reachC, s); downClaimS[s] = others(downC, s); }
  downC = null;

  // Smallest first, as far as the proofs say. This order extends the proved order, so a class is
  // proved smaller only than classes that come after it.
  const order = Array.from({ length: K }, (_, c) => c).sort((x, y) => downPre[x] - downPre[y] || downClaimS[sup.comp[x]] - downClaimS[sup.comp[y]]);
  const fin = new Int32Array(K);
  order.forEach((c, i) => (fin[c] = i));
  const cls = new Int32Array(N);
  for (let i = 0; i < N; i++) cls[i] = fin[pre[i]];
  const supOf = new Int32Array(K);
  for (let c = 0; c < K; c++) supOf[fin[c]] = sup.comp[c];

  // Within a class: a named number first, then an applied function, then a numeral.
  const rank = (n) => (isLit(n) ? 2 : n.natArg == null ? 0 : 1);
  const classes = Array.from({ length: K }, () => []);
  nums.forEach((n, i) => classes[cls[i]].push(n));
  const classOf = new Map();
  classes.forEach((C, i) => {
    C.sort((x, y) => rank(x) - rank(y) || x.title.length - y.title.length);
    C.ix = i;
    for (const n of C) classOf.set(n.id, C);
  });
  const rep = new Int32Array(K);
  classes.forEach((C, i) => (rep[i] = at.get(C[0].id)));
  const name = (C) => C[0].title;

  const cf = Int32Array.from(pf, (c) => fin[c]), ct = Int32Array.from(pt, (c) => fin[c]);
  const succ = lists(K, cf, ct), pred = lists(K, ct, cf);
  const reach = closure(K, succ, (k) => K - 1 - k);   // reach[i]: the classes that i is at most
  const reachT = closure(K, pred, (k) => k);          // reachT[i]: the classes that are at most i
  const up = new Int32Array(K), dn = new Int32Array(K);
  for (let i = 0; i < K; i++) { up[i] = rowCount(reach, W, i) - 1; dn[i] = rowCount(reachT, W, i) - 1; }

  // Is class i known to be at most class j?
  const leqIx = (i, j, withClaims) => (withClaims ? has(reachC, SW, supOf[i], supOf[j]) : has(reach, W, i, j)) === 1;
  const leq = (A, B, withClaims) => leqIx(A.ix, B.ix, withClaims);
  const below = (A, B, withClaims) => A !== B && leq(A, B, withClaims) && !leq(B, A, withClaims);

  // The shortest list of steps from number a to number b; with wantStrict, one with a strict step.
  // The search only enters numbers that are known to be at most b. From a numeral, every larger
  // numeral is one step of arithmetic away.
  const nextLit = new Int32Array(N).fill(-1);
  for (const s of steps) if (s.arith) nextLit[s.a] = s.b;
  const mark = new Uint32Array(2 * N), backStep = new Int32Array(2 * N), backState = new Int32Array(2 * N), queue = new Int32Array(2 * N);
  const ARITH = -2;
  let stamp = 0;
  const path = (a, b, withClaims, wantStrict) => {
    if (++stamp === 0xffffffff) { mark.fill(0); stamp = 1; }
    const goal = cls[b];
    let head = 0, tail = 0;
    mark[2 * a] = stamp; backStep[2 * a] = -1; queue[tail++] = 2 * a;
    while (head < tail) {
      const state = queue[head++], v = state >> 1, s = state & 1;
      if (v === b && (s || !wantStrict)) {
        const found = [];
        for (let k = state; backStep[k] !== -1; k = backState[k]) {
          if (backStep[k] !== ARITH) { found.push(steps[backStep[k]]); continue; }
          const x = backState[k] >> 1, y = k >> 1;
          found.push({ a: x, b: y, from: nums[x].id, to: nums[y].id, sym: "<", strict: true, proved: true, arith: true });
        }
        return found.reverse();
      }
      for (let p = out.start[v]; p < out.start[v + 1]; p++) {
        const step = steps[out.id[p]];
        if (step.arith || (!withClaims && !step.proved)) continue;
        if (!leqIx(cls[step.b], goal, withClaims)) continue;
        const next = 2 * step.b + (s | (step.strict ? 1 : 0));
        if (mark[next] === stamp) continue;
        mark[next] = stamp; backStep[next] = out.id[p]; backState[next] = state;
        queue[tail++] = next;
      }
      if (backStep[state] === ARITH) continue;
      for (let w = nextLit[v]; w !== -1 && leqIx(cls[w], goal, withClaims); w = nextLit[w]) {
        const next = 2 * w + 1;
        if (mark[next] === stamp) continue;
        mark[next] = stamp; backStep[next] = ARITH; backState[next] = state;
        queue[tail++] = next;
      }
    }
    return null;
  };
  const strictMemo = new Map();
  const strict = (i, j, withClaims) => {
    const key = (i * K + j) * 2 + (withClaims ? 1 : 0);
    if (!strictMemo.has(key)) strictMemo.set(key, path(rep[i], rep[j], withClaims, true) !== null);
    return strictMemo.get(key);
  };

  // What is known about a pair, read from A to B.
  const pairState = (A, B) => {
    if (A === B) return "same";
    if (leq(A, B, false) || leq(B, A, false)) return "proved";
    if (leq(A, B, true) || leq(B, A, true)) return "claimed";
    return "open";
  };
  const pairInfo = (A, B) => {
    if (A === B) return { state: "same", sym: "=" };
    for (const withClaims of [false, true]) {
      const ab = leq(A, B, withClaims), ba = leq(B, A, withClaims);
      if (!ab && !ba) continue;
      const state = withClaims ? "claimed" : "proved";
      if (ab && ba) return { state, sym: "=", lo: A, hi: B, strict: false };
      const s = ab ? strict(A.ix, B.ix, withClaims) : strict(B.ix, A.ix, withClaims);
      return ab ? { state, sym: s ? "<" : "≤", lo: A, hi: B, strict: s } : { state, sym: s ? ">" : "≥", lo: B, hi: A, strict: s };
    }
    return { state: "open", sym: "?" };
  };
  const pairHref = (A, B) => `#/pair/${enc(A[0].id)}/${enc(B[0].id)}`;
  const stepsOf = (info) => (info.lo ? path(rep[info.lo.ix], rep[info.hi.ix], info.state === "claimed", info.strict) || [] : []);

  // For i < j every successor of j is strictly above i. For i ≤ j only the
  // strict successors of j qualify. Process the DAG backwards, 32 targets at
  // a time, so even a long chain of weak bounds needs no second closure matrix.
  let allRefinements;
  const refinements = (focus = null) => {
    if (!focus && allRefinements) return allRefinements;
    const result = { total: 0, tasks: [] };
    const weakSources = new Set();
    for (let e = 0; e < classProofs.length; e++) {
      if (!classProofs[e].strict) weakSources.add(cf[e]);
    }
    const strictTargets = new Uint32Array(K);
    for (let word = 0; weakSources.size && word < W; word++) {
      for (let i = K - 1; i >= 0; i--) {
        let others = reach[i * W + word];
        if ((i >>> 5) === word) others &= ~(1 << (i & 31));
        if (!others || !weakSources.has(i)) {
          strictTargets[i] = others;
          continue;
        }
        let settled = 0;
        for (let p = succ.start[i]; p < succ.start[i + 1]; p++) {
          const j = succ.tgt[p];
          settled |= classProofs[succ.id[p]].strict ? reach[j * W + word] : strictTargets[j];
        }
        strictTargets[i] = settled;
        let remaining = others & ~settled;
        if (focus && i !== focus.ix) {
          remaining &= (focus.ix >>> 5) === word ? 1 << (focus.ix & 31) : 0;
        }
        result.total += popcount(remaining);
        while (remaining && result.tasks.length < 300) {
          const bit = remaining & -remaining;
          const A = classes[i], B = classes[32 * word + 31 - Math.clz32(bit)];
          result.tasks.push({ A, B, kind: "refinement", href: pairHref(A, B) });
          remaining ^= bit;
        }
      }
    }
    if (!focus) allRefinements = result;
    return result;
  };

  // The longest proved chain is the spine of the ladder.
  const best = new Int32Array(K).fill(1), prev = new Int32Array(K).fill(-1);
  for (let j = 0; j < K; j++) for (let e = pred.start[j]; e < pred.start[j + 1]; e++) {
    const i = pred.tgt[e];
    if (best[i] + 1 > best[j] || (best[i] + 1 === best[j] && i < prev[j])) { best[j] = best[i] + 1; prev[j] = i; }
  }
  let end = 0;
  for (let i = 1; i < K; i++) if (best[i] > best[end]) end = i;
  const chain = [];
  if (K) for (let i = end; i >= 0; i = prev[i]) chain.unshift(classes[i]);
  const chainPos = new Int32Array(K).fill(-1);
  chain.forEach((C, i) => (chainPos[C.ix] = i));
  const floating = classes.filter((C) => chainPos[C.ix] === -1);

  // Where a class off the chain sits along the chain: the highest rung it is at least, and the
  // lowest rung it is at most.
  const span = (F, withClaims) => {
    let a = 0, b = chain.length;
    while (a < b) { const m = (a + b) >> 1; if (leq(chain[m], F, withClaims)) a = m + 1; else b = m; }
    const lo = a ? a - 1 : null;
    a = 0; b = chain.length;
    while (a < b) { const m = (a + b) >> 1; if (leq(F, chain[m], withClaims)) b = m; else a = m + 1; }
    return { lo, hi: a < chain.length ? a : null };
  };

  // The closest proved neighbours of a class. They are among the classes it has a direct step to.
  const neighbours = (adj, i) => {
    const set = new Set();
    for (let e = adj.start[i]; e < adj.start[i + 1]; e++) set.add(adj.tgt[e]);
    return [...set];
  };
  const nearestBelow = (C) => {
    const c = neighbours(pred, C.ix);
    return c.filter((d) => !c.some((e) => e !== d && leqIx(d, e, false))).sort((x, y) => y - x).map((i) => classes[i]);
  };
  const nearestAbove = (C) => {
    const c = neighbours(succ, C.ix);
    return c.filter((d) => !c.some((e) => e !== d && leqIx(e, d, false))).sort((x, y) => x - y).map((i) => classes[i]);
  };

  // Read the relation from the subject C to its bound D. The proof page and the declarations
  // refer to the same path, including instances of monotonicity or a comparison of functions.
  const bound = (C, D, siteBase = "") => {
    const info = pairInfo(C, D);
    return {
      id: D[0].id, title: name(D), relation: info.sym,
      page: siteBase + pairHref(C, D),
      theorems: [...new Set(stepsOf(info).map((s) => s.decl).filter(Boolean))],
    };
  };
  const knownBounds = (C, limit, siteBase = "") => {
    const describe = (neighbours) => neighbours.slice(0, limit).map((D) => bound(C, D, siteBase));
    const lowerBounds = describe(nearestBelow(C)), upperBounds = describe(nearestAbove(C));
    // Older readers use these name lists. Only strict proofs belong in them.
    return {
      lowerBounds, upperBounds,
      biggerThan: lowerBounds.filter((b) => b.relation === ">").map((b) => b.title),
      smallerThan: upperBounds.filter((b) => b.relation === "<").map((b) => b.title),
    };
  };

  // How many pairs there are, by what is known. Two numerals are not a pair worth counting.
  const onlyLits = (C) => C.every(isLit);
  const litOnly = new Uint8Array(K);
  let L = 0;
  classes.forEach((C, i) => { if (onlyLits(C)) { litOnly[i] = 1; L++; } });
  const upClaim = (i) => upClaimS[supOf[i]], downClaim = (i) => downClaimS[supOf[i]];
  const openOf = (i) => K - 1 - upClaim(i) - downClaim(i) - (supSize[supOf[i]] - 1);
  const unsettledOf = (i) => K - 1 - up[i] - dn[i];
  let sumUp = 0, sumOpen = 0;
  for (let i = 0; i < K; i++) { sumUp += up[i]; sumOpen += openOf(i); }
  const pairs = (K * (K - 1)) / 2 - (L * (L - 1)) / 2;
  const counts = { pairs, proved: sumUp - (L * (L - 1)) / 2, open: sumOpen / 2 };
  counts.claimed = pairs - counts.proved - counts.open;
  const known = (C) => ({ below: dn[C.ix], above: up[C.ix], open: openOf(C.ix), unsettled: unsettledOf(C.ix) });

  // Tasks. A pair that only a claim settles is one; so is a pair that nothing settles. The open
  // ones are far too many to list, so they are ranked and only the best are made.
  // A declaration still containing sorry is a task even when a weaker relation on
  // the same pair already has a proof. Pair counts track reachability separately.
  const declaredClaims = g.edges.filter((e) => e.status === "claimed" && ["lt", "le", "eq"].includes(e.rel))
    .map((edge) => ({ edge, A: classOf.get(edge.lhs), B: classOf.get(edge.rhs), rel: edge.rel,
      kind: "claimed", href: "#/t/" + enc(edge.decl.replace(/^Googology\./, "")) }));
  const claimsOf = new Map();
  const pairKey = (i, j) => (i < j ? i * K + j : j * K + i);
  for (const e of g.edges) {
    if (e.status === "proved" || !at.has(e.lhs) || !at.has(e.rhs)) continue;
    const k = pairKey(cls[at.get(e.lhs)], cls[at.get(e.rhs)]);
    if (!claimsOf.has(k)) claimsOf.set(k, []);
    claimsOf.get(k).push(e);
  }
  // If A ≤ B, every X ≤ A is at most every Y ≥ B. Count the pairs that are currently
  // open, using only proved steps on either side of the proposed comparison.
  const visitDifference = (rows, i, j, visit) => {
    for (let w = 0; w < W; w++) {
      let bits = rows[i * W + w] & ~rows[j * W + w];
      while (bits) {
        const bit = bits & -bits;
        visit(32 * w + 31 - Math.clz32(bit));
        bits ^= bit;
      }
    }
  };
  // Includes recorded, unproved claims. It measures the same change of status
  // as the historical leaderboard for a single bound between existing classes.
  const confirmedByBound = (A, B) => {
    const i = A.ix, j = B.ix;
    if (leqIx(i, j, false)) return 0;
    const words = [];
    // If the reverse bound is known, the new bound merges an interval. Two
    // incomparable members of that interval can be reached in both orders.
    const merging = leqIx(j, i, false);
    const shared = merging ? new Uint32Array(W) : null;
    for (let w = 0; w < W; w++) {
      const bits = reach[j * W + w] & ~reach[i * W + w];
      if (bits) words.push([w, bits]);
      if (shared) shared[w] = bits & reachT[i * W + w] & ~reachT[j * W + w];
    }
    let total = 0, countedTwice = 0;
    visitDifference(reachT, i, j, x => {
      const inside = shared && (shared[x >>> 5] & (1 << (x & 31)));
      for (const [w, bits] of words) {
        const gain = bits & ~(reach[x * W + w] | reachT[x * W + w]);
        total += popcount(gain);
        if (inside) countedTwice += popcount(gain & shared[w]);
      }
    });
    return total - countedTwice / 2;
  };
  const impactOfBound = (i, j) => {
    // Common successors were already above A. Use the existing claim-inclusive
    // closure's numbering so a word intersection also excludes claimed comparisons.
    const targets = new Uint32Array(SW), words = [], successors = [], duplicates = new Map();
    visitDifference(reach, j, i, (y) => {
      const s = supOf[y], w = s >>> 5, bit = 1 << (s & 31);
      if (!targets[w]) words.push(w);
      if (targets[w] & bit) duplicates.set(s, (duplicates.get(s) || 0) + 1);
      targets[w] |= bit;
      successors.push(y);
    });
    let count = 0;
    const examples = [];
    visitDifference(reachT, i, j, (x) => {
      const row = supOf[x] * SW;
      let newlySettled = 0;
      for (const w of words) newlySettled += popcount(targets[w] & ~reachC[row + w]);
      if (!newlySettled) return;
      for (const [s, extra] of duplicates) if (!has(reachC, SW, supOf[x], s)) newlySettled += extra;
      count += newlySettled;
      if (examples.length >= 6) return;
      for (const y of successors) {
        // B ≤ Y ≤ X ≤ A is impossible because A and B are open in both directions.
        if ((x === i && y === j) || leqIx(x, y, true)) continue;
        examples.push({ lo: classes[x], hi: classes[y] });
        if (examples.length === 6) break;
      }
    });
    return { count, examples };
  };
  // The rectangle sizes are upper bounds. For large graphs they cheaply shortlist
  // candidates. Only the closure calculation above is reported as a number of pairs.
  const upperBound = (i, j) => Math.min((dn[i] + 1) * (up[j] + 1), (dn[j] + 1) * (up[i] + 1));
  const exhaustive = K <= 128;
  const task = (A, B) => {
    const state = pairState(A, B);
    if (state === "same" || state === "proved") return null;
    if (state === "open") {
      const forward = impactOfBound(A.ix, B.ix), reverse = impactOfBound(B.ix, A.ix);
      return { A, B, kind: "open", rel: null, claims: [], href: pairHref(A, B),
        forward, reverse, score: Math.min(forward.count, reverse.count) };
    }
    const info = pairInfo(A, B);
    const rel = info.sym === "=" ? "eq" : info.strict ? "lt" : "le";
    const claims = (claimsOf.get(pairKey(A.ix, B.ix)) || []).filter((e) =>
      e.rel === rel && (rel === "eq" || classOf.get(e.lhs) === info.lo));
    return { A: info.lo, B: info.hi, kind: "claimed", rel, claims, href: pairHref(info.lo, info.hi), score: upperBound(A.ix, B.ix) };
  };
  const orderTasks = (x, y) => y.score - x.score || Math.max(y.forward.count, y.reverse.count) - Math.max(x.forward.count, x.reverse.count);
  const claimedTasks = [];
  {
    const seen = new Set();
    for (const s of steps) {
      if (s.proved) continue;
      const i = cls[s.a], j = cls[s.b], k = pairKey(i, j);
      if (i === j || seen.has(k)) continue;
      seen.add(k);
      const t = task(classes[i], classes[j]);
      if (t) claimedTasks.push(t);
    }
    claimedTasks.sort((x, y) => y.score - x.score);
  }

  // The classes that nothing compares with class i, 32 at a time.
  const eachOpen = (i, fn) => {
    const a = i * W;
    for (let x = 0; x < W; x++) {
      let free = ~(reach[a + x] | reachT[a + x]) >>> 0;
      if (x === W - 1 && K & 31) free &= (1 << (K & 31)) - 1;
      while (free) {
        const bit = free & -free, j = x * 32 + (31 - Math.clz32(bit));
        free ^= bit;
        if (litOnly[i] && litOnly[j]) continue;
        if (leqIx(i, j, true) || leqIx(j, i, true)) continue;
        fn(j);
      }
    }
  };
  // A number counts for more the more is proved about it, and a named one comes before a value.
  const weight = (i) => (dn[i] + 1) * (up[i] + 1);
  const byWeight = () => {
    if (!byWeight.list) {
      byWeight.list = Array.from({ length: K }, (_, i) => i).sort((x, y) => weight(y) - weight(x) || rank(classes[x][0]) - rank(classes[y][0]) || y - x);
      byWeight.pos = new Int32Array(K);
      byWeight.list.forEach((c, p) => (byWeight.pos[c] = p));
    }
    return byWeight;
  };
  // The open pairs with the highest score. The numbers are tried in the order of their weight,
  // and the search stops when no later pair can do better, or after a fixed amount of work.
  let ranked = null;
  const topOpen = (k) => {
    if (ranked && ranked.k >= k) return ranked.list.slice(0, k);
    const { list, pos } = byWeight();
    const shortlist = exhaustive ? counts.open : Math.max(24, k);
    let found = [], full = false, kth = 0, work = 0;
    const trim = () => {
      found.sort((x, y) => y[2] - x[2] || rank(classes[x[0]][0]) + rank(classes[x[1]][0]) - rank(classes[y[0]][0]) - rank(classes[y[1]][0]) || pos[x[0]] - pos[y[0]] || pos[x[1]] - pos[y[1]]);
      if (found.length > shortlist) { found.length = shortlist; full = true; kth = found[shortlist - 1][2]; }
    };
    const top = K ? weight(list[0]) : 0;
    if (counts.open > 0) for (const i of list) {
      if (full && Math.sqrt(weight(i) * top) <= kth) break;
      if (work > 2000000) break;
      if (openOf(i) === 0) continue;
      eachOpen(i, (j) => {
        if (pos[j] < pos[i]) return;
        work++;
        const s = upperBound(i, j);
        if (full && s <= kth) return;
        found.push([i, j, s]);
      });
      if (found.length >= 4 * shortlist) trim();
    }
    trim();
    ranked = { k, list: found.map(([i, j]) => task(classes[i], classes[j])).sort(orderTasks).slice(0, k) };
    return ranked.list;
  };
  // The open pairs of one class, best first.
  const openWith = (C, limit) => {
    const got = [];
    eachOpen(C.ix, (j) => got.push(j));
    got.sort((x, y) => upperBound(C.ix, y) - upperBound(C.ix, x) || rank(classes[x][0]) - rank(classes[y][0]) || y - x);
    const shortlist = exhaustive ? got : got.slice(0, Math.max(12, limit));
    return { total: got.length, tasks: shortlist.map((j) => task(C, classes[j])).sort(orderTasks).slice(0, limit) };
  };
  const claimedOfClass = new Map();
  for (const t of claimedTasks) for (const C of [t.A, t.B]) {
    if (!claimedOfClass.has(C.ix)) claimedOfClass.set(C.ix, []);
    claimedOfClass.get(C.ix).push(t);
  }

  // Lookups by definition.
  const headOf = new Map(g.heads.map((h) => [h.decl, h]));
  const edgeOf = new Map(g.edges.map((e) => [e.decl, e]));
  const nodesByHead = new Map(), edgesByHead = new Map(), derivedByDecl = new Map();
  for (const n of nodes) {
    if (n.head == null) continue;
    if (!nodesByHead.has(n.head)) nodesByHead.set(n.head, []);
    nodesByHead.get(n.head).push(n);
  }
  for (const e of g.edges) {
    const hs = new Set([(byId.get(e.lhs) || {}).head, (byId.get(e.rhs) || {}).head]);
    for (const h of hs) {
      if (h == null) continue;
      if (!edgesByHead.has(h)) edgesByHead.set(h, []);
      edgesByHead.get(h).push(e);
    }
  }
  for (const d of g.derived) {
    if (!derivedByDecl.has(d.from)) derivedByDecl.set(d.from, []);
    derivedByDecl.get(d.from).push(d);
  }
  // A finiteness claim never overrides a checked theorem. A proof for every
  // argument of a function also covers its individual registered values.
  const finiteEdges = new Map();
  for (const e of g.edges) {
    if (e.rel === "finite" && (!finiteEdges.has(e.lhs) || e.status === "proved")) finiteEdges.set(e.lhs, e);
  }
  const finiteOf = (id) => {
    const direct = finiteEdges.get(id);
    const node = byId.get(id);
    const general = node && node.natArg != null ? finiteEdges.get(node.head) : null;
    return direct?.status === "proved" ? direct : general?.status === "proved" ? general : direct || general || null;
  };
  const edgesOfHead = (decl) => edgesByHead.get(decl) || [];
  const derivedOf = (decl) => derivedByDecl.get(decl) || [];
  const valuesOfHead = (decl) => (nodesByHead.get(decl) || []).filter((n) => n.kind === "num" && n.natArg != null).sort((x, y) => {
    const a = String(x.natArg), b = String(y.natArg);
    return a.length - b.length || (a < b ? -1 : a > b ? 1 : 0);
  });
  const classesOfHead = (decl) => [...new Set((nodesByHead.get(decl) || []).filter((n) => n.kind === "num").map((n) => classOf.get(n.id)))];

  // For a definition: how many theorems mention it, and how many pairs with it nothing proves.
  const headMemo = new Map();
  const headInfo = (decl) => {
    if (headMemo.has(decl)) return headMemo.get(decl);
    const Cs = classesOfHead(decl);
    let open = 0;
    for (const C of Cs) open += unsettledOf(C.ix);
    // A pair of two of its own values was counted twice.
    if (Cs.length <= 400) for (let x = 0; x < Cs.length; x++) for (let y = x + 1; y < Cs.length; y++) if (pairState(Cs[x], Cs[y]) !== "proved") open--;
    const info = { proved: edgesOfHead(decl).filter((e) => e.status === "proved").length, theorems: edgesOfHead(decl).length, open, classes: Cs };
    headMemo.set(decl, info);
    return info;
  };
  // The tasks that mention a definition, best first.
  const tasksOfHead = (decl, limit) => {
    const seen = new Set(), all = [];
    for (const C of headInfo(decl).classes.slice(0, 24)) {
      for (const t of [...(claimedOfClass.get(C.ix) || []), ...openWith(C, limit).tasks]) {
        const k = pairKey(t.A.ix, t.B.ix);
        if (!seen.has(k)) { seen.add(k); all.push(t); }
      }
    }
    return all.sort((x, y) => (x.kind === "claimed" ? 0 : 1) - (y.kind === "claimed" ? 0 : 1) || y.score - x.score).slice(0, limit);
  };

  // At the function level every comparison gives an eventual weak bound, possibly with an
  // affine change of input. Its output argument must grow to use a later edge's threshold.
  const fns = g.heads.filter((h) => h.kind === "fn");
  const fnIx = new Map(fns.map((h, i) => [h.decl, i]));
  const fnSteps = [], monoOf = new Map();
  for (const e of g.edges) {
    const a = fnIx.get(e.lhs), b = fnIx.get(e.rhs);
    if (a == null || b == null) continue;
    if (["leFrom", "leAffine", "eventuallyLt"].includes(e.rel)) {
      if (a !== b) fnSteps.push({ a, b, proved: e.status === "proved", chains: e.rel !== "leAffine" || e.params[1] >= 1, edge: e });
    } else if ((e.rel === "mono" || e.rel === "strictMono") && e.status === "proved") {
      if (monoOf.get(e.lhs) !== "strictMono") monoOf.set(e.lhs, e.rel);
    }
  }
  const fnOut = fns.map(() => []);
  for (const s of fnSteps) fnOut[s.a].push(s);
  const fnReachMemo = new Map();
  const fnReach = (i, withClaims) => {
    const key = 2 * i + (withClaims ? 1 : 0);
    if (fnReachMemo.has(key)) return fnReachMemo.get(key);
    const seen = new Map(), expanded = new Set([i]), queue = [{ at: i, claim: null }];
    while (queue.length) {
      const { at, claim } = queue.pop();
      for (const s of fnOut[at]) {
        if ((!s.proved && !withClaims) || s.b === i) continue;
        const witness = claim ?? (s.proved ? null : s.edge);
        if (!seen.has(s.b)) seen.set(s.b, witness);
        if (s.chains && !expanded.has(s.b)) {
          expanded.add(s.b);
          queue.push({ at: s.b, claim: witness });
        }
      }
    }
    fnReachMemo.set(key, seen);
    return seen;
  };
  // "proved", "claimed" or "open", and which of the two is below when something is known.
  const fnPair = (f, h) => {
    const i = fnIx.get(f), j = fnIx.get(h);
    for (const withClaims of [false, true]) {
      const fromF = fnReach(i, withClaims), fromH = fnReach(j, withClaims);
      const ab = fromF.has(j), ba = fromH.has(i);
      if (ab || ba) return { state: withClaims ? "claimed" : "proved", lo: ab ? f : h, hi: ab ? h : f,
        both: ab && ba, claim: ab ? fromF.get(j) : fromH.get(i) };
    }
    return { state: "open" };
  };
  // What is left to do about functions: pairs that no theorem compares, the ones with the most
  // values in the register first, and functions not proved to be increasing.
  let fnMemo = null;
  const fnTasks = () => {
    if (fnMemo) return fnMemo;
    const weightOf = fns.map((h) => valuesOfHead(h.decl).length + 1);
    const KEEP = 300;
    let pairs = [], compared = 0, claimed = 0, open = 0;
    const trim = () => { pairs.sort((x, y) => (x.state === "claimed" ? 0 : 1) - (y.state === "claimed" ? 0 : 1) || y.score - x.score); if (pairs.length > KEEP) pairs.length = KEEP; };
    for (let i = 0; i < fns.length; i++) for (let j = i + 1; j < fns.length; j++) {
      const p = fnPair(fns[i].decl, fns[j].decl);
      if (p.state === "proved") { compared++; continue; }
      if (p.state === "claimed") claimed++; else open++;
      pairs.push({ f: fns[i], g: fns[j], state: p.state, claim: p.claim, score: weightOf[i] * weightOf[j] });
      if (pairs.length >= 4 * KEEP) trim();
    }
    trim();
    fnMemo = {
      functions: fns.length, pairs: (fns.length * (fns.length - 1)) / 2, compared, claimed, open,
      list: pairs, claims: fnSteps.filter((s) => !s.proved).map((s) => s.edge),
      growth: fns.filter((h) => !monoOf.has(h.decl)),
    };
    return fnMemo;
  };

  // Finding a class by what a person types.
  let hay = null;
  const findClasses = (query, limit) => {
    const { list } = byWeight();
    const terms = fold(query).split(/\s+/).filter(Boolean);
    if (!terms.length) return list.filter((i) => rank(classes[i][0]) === 0).slice(0, limit).map((i) => classes[i]);
    if (!hay) hay = classes.map((C) => fold(C.map((n) => `${n.title} ${n.head || ""}`).join(" ")));
    const exact = [], rest = [];
    for (const i of list) {
      if (!terms.every((t) => hay[i].includes(t))) continue;
      (fold(classes[i][0].title).startsWith(terms[0]) ? exact : rest).push(classes[i]);
      if (exact.length >= limit) break;
    }
    return exact.concat(rest).slice(0, limit);
  };

  return {
    finiteOf, g, byId, nums, isLit, classes, sorted: classes, classOf, name, leq, below, chain, floating, span,
    nearestBelow, nearestAbove, bound, knownBounds, pairState, pairInfo, pairHref, stepsOf, counts, pairCount: counts.pairs, known,
    task, claimedTasks, declaredClaims, topOpen, confirmedByBound, openWith, refinements, headOf, edgeOf, edgesOfHead, derivedOf, valuesOfHead, headInfo,
    tasksOfHead, findClasses, fold, fns, fnPair, fnTasks, monoOf,
  };
}

export { buildModel };
