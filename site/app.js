"use strict";

const REPO = "https://github.com/yhay81/googology";
const JOIN = location.origin + "/join.txt";

// ---------- small helpers ----------

const el = (tag, attrs = {}, ...children) => {
  const node = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v == null || v === false) continue;
    if (k === "class") node.className = v;
    else if (k === "style") node.style.cssText = v;
    else node.setAttribute(k, v);
  }
  for (const c of children.flat(Infinity)) {
    if (c == null || c === false) continue;
    node.append(c.nodeType ? c : document.createTextNode(String(c)));
  }
  return node;
};
const short = (d) => String(d).replace(/^Googology\./, "");
const enc = encodeURIComponent;
const count = (n, one, many) => `${n} ${n === 1 ? one : many || one + "s"}`;
const fileUrl = (x) => `${REPO}/blob/main/${x.file}${x.line ? `#L${x.line}-L${x.endLine}` : ""}`;
const plain = (text) => String(text || "").replace(/[`*]/g, "").replace(/\s+/g, " ").trim();
const firstSentence = (text) => {
  const t = plain(text);
  const m = t.match(/^.*?[.!?](?=\s|$)/);
  return m ? m[0] : t;
};
const withoutDoc = (code) => String(code || "").replace(/^\s*\/--[\s\S]*?-\/\s*\n/, "");

// The docstrings use backticks and *asterisks*; nothing else is interpreted.
function prose(text) {
  const frag = document.createDocumentFragment();
  String(text || "").trim().split(/\n\s*\n/).forEach((para, i) => {
    const p = el("p");
    if (i === 0 && para.length > 260 && /^[A-Za-z]/.test(para)) p.className = "drop";
    for (const part of para.replace(/\s*\n\s*/g, " ").split(/(`[^`]+`|\*[^*]+\*)/)) {
      if (!part) continue;
      if (part[0] === "`") p.append(el("code", {}, doc(part.slice(1, -1))));
      else if (part[0] === "*" && part.length > 2) p.append(el("em", {}, part.slice(1, -1)));
      else p.append(...doc(part));
    }
    frag.append(p);
  });
  return frag;
}

// Running text from a docstring: arrows and long numerals are set as in names, identifiers are left alone.
const doc = (text) => nm(text, false);

// Notation. Arrows are drawn by CSS, an underscore sets a subscript, and a long numeral is
// set in groups of three. The text itself is unchanged, so copying a name gives it back.
function nm(text, subs = true) {
  const s = String(text), out = [];
  const re = subs ? /([\u2190-\u21ff]+)|_(\{[^}]*\}|[A-Za-z0-9]+)|(\d{5,})/g : /((?:[\u2190-\u21ff] ?)*[\u2190-\u21ff])|(\t)|(\d{5,})/g;
  let last = 0, m;
  while ((m = re.exec(s))) {
    if (m.index > last) out.push(s.slice(last, m.index));
    if (m[1]) out.push(el("span", { class: "arr" }, [...m[1].replace(/ /g, "")].map((ch) => (ch === "↑" ? el("i", {}, ch) : ch))));
    else if (m[2]) out.push(el("sub", {}, m[2].replace(/[{}]/g, "")));
    else {
      const d = m[3], groups = [];
      for (let i = d.length; i > 0; i -= 3) groups.unshift(d.slice(Math.max(0, i - 3), i));
      out.push(el("span", { class: "dg" }, groups.map((x) => el("span", {}, x))));
    }
    last = re.lastIndex;
  }
  if (last < s.length) out.push(s.slice(last));
  return out;
}

const STATUS = { proved: "Proved in Lean", claimed: "Claimed, not proved", open: "Open", nonstandard: "Non-standard axiom" };
const status = (s, text) => el("span", { class: "st " + s }, text || STATUS[s] || s);
const tag = (text) => el("span", { class: "tag" }, text);
const sym = (text, cls) => el("span", { class: "sym" + (cls ? " " + cls : "") }, text);
const sheet = (label, ...children) => el("section", { class: "sheet" }, label ? tag(label) : null, children);
const sec = (no, title, note, first) => el("header", { class: "sec" + (first ? " first" : "") }, el("span", { class: "no" }, no ? "§ " + no : ""), el("h2", {}, title), note ? el("p", {}, note) : null);

function copyButton(text, label) {
  const btn = el("button", { type: "button" }, label);
  btn.addEventListener("click", async () => {
    try { await navigator.clipboard.writeText(text); btn.textContent = "Copied"; } catch { btn.textContent = "Select it"; }
    setTimeout(() => (btn.textContent = label), 1500);
  });
  return btn;
}
const cmdLine = (text, label = "Copy") => el("div", { class: "cmd" }, el("code", {}, text), copyButton(text, label));

// A small highlighter for Lean. `sorry` stands out: it is the hole a contributor fills.
const LEAN = /(\/-[\s\S]*?-\/|--[^\n]*)|(@\[[^\]]*\])|("(?:[^"\\]|\\.)*")|\b(sorry)\b|\b(theorem|lemma|def|noncomputable|abbrev|instance|structure|inductive|namespace|open|import|by|fun|match|with|where|if|then|else|show|from|have|let|in|at|do|example|variable|section|end)\b|\b(\d[\d_]*)\b/g;
const SHELL = /(#[^\n]*)/g;
function highlight(code, lang) {
  const out = el("code"), src = String(code).replace(/\s+$/, "");
  const re = lang === "lean" ? LEAN : SHELL, cls = lang === "lean" ? [null, "t-com", "t-at", "t-str", "t-sorry", "t-kw", "t-num"] : [null, "t-com"];
  re.lastIndex = 0;
  let last = 0, m;
  while ((m = re.exec(src))) {
    if (m.index > last) out.append(src.slice(last, m.index));
    const k = m.findIndex((x, i) => i > 0 && x != null);
    out.append(el("span", { class: cls[k] }, m[0]));
    last = re.lastIndex;
  }
  if (last < src.length) out.append(src.slice(last));
  return out;
}
function codeBlock(code, { lang = "lean", caption, href } = {}) {
  const label = caption || (lang === "lean" ? "Lean 4" : "Shell");
  return el("div", { class: "code" },
    el("div", { class: "cap" }, href ? el("a", { class: "tag", href, rel: "noopener" }, label + " ↗") : tag(label), copyButton(String(code), "Copy")),
    el("pre", {}, highlight(code, lang)));
}

// ---------- the model: everything the pages need, computed once from graph.json ----------

function buildModel(g) {
  const byId = new Map(g.nodes.map((n) => [n.id, n]));
  const nums = g.nodes.filter((n) => n.kind === "num");
  const order = new Map(g.order.map((e) => [e.lhs + "|" + e.rhs, e]));
  const isLit = (n) => n.lit != null;
  // A numeral can exceed what a JSON number holds, so its value is read from the title.
  const litValue = (n) => BigInt(n.title);

  // "le" or "lt" when a is known to be at most b.
  const rel = (a, b, withClaims) => {
    if (a.id === b.id) return "le";
    if (isLit(a) && isLit(b)) {
      const x = litValue(a), y = litValue(b);
      return x < y ? "lt" : x === y ? "le" : null;
    }
    const e = order.get(a.id + "|" + b.id);
    if (!e) return null;
    if (!withClaims && e.status !== "proved") return null;
    return e.rel;
  };

  // Numbers proved equal form one class.
  const parent = new Map(nums.map((n) => [n.id, n.id]));
  const find = (x) => { while (parent.get(x) !== x) x = parent.get(x); return x; };
  for (const a of nums) for (const b of nums) {
    if (a.id < b.id && rel(a, b, false) && rel(b, a, false)) parent.set(find(a.id), find(b.id));
  }
  const groups = new Map();
  for (const n of nums) {
    const r = find(n.id);
    if (!groups.has(r)) groups.set(r, []);
    groups.get(r).push(n);
  }
  // Within a class: a named number first, then an applied function, then a numeral.
  const rank = (n) => (isLit(n) ? 2 : n.natArg == null ? 0 : 1);
  const classes = [...groups.values()].map((ms) => ms.sort((x, y) => rank(x) - rank(y) || x.title.length - y.title.length));
  const classOf = new Map();
  classes.forEach((C) => C.forEach((n) => classOf.set(n.id, C)));
  const cRel = (A, B, withClaims) => rel(A[0], B[0], withClaims);
  const below = (A, B, withClaims) => A !== B && cRel(A, B, withClaims) && !cRel(B, A, withClaims);
  const name = (C) => C[0].title;

  // Smallest first, as far as the proofs say.
  const sorted = classes
    .map((C) => ({ C, n: classes.filter((D) => below(D, C, false)).length, m: classes.filter((D) => below(D, C, true)).length }))
    .sort((x, y) => x.n - y.n || x.m - y.m)
    .map((x) => x.C);

  // The longest proved chain is the spine of the ladder.
  const best = sorted.map(() => 1), prev = sorted.map(() => -1);
  for (let i = 0; i < sorted.length; i++) for (let j = 0; j < i; j++) {
    if (below(sorted[j], sorted[i], false) && best[j] + 1 > best[i]) { best[i] = best[j] + 1; prev[i] = j; }
  }
  let end = 0;
  for (let i = 1; i < sorted.length; i++) if (best[i] > best[end]) end = i;
  const chain = [];
  for (let i = end; i >= 0; i = prev[i]) chain.unshift(sorted[i]);
  const inChain = new Set(chain);
  const floating = sorted.filter((C) => !inChain.has(C));

  // Where a class off the chain sits along the chain.
  const span = (F, withClaims) => {
    let lo = null, hi = null;
    chain.forEach((C, i) => {
      if (cRel(C, F, withClaims)) lo = i;
      if (hi == null && cRel(F, C, withClaims)) hi = i;
    });
    return { lo, hi };
  };

  // The closest proved neighbours of a class.
  const nearestBelow = (C) => {
    const B = classes.filter((D) => below(D, C, false));
    return B.filter((D) => !B.some((E) => below(D, E, false)));
  };
  const nearestAbove = (C) => {
    const A = classes.filter((D) => below(C, D, false));
    return A.filter((D) => !A.some((E) => below(E, D, false)));
  };

  // What is known about a pair, read from A to B.
  const pairInfo = (A, B) => {
    if (A === B) return { state: "same", sym: "=" };
    for (const withClaims of [false, true]) {
      const ab = cRel(A, B, withClaims), ba = cRel(B, A, withClaims);
      if (!ab && !ba) continue;
      const state = withClaims ? "claimed" : "proved";
      if (ab && ba) return { state, sym: "=", lo: A, hi: B, strict: false };
      const strict = (ab || ba) === "lt";
      return ab ? { state, sym: strict ? "<" : "≤", lo: A, hi: B, strict } : { state, sym: strict ? ">" : "≥", lo: B, hi: A, strict };
    }
    return { state: "open", sym: "?" };
  };
  const pairHref = (A, B) => `#/pair/${enc(A[0].id)}/${enc(B[0].id)}`;

  // The steps a comparison can be built from: declared theorems, their instances, and arithmetic.
  const adj = new Map();
  const link = (from, to, step) => { if (!adj.has(from)) adj.set(from, []); adj.get(from).push({ from, to, ...step }); };
  const isNum = (id) => byId.get(id) && byId.get(id).kind === "num";
  const symOf = (r) => (r === "lt" ? "<" : r === "eq" ? "=" : "≤");
  for (const e of g.edges) {
    if (!isNum(e.lhs) || !isNum(e.rhs) || !["lt", "le", "eq"].includes(e.rel)) continue;
    const step = { sym: symOf(e.rel), strict: e.rel === "lt", proved: e.status === "proved", decl: e.decl, edge: e };
    link(e.lhs, e.rhs, step);
    if (e.rel === "eq") link(e.rhs, e.lhs, step);
  }
  for (const d of g.derived) {
    const step = { sym: symOf(d.rel), strict: d.rel === "lt", proved: d.status === "proved", decl: d.from, derived: true };
    link(d.lhs, d.rhs, step);
    if (d.rel === "eq") link(d.rhs, d.lhs, step);
  }
  const lits = nums.filter(isLit);
  for (const a of lits) for (const b of lits) {
    if (litValue(a) < litValue(b)) link(a.id, b.id, { sym: "<", strict: true, proved: true, arith: true });
  }
  // The shortest list of steps from a to b; with wantStrict, one that has a strict step.
  const path = (a, b, withClaims, wantStrict) => {
    const key = (id, s) => id + "\u0000" + (s ? 1 : 0);
    const seen = new Map([[key(a, false), null]]);
    const queue = [[a, false]];
    while (queue.length) {
      const [id, s] = queue.shift();
      if (id === b && (s || !wantStrict)) {
        const steps = [];
        for (let k = key(id, s); seen.get(k); k = seen.get(k).back) steps.unshift(seen.get(k).step);
        return steps;
      }
      for (const step of adj.get(id) || []) {
        if (!withClaims && !step.proved) continue;
        const s2 = s || step.strict, k = key(step.to, s2);
        if (seen.has(k)) continue;
        seen.set(k, { back: key(id, s), step });
        queue.push([step.to, s2]);
      }
    }
    return null;
  };
  const stepsOf = (info) => (info.lo ? path(info.lo[0].id, info.hi[0].id, info.state === "claimed", info.strict) || [] : []);

  // The tasks: pairs of classes that no proof settles.
  const tasks = [];
  let pairCount = 0;
  for (let i = 0; i < classes.length; i++) for (let j = i + 1; j < classes.length; j++) {
    let A = classes[i], B = classes[j];
    if (A.every(isLit) && B.every(isLit)) continue;
    pairCount++;
    if (cRel(A, B, false) || cRel(B, A, false)) continue;
    const ab = cRel(A, B, true), ba = cRel(B, A, true);
    if (!ab && ba) [A, B] = [B, A];
    const ids = (C) => new Set(C.map((n) => n.id));
    const a = ids(A), b = ids(B);
    const claims = g.edges.filter((e) => e.status !== "proved" && ((a.has(e.lhs) && b.has(e.rhs)) || (b.has(e.lhs) && a.has(e.rhs))));
    tasks.push({ A, B, kind: ab || ba ? "claimed" : "open", rel: ab || ba || null, claims, href: pairHref(A, B) });
  }
  tasks.sort((x, y) => (x.kind === "claimed" ? 0 : 1) - (y.kind === "claimed" ? 0 : 1));
  const tasksOfHead = (decl) => tasks.filter((t) => [...t.A, ...t.B].some((n) => n.head === decl));
  const edgesOfHead = (decl) => g.edges.filter((e) => (byId.get(e.lhs) || {}).head === decl || (byId.get(e.rhs) || {}).head === decl);

  return { g, byId, nums, isLit, classes, classOf, sorted, cRel, below, name, chain, floating, span, nearestBelow, nearestAbove, pairInfo, pairHref, stepsOf, tasks, pairCount, tasksOfHead, edgesOfHead };
}

// ---------- shared pieces ----------

let M;
const T = (id) => (M.byId.get(id) ? M.byId.get(id).title : id);
const headHref = (decl) => `#/n/${enc(short(decl))}`;
const theoremHref = (decl) => `#/t/${enc(short(decl))}`;
const nodeLink = (n, text) => (n && n.head ? el("a", { href: headHref(n.head) }, nm(text || n.title)) : el("span", {}, nm(text || (n ? n.title : ""))));
const leanExpr = (n) => (n.lit != null ? `(${n.title} : ℕ∞)` : n.natArg != null ? `${short(n.head)} ${n.natArg}` : short(n.head));
const leanName = (n) => (n.lit != null ? n.title : n.natArg != null ? `${short(n.head)}_${n.natArg}` : short(n.head));
const theoremsIn = (steps) => [...new Set(steps.filter((s) => s.decl).map((s) => s.decl))];

function edgeText(e) {
  const L = T(e.lhs), R = T(e.rhs);
  if (e.rel === "le") return `${L} ≤ ${R}`;
  if (e.rel === "lt") return `${L} < ${R}`;
  if (e.rel === "eq") return `${L} = ${R}`;
  if (e.rel === "mono") return `${L} never decreases as n grows`;
  if (e.rel === "strictMono") return `${L} is strictly increasing in n`;
  const N = e.params[0];
  const range = N > 0 ? `for every n ≥ ${N}` : "for every n";
  if (e.rel === "leFrom") return `${L} ≤ ${R} ${range}`;
  if (e.rel === "leAffine") return `${L} ≤ ${R} with n replaced by ${e.params[1]}·n + ${e.params[2]}, ${range}`;
  return `${L} ? ${R}`;
}

const classNames = (C) => C.map((n, i) => [i ? " = " : null, nodeLink(n)]);
const classList = (Cs, none) => (Cs.length ? Cs.map((C, i) => [i ? ", " : null, nodeLink(C[0])]) : el("span", { class: "muted" }, none));

function taskItem(t) {
  return el("li", {}, el("a", { href: t.href },
    el("span", { class: "pair" }, nm(M.name(t.A)), sym(t.kind === "claimed" ? (t.rel === "lt" ? "<" : "≤") : "?"), nm(M.name(t.B))),
    status(t.kind, t.kind === "claimed" ? "Claimed" : "Not compared"),
    el("span", { class: "go" }, "Prove it →")));
}
const taskList = (ts) => el("ul", { class: "rows" }, ts.map(taskItem));

function edgeTable(edges) {
  return el("div", { class: "table-wrap" }, el("table", { class: "list" },
    el("thead", {}, el("tr", {}, el("th", { class: "tag" }, "Statement"), el("th", { class: "tag" }, "Status"), el("th", { class: "tag" }, "Lean theorem"))),
    el("tbody", {}, edges.map((e) => el("tr", {},
      el("td", { class: "stmt" }, el("a", { href: theoremHref(e.decl) }, nm(edgeText(e)))),
      el("td", {}, status(e.status, e.status === "proved" ? "Proved" : null)),
      el("td", {}, el("a", { href: theoremHref(e.decl) }, el("code", {}, short(e.decl)))))))));
}

function numberCard(h) {
  const proved = M.edgesOfHead(h.decl).filter((e) => e.status === "proved").length;
  const open = M.tasksOfHead(h.decl).length;
  return el("a", { class: "ncard", href: headHref(h.decl) },
    el("div", { class: "top" }, tag(h.kind === "fn" ? "Function" : "Number"), el("code", { class: "tag" }, short(h.decl))),
    el("div", { class: "name" }, nm(h.title)),
    el("p", { class: "blurb" }, doc(firstSentence(h.doc) || "No description yet.")),
    el("div", { class: "counts" }, proved ? status("proved", count(proved, "theorem")) : null, open ? status("open", `${open} open`) : status("proved", "Nothing open")));
}

// A chain of names with one link per step: a < b < c.
function chainLine(first, steps) {
  const name = (id) => el("span", { class: "n" }, nm(T(id)));
  const out = [name(first)];
  for (const s of steps) {
    out.push(" ", s.decl
      ? el("a", { class: "rel" + (s.proved ? "" : " claimed"), href: theoremHref(s.decl), title: short(s.decl) + (s.derived ? " (an instance of it)" : "") }, s.sym)
      : el("span", { class: "rel", title: "arithmetic on numerals" }, s.sym));
    out.push(" ", name(s.to));
  }
  return el("div", { class: "chain" }, out);
}

// ---------- the comparator ----------

function verdict(A, B) {
  const info = M.pairInfo(A, B);
  const big = el("div", { class: "big" }, nm(M.name(A)), sym(info.sym), nm(M.name(B)));
  if (info.state === "same") return el("div", { class: "verdict" }, big, el("p", {}, "That is one and the same number. Pick two different ones."));
  if (info.state === "open") {
    return el("div", { class: "verdict open" }, big, status("open", "Open: nobody has compared these two"),
      el("p", {}, "No proof and no recorded claim says which one is bigger. The first proof that Lean accepts settles it."),
      el("div", { class: "go" }, el("a", { class: "btn signal", href: M.pairHref(A, B) }, "Prove it →")));
  }
  const steps = M.stepsOf(info), n = theoremsIn(steps).length;
  if (info.state === "claimed") {
    const src = steps.map((s) => s.edge && !s.proved && s.edge.source).find(Boolean);
    return el("div", { class: "verdict claimed" }, big, status("claimed", "Claimed in the literature, not proved here"),
      steps.length > 1 ? chainLine(info.lo[0].id, steps) : null,
      el("p", {}, src ? `Stated by ${src}. ` : "", "Lean has not checked it. A proof turns the claim into a theorem."),
      el("div", { class: "go" }, el("a", { class: "btn signal", href: M.pairHref(A, B) }, "Prove it →")));
  }
  return el("div", { class: "verdict" }, big, status("proved", n ? `Proved in Lean, from ${count(n, "theorem")}` : "Proved by arithmetic"),
    steps.length ? chainLine(info.lo[0].id, steps) : null,
    el("div", { class: "go" }, el("a", { class: "btn ghost small", href: M.pairHref(A, B) }, "Read the proof path →")));
}

function comparator() {
  const list = [...M.sorted].reverse();
  const options = () => list.map((C, i) => el("option", { value: i }, M.name(C) + (C.length > 1 ? `  (= ${C[1].title})` : "")));
  const a = el("select", { "aria-label": "First number" }, options());
  const b = el("select", { "aria-label": "Second number" }, options());
  const out = el("div", { "aria-live": "polite" });
  const show = () => out.replaceChildren(verdict(list[a.value], list[b.value]));
  const set = (A, B) => { a.value = list.indexOf(A); b.value = list.indexOf(B); show(); };
  a.addEventListener("change", show);
  b.addEventListener("change", show);

  const byName = (t) => list.find((C) => C.some((n) => n.title === t));
  let longest = null;
  for (const A of list) for (const B of list) {
    const info = M.pairInfo(A, B);
    if (info.state !== "proved" || info.lo !== A) continue;
    const k = M.stepsOf(info).length;
    if (!longest || k > longest.k) longest = { A, B, k };
  }
  const quick = (label, fn) => { const btn = el("button", { type: "button" }, label); btn.addEventListener("click", fn); return btn; };
  const openOnes = M.tasks;
  let turn = 0;

  const g1 = byName("Googol"), g2 = byName("Graham's number");
  if (g1 && g2 && g1 !== g2) set(g1, g2);
  else if (longest) set(longest.A, longest.B);
  else { b.value = Math.min(1, list.length - 1); show(); }

  return el("section", { class: "sheet ink cmp" },
    el("div", { class: "head" }, tag("Comparator"), tag(`${M.pairCount} pairs`)),
    el("div", { class: "picks" }, a, el("span", { class: "vs" }, "against"), b),
    el("div", { class: "quick" },
      openOnes.length ? quick("Show one nobody has proved", () => { const t = openOnes[turn++ % openOnes.length]; set(t.A, t.B); }) : null,
      longest ? quick("Show the longest proof", () => set(longest.A, longest.B)) : null,
      quick("Swap", () => set(list[b.value], list[a.value]))),
    out);
}

// ---------- the ladder ----------

function ladderView() {
  const { chain, floating } = M;
  const m = chain.length;
  const rungRow = (c) => 2 * (m - 1 - c) + 2;
  const lastRow = 2 * m + 1;
  const rows = ({ lo, hi }) => ({ start: hi == null ? 1 : rungRow(hi) + 1, end: lo == null ? lastRow + 1 : rungRow(lo) });

  // Numbers off the chain share a column when their ranges do not overlap.
  const floats = floating
    .map((F) => { const p = M.span(F, false), q = M.span(F, true); return { F, p, q, sp: rows(p), sq: rows(q) }; })
    .sort((x, y) => x.sp.start - y.sp.start || y.sp.end - x.sp.end);
  const lanes = [];
  for (const f of floats) {
    let k = lanes.findIndex((e) => e <= f.sp.start);
    if (k < 0) { k = lanes.length; lanes.push(0); }
    lanes[k] = f.sp.end;
    f.lane = k;
  }

  const ladder = el("div", { class: "ladder", style: `grid-template-columns: minmax(320px, 1fr) repeat(${lanes.length}, minmax(190px, 230px));` });
  ladder.append(el("div", { class: "spine", style: `grid-row: 1 / span ${lastRow}` }));
  ladder.append(el("div", { class: "zone", style: "grid-row:1" }, tag("bigger")));
  chain.forEach((C, c) => {
    ladder.append(el("div", { class: "rung", style: `grid-row:${rungRow(c)}` },
      el("div", { class: "name" }, nodeLink(C[0])),
      C.length > 1 ? el("div", { class: "alias" }, C.slice(1).map((n) => [el("span", { class: "eq" }, "="), nodeLink(n)])) : null));
    if (c > 0) {
      const info = M.pairInfo(chain[c - 1], C), steps = M.stepsOf(info), names = theoremsIn(steps);
      ladder.append(el("div", { class: "step", style: `grid-row:${rungRow(c) + 1}` },
        el("a", { href: M.pairHref(chain[c - 1], C), title: `${M.name(chain[c - 1])} ${info.sym} ${M.name(C)}` },
          el("b", {}, info.sym), names.length === 1 && steps.length === 1 ? short(names[0]) : count(steps.length, "step"))));
    }
  });
  ladder.append(el("div", { class: "zone", style: `grid-row:${lastRow}` }, tag("smaller")));

  for (const { F, p, q, sp, sq, lane } of floats) {
    const known = [p.lo != null ? `above ${M.name(chain[p.lo])}` : null, p.hi != null ? `below ${M.name(chain[p.hi])}` : null].filter(Boolean);
    const claimed = [];
    if (q.lo !== p.lo && q.lo != null) claimed.push(`above ${M.name(chain[q.lo])}`);
    if (q.hi !== p.hi && q.hi != null) claimed.push(`below ${M.name(chain[q.hi])}`);
    const href = F[0].head ? headHref(F[0].head) : null;
    ladder.append(el(href ? "a" : "div", { class: "dim" + (p.hi == null ? " no-top" : "") + (p.lo == null ? " no-bot" : ""), href, style: `grid-column:${lane + 2}; grid-row:${sp.start} / ${sp.end}` },
      p.hi != null ? el("i", { class: "cap t" }) : null, p.lo != null ? el("i", { class: "cap b" }) : null,
      el("span", { class: "text" }, el("b", {}, nm(F.map((n) => n.title).join(" = "))),
        known.length ? el("span", { class: "ln" }, status("proved", "Proved"), " " + known.join(", ")) : el("span", { class: "ln" }, status("open", "No bound proved yet")),
        claimed.length ? el("span", { class: "ln" }, status("claimed", "Claimed"), " " + claimed.join(", ")) : null)));
    if (claimed.length) ladder.append(el("div", { class: "claim-range", style: `grid-column:${lane + 2}; grid-row:${sq.start} / ${sq.end}` }, el("i")));
  }

  return [
    el("div", { class: "ladder-wrap" }, ladder),
    el("div", { class: "legend" },
      el("span", {}, el("i"), "Proved: every step on the scale is a theorem"),
      floating.length ? el("span", {}, el("i", { style: "width:0;height:18px;border-top:0;border-left:1.5px solid var(--ink-2)" }), "Where a number can still be, by proof") : null,
      floats.some((f) => f.q.lo !== f.p.lo || f.q.hi !== f.p.hi) ? el("span", {}, el("i", { class: "c" }), "Where it is if the claims hold") : null),
  ];
}

// ---------- the map ----------

function matrixView() {
  const list = [...M.sorted].reverse();
  const word = { "<": "is smaller than", ">": "is bigger than", "≤": "is at most", "≥": "is at least", "=": "equals", "?": "has not been compared with" };
  const big = el("div", { class: "big" }, "Point at a cell.");
  const line = el("div", {}, el("p", { class: "fine" }, "Each cell is one pair of numbers. A click opens its proof, or the task of proving it."));
  const cols = list.map((C) => el("th", { class: "col", scope: "col" }, el("span", {}, nm(M.name(C)))));
  const rowHeads = [];
  const body = list.map((R, r) => {
    const th = el("th", { class: "row", scope: "row" }, nodeLink(R[0]));
    rowHeads.push(th);
    return el("tr", {}, th, list.map((C, c) => {
      if (R === C) return el("td", { class: "self" });
      const info = M.pairInfo(R, C);
      return el("td", { class: info.state, "data-r": r, "data-c": c },
        el("a", { href: M.pairHref(R, C), "aria-label": `${M.name(R)} ${word[info.sym]} ${M.name(C)}: ${info.state}` }, info.sym));
    }));
  });
  const table = el("table", { class: "matrix" }, el("thead", {}, el("tr", {}, el("th"), cols)), el("tbody", {}, body));
  let hot = [];
  const point = (ev) => {
    const td = ev.target.closest && ev.target.closest("td[data-r]");
    if (!td) return;
    const R = list[td.dataset.r], C = list[td.dataset.c], info = M.pairInfo(R, C);
    hot.forEach((x) => x.classList.remove("hot"));
    hot = [rowHeads[td.dataset.r], cols[td.dataset.c]];
    hot.forEach((x) => x.classList.add("hot"));
    big.replaceChildren(...nm(M.name(R)), sym(info.sym), ...nm(M.name(C)));
    const n = info.lo ? theoremsIn(M.stepsOf(info)).length : 0;
    line.replaceChildren(
      status(info.state, info.state === "proved" ? (n ? `Proved, from ${count(n, "theorem")}` : "Proved by arithmetic") : info.state === "claimed" ? "Claimed, not proved" : "Open: not compared"),
      el("p", { class: "fine", style: "margin-top:8px" }, info.state === "proved" ? "Click to read the proof path." : "Click to see the statement to prove."));
  };
  table.addEventListener("mouseover", point);
  table.addEventListener("focusin", point);

  const c = { proved: 0, claimed: 0, open: 0 };
  for (let i = 0; i < list.length; i++) for (let j = i + 1; j < list.length; j++) c[M.pairInfo(list[i], list[j]).state]++;
  return el("div", { class: "matrix-note" },
    el("div", {}, el("div", { class: "matrix-wrap" }, table),
      el("div", { class: "legend" }, status("proved", `${c.proved} proved`), status("claimed", `${c.claimed} claimed, not proved`), status("open", `${c.open} open`))),
    el("aside", { class: "sheet readout" }, tag("Reading"), big, line));
}

// ---------- pages ----------

function homePage() {
  const { g, tasks } = M;
  const proved = g.edges.filter((e) => e.status === "proved");
  const claimed = g.edges.filter((e) => e.status !== "proved");
  const claimedTasks = tasks.filter((t) => t.kind === "claimed");
  const openTasks = tasks.filter((t) => t.kind === "open");
  const pairs = M.pairCount, settled = pairs - tasks.length;

  const hero = el("section", { class: "hero" },
    el("div", {},
      el("div", { class: "eyebrow" }, tag(`A register of large numbers · Lean ${g.lean || "4"}`)),
      el("h1", {}, "Large numbers, compared by proof.", el("em", {}, tasks.length ? "Prove the next one." : "Add the next one.")),
      el("p", { class: "lede" }, "Every number here is a definition in Lean 4, and every “bigger than” is a theorem that Lean has checked. Where nobody has a proof yet, the page says so, and ", el("b", {}, "the proof is yours to write.")),
      cmdLine(`Read ${JOIN} and follow it.`, "Copy for your agent"),
      el("p", { class: "fine" }, "Paste that line into Claude Code, Codex, Cursor or any agent that can run a shell. It picks an open comparison, proves it and prepares the pull request. By hand, the same steps are on the ", el("a", { href: "#/contribute" }, "Contribute"), " page."),
      el("div", { class: "actions" }, el("a", { class: "btn signal", href: "#/open" }, `See the ${count(tasks.length, "comparison")} to prove`), el("a", { class: "btn ghost", href: "#/numbers" }, "Browse the numbers"))),
    comparator());

  const cell = (label, value, note) => el("div", {}, tag(label), el("div", { class: "v" }, value), el("div", { class: "d" }, note));
  const block = el("section", { class: "block", "aria-label": "The register in figures" },
    cell("Numbers", g.heads.length, "numbers and functions, each a definition in Lean"),
    cell("Theorems", proved.length, "comparisons proved, with no sorry and only the standard axioms"),
    cell("Claims", claimed.length, "stated in the literature, waiting for a proof"),
    cell("Open", openTasks.length, "pairs nobody has compared"),
    el("div", {}, tag("Pairs settled by proof"),
      el("div", { class: "v" }, settled, el("small", {}, ` of ${pairs}`)),
      el("div", { class: "meter", role: "img", "aria-label": `${settled} pairs proved, ${claimedTasks.length} only claimed, ${openTasks.length} open, of ${pairs}` },
        settled ? el("i", { class: "p", style: `flex:${settled}` }) : null,
        claimedTasks.length ? el("i", { class: "c", style: `flex:${claimedTasks.length}` }) : null,
        openTasks.length ? el("i", { class: "o", style: `flex:${openTasks.length}` }) : null),
      el("div", { class: "key" }, status("proved", `${settled} proved`), status("claimed", `${claimedTasks.length} claimed`), status("open", `${openTasks.length} open`))));

  const start = el("div", { class: "cols" },
    el("section", { class: "sheet" }, tag("Claims waiting for a proof"),
      claimedTasks.length ? taskList(claimedTasks.slice(0, 6)) : el("p", { class: "empty" }, "Every recorded claim has a proof."),
      el("p", { class: "fine", style: "margin-top:12px" }, "The literature says which one is bigger, and the claim is kept with its source. What is missing is the Lean proof.")),
    el("section", { class: "sheet open" }, tag("Pairs nobody has compared"),
      openTasks.length ? taskList(openTasks.slice(0, 6)) : el("p", { class: "empty" }, "Every pair is settled."),
      openTasks.length > 6 ? el("a", { class: "more", href: "#/open" }, `All ${openTasks.length} open pairs →`) : null));

  const how = el("div", { class: "cols three" },
    sheet("How it goes", el("ol", { class: "steps" },
      el("li", {}, el("strong", {}, "Pick."), " Open a comparison. Its page has the exact Lean statement and what is already known about both numbers."),
      el("li", {}, el("strong", {}, "Prove."), " Write the theorem, tag it ", el("code", {}, "@[googol_edge]"), " and run ", el("code", {}, "./scripts/check.sh"), " until it passes."),
      el("li", {}, el("strong", {}, "Send."), " One pull request with that one theorem. When it is merged, every page redraws from the new graph."))),
    sheet("What you can add",
      el("p", {}, el("strong", {}, "A proof"), " of an open comparison or of a recorded claim."),
      el("p", {}, el("strong", {}, "A number"), ": a definition in Lean. Its docstring is the text of its page."),
      el("p", {}, el("strong", {}, "A claim"), ": a comparison from a paper or a wiki, with its source, for someone to prove."),
      el("p", {}, el("strong", {}, "Better text"), ": history, dates and sources, by editing a docstring.")),
    sheet("Why you can trust it",
      el("p", {}, "A proof checker decides what counts, not a person. A proof with ", el("code", {}, "sorry"), " or an extra axiom is never shown as proved."),
      el("p", {}, "You do not have to take this site's word for it: clone the library and run the same check."),
      el("a", { class: "more", href: "#/contribute" }, "How to contribute and verify →")));

  return {
    title: "Googology: large numbers, compared by proof",
    nodes: [hero, block,
      sec("01", "The ladder", "Bigger numbers are higher. The scale on the left is the longest chain in which every step is a theorem; each step names the theorem. A number to the right is not pinned to one place yet: its line covers the part of the scale where it can still be."),
      ladderView(),
      sec("02", "The map of what is known", "Every pair of numbers, read from the row to the column. A solid cell is a theorem. The dotted ones are open: that is where the work is."),
      matrixView(),
      sec("03", "Where to start", "Each line is one theorem that nobody has proved here yet."),
      start,
      sec("04", "The numbers", "Each one is a definition in Lean with a page of its own: what it is, where it comes from, and everything proved about it."),
      el("div", { class: "grid" }, g.heads.map(numberCard)),
      sec("05", "Take part", "Everything on this site comes from one Lean library. You change the site by changing the library."),
      how],
  };
}

const pageHead = (crumbs, h1, lede, meta) => el("header", { class: "page-head" },
  crumbs ? el("div", { class: "crumbs tag" }, crumbs.map((c, i) => [i ? el("span", { class: "sep" }, "/") : null, c])) : null,
  el("h1", {}, h1), lede ? el("p", { class: "lede" }, lede) : null, meta ? el("div", { class: "meta" }, meta) : null);

function numbersPage() {
  const hs = M.g.heads;
  return {
    title: "Numbers · Googology", nav: "numbers",
    nodes: [
      pageHead(null, "Numbers", [`${count(hs.length, "definition")} in Lean so far: single numbers, and functions that give a number for each n. To add one, see `, el("a", { href: "#/contribute" }, "Contribute"), "."]),
      el("div", { class: "grid" }, hs.map(numberCard))],
  };
}

function mapPage() {
  return {
    title: "Map · Googology", nav: "map",
    nodes: [
      pageHead(null, "The map of what is known", `${count(M.pairCount, "pair")} of numbers, read from the row to the column. Numbers proved equal share one row.`),
      matrixView(),
      sec("", "The ladder", "The same knowledge as a scale. Bigger numbers are higher, and each step names its theorem."),
      ladderView()],
  };
}

function versusList(C) {
  const list = [...M.sorted].reverse();
  return el("ul", { class: "versus" }, list.map((D) => {
    if (D === C) return el("li", { class: "me" }, el("div", {}, sym("•"), el("span", { class: "nm" }, nm(C.map((n) => n.title).join(" = "))), tag("this number")));
    const info = M.pairInfo(C, D);
    return el("li", { class: info.state }, el("a", { href: M.pairHref(C, D) },
      sym(info.sym), el("span", { class: "nm" }, nm(M.name(D))),
      status(info.state, info.state === "proved" ? "Proved" : info.state === "claimed" ? "Claimed" : "Open")));
  }));
}

function numberPage(key) {
  const h = M.g.heads.find((x) => short(x.decl) === key);
  if (!h) return notFound(`There is no number called “${key}” in the register.`);
  const edges = M.edgesOfHead(h.decl);
  const proved = edges.filter((e) => e.status === "proved");
  const tasks = M.tasksOfHead(h.decl);
  const isFn = h.kind === "fn";
  const C = M.classOf.get(h.decl);

  const main = [];
  main.push(sheet("About", el("div", { class: "prose" }, h.doc ? prose(h.doc) : el("p", { class: "muted" }, "Nobody has written a description yet. It goes in the docstring of the definition."))));
  main.push(sheet("Definition", codeBlock(withoutDoc(h.code), { caption: `${h.file}:${h.line}`, href: fileUrl(h) })));

  if (!isFn && C) {
    main.push(sheet(`${h.title} against every other number`, versusList(C),
      el("p", { class: "fine", style: "margin-top:12px" }, "Read each line from this number: “<” means it is the smaller one. Every line opens the proof, or the task of proving it.")));
  } else if (isFn) {
    const values = M.g.nodes.filter((n) => n.head === h.decl && n.natArg != null).sort((x, y) => x.natArg - y.natArg);
    main.push(sheet("Values that appear in the graph", values.length ? el("div", { class: "table-wrap" }, el("table", { class: "list" },
      el("thead", {}, el("tr", {}, el("th", { class: "tag" }, "Value"), el("th", { class: "tag" }, "Proved bigger than"), el("th", { class: "tag" }, "Proved smaller than"))),
      el("tbody", {}, values.map((n) => {
        const D = M.classOf.get(n.id);
        const same = D.filter((x) => x.id !== n.id);
        return el("tr", {},
          el("td", { class: "stmt" }, nm(n.title), same.length ? el("span", { class: "muted" }, " = ", same.map((x, i) => [i ? " = " : null, nodeLink(x)])) : null),
          el("td", {}, classList(M.nearestBelow(D), "nothing yet")),
          el("td", {}, classList(M.nearestAbove(D), "nothing yet")));
      })))) : el("p", { class: "empty" }, "No value of this function appears in a comparison yet.")));
  }
  main.push(sheet(`Theorems that mention it (${edges.length})`, edges.length ? edgeTable(edges) : el("p", { class: "empty" }, "No theorem about it yet.")));

  const side = [];
  if (tasks.length) side.push(el("section", { class: "sheet open" }, tag("Put your agent on this number"),
    el("p", {}, `${count(tasks.length, "comparison")} with it ${tasks.length === 1 ? "is" : "are"} still open. Hand your agent this line:`),
    cmdLine(`Read ${JOIN} and prove an open comparison about ${short(h.decl)}.`),
    el("div", { style: "margin-top:14px" }, taskList(tasks.slice(0, 4))),
    tasks.length > 4 ? el("a", { class: "more", href: "#/open" }, `All open comparisons →`) : null));
  side.push(sheet("Details", el("dl", { class: "facts" },
    el("dt", {}, "Lean name"), el("dd", {}, el("code", {}, h.decl)),
    el("dt", {}, "Kind"), el("dd", {}, isFn ? "Function ℕ → ℕ∞" : "Number in ℕ∞"),
    el("dt", {}, "Source"), el("dd", {}, el("a", { href: fileUrl(h), rel: "noopener" }, `${h.file}:${h.line}`)),
    C && C.length > 1 ? [el("dt", {}, "Equal to"), el("dd", {}, C.filter((n) => n.id !== h.decl).map((n, i) => [i ? ", " : null, nodeLink(n)]))] : null)));
  side.push(sheet("Improve this page",
    el("p", {}, "The text under “About” is the docstring of the definition. To correct it, add history or cite a source, edit the docstring and send a pull request."),
    el("a", { class: "more", href: "#/contribute" }, "How to contribute →")));

  return {
    title: `${h.title} · Googology`, nav: "numbers",
    nodes: [
      pageHead([el("a", { href: "#/numbers" }, "Numbers"), isFn ? "Function" : "Number"], nm(h.title), doc(firstSentence(h.doc)),
        [proved.length ? status("proved", count(proved.length, "theorem")) : null, tasks.length ? status("open", `${tasks.length} open`) : status("proved", "Nothing open")]),
      el("div", { class: "detail" }, el("div", { class: "col" }, main), el("div", { class: "col side" }, side))],
  };
}

function openPage() {
  const claimed = M.tasks.filter((t) => t.kind === "claimed");
  const open = M.tasks.filter((t) => t.kind === "open");
  return {
    title: "Open comparisons · Googology", nav: "open",
    nodes: [
      pageHead(null, "Open comparisons", `${count(M.tasks.length, "pair")} of numbers that no proof settles yet. Each one is a theorem waiting for its first proof.`),
      el("div", { class: "sheet open", style: "margin-bottom:8px" }, tag("With an agent"),
        el("p", {}, "This line is enough to start. The agent picks one of the comparisons below, proves it and prepares the pull request."),
        cmdLine(`Read ${JOIN} and follow it.`)),
      sec("", `Claims waiting for a proof (${claimed.length})`, "The literature says which one is bigger. The Lean proof is missing."),
      claimed.length ? sheet(null, taskList(claimed)) : el("p", { class: "empty" }, "Every recorded claim has a proof."),
      sec("", `Not compared yet (${open.length})`, "No proof and no recorded claim. Finding out which one is bigger is part of the task."),
      open.length ? sheet(null, taskList(open)) : el("p", { class: "empty" }, "Every pair is settled.")],
  };
}

// One step of a proof path, in words.
function pathList(first, steps) {
  const node = (id) => el("li", { class: "node" }, nodeLink(M.byId.get(id), T(id)));
  const out = [node(first)];
  for (const s of steps) {
    const edge = s.decl && M.g.edges.find((e) => e.decl === s.decl);
    out.push(el("li", { class: "via" + (s.proved ? "" : " claimed") },
      el("div", { class: "how" }, sym(s.sym),
        s.arith ? "arithmetic on numerals"
          : [s.derived ? "an instance of " : null, el("a", { href: theoremHref(s.decl) }, el("code", {}, short(s.decl))), s.proved ? null : status("claimed", "claimed, not proved")]),
      edge && edge.doc ? el("p", {}, doc(firstSentence(edge.doc))) : null));
    out.push(node(s.to));
  }
  return el("ol", { class: "path" }, out);
}

function pairPage(aId, bId) {
  const A = M.classOf.get(aId), B = M.classOf.get(bId);
  if (!A || !B || A === B) return notFound("There is no such pair of numbers in the register.");
  const info = M.pairInfo(A, B);
  const a = A[0], b = B[0];
  const title = `${M.name(A)} ${info.sym} ${M.name(B)}`;
  const h1 = [nm(M.name(A)), sym(info.sym, info.state === "open" ? "open" : ""), nm(M.name(B))];
  const numbers = sheet("The two numbers", el("dl", { class: "facts" },
    el("dt", {}, "First"), el("dd", {}, classNames(A)),
    el("dt", {}, "Second"), el("dd", {}, classNames(B))));

  if (info.state === "proved") {
    const steps = M.stepsOf(info), used = theoremsIn(steps);
    return {
      title: `${title} · Googology`, nav: "map",
      nodes: [
        pageHead([el("a", { href: "#/map" }, "Map"), "Proved"], h1, null, [status("proved", used.length ? `Proved in Lean, from ${count(used.length, "theorem")}` : "Proved by arithmetic")]),
        el("div", { class: "banner" }, el("strong", {}, "Checked by Lean. "), "Each step below is a theorem that compiles from the definitions with no ", el("code", {}, "sorry"), " and only the standard axioms. Together they give the comparison."),
        el("div", { class: "detail" },
          el("div", { class: "col" },
            sheet(`Proof path: ${count(steps.length, "step")}`, pathList(info.lo[0].id, steps)),
            sheet("Can it be said more directly?", el("p", {}, "This path is the shortest one through the theorems in the library. A direct theorem, or a sharper one (a strict “<” where the path only gives “≤”), is a welcome contribution."),
              el("a", { class: "more", href: "#/contribute" }, "How to contribute →"))),
          el("div", { class: "col side" }, numbers,
            sheet("Theorems used", used.length ? el("ul", { class: "plain" }, used.map((d) => el("li", {}, el("a", { href: theoremHref(d) }, el("code", {}, short(d)))))) : el("p", { class: "muted" }, "None: both are numerals."))))],
    };
  }

  // An open pair is a task.
  const t = M.tasks.find((x) => (x.A === A && x.B === B) || (x.A === B && x.B === A));
  const claim = t && t.claims[0];
  const [lo, hi] = info.lo ? [info.lo[0], info.hi[0]] : [a, b];
  const stmt = `${leanExpr(lo)} < ${leanExpr(hi)}`;
  const skeleton = `@[googol_edge]\ntheorem ${leanName(lo)}_lt_${leanName(hi)} : ${stmt} := by\n  sorry`;
  const isClaim = info.state === "claimed";
  const known = (C) => el("dl", { class: "facts" },
    el("dt", {}, "Smaller than"), el("dd", {}, classList(M.nearestAbove(C), "nothing proved yet")),
    el("dt", {}, "It is"), el("dd", {}, el("strong", {}, classNames(C))),
    el("dt", {}, "Bigger than"), el("dd", {}, classList(M.nearestBelow(C), "nothing proved yet")));
  const steps = isClaim ? M.stepsOf(info) : [];

  const main = [];
  main.push(isClaim
    ? sheet("The exact statement to prove", claim ? codeBlock(withoutDoc(claim.code), { caption: `${claim.file}:${claim.line}`, href: fileUrl(claim) }) : codeBlock(skeleton),
        claim ? el("p", { class: "fine" }, "The statement is already in the library, with ", el("code", {}, "sorry"), " where the proof goes. Replace the ", el("code", {}, "sorry"), " and move the theorem to ", el("code", {}, "Googology/Catalog"), ".")
          : el("p", { class: "fine" }, "This follows from recorded claims, so no statement for it exists yet. Add the theorem above."))
    : sheet("The statement to prove, in one direction or the other", codeBlock(skeleton),
        el("p", { class: "fine" }, "Nobody has recorded which one is bigger. If it turns out the other way round, prove ", el("code", {}, `${leanExpr(hi)} < ${leanExpr(lo)}`), " instead. A theorem with ", el("code", {}, "≤"), " or ", el("code", {}, "="), " settles the pair as well.")));
  if (steps.length > 1) main.push(sheet("How it follows if the claims hold", pathList(info.lo[0].id, steps)));
  main.push(el("div", { class: "cols" }, sheet(`Known about ${M.name(A)}`, known(A)), sheet(`Known about ${M.name(B)}`, known(B))));
  main.push(sheet("How to send it", el("ol", { class: "steps" },
    el("li", {}, "Clone the repository and run ", el("code", {}, "./scripts/check.sh"), " once to see it pass."),
    el("li", {}, "Add the theorem to a file under ", el("code", {}, "Googology/Catalog"), ". Lemmas go next to it or under ", el("code", {}, "Googology/Notation"), "."),
    el("li", {}, "Run ", el("code", {}, "./scripts/check.sh"), " again. It must accept the proof: no ", el("code", {}, "sorry"), ", standard axioms only."),
    el("li", {}, "Open a pull request with this one comparison."))));

  const side = [
    el("section", { class: "sheet open" }, tag("Put your agent on it"),
      el("p", {}, "Hand your agent this line. The file it points to explains the setup, the rules and how to send the proof."),
      cmdLine(`Read ${JOIN} and prove: ${isClaim && claim ? short(claim.decl) : stmt}`)),
    sheet("Details", el("dl", { class: "facts" },
      el("dt", {}, "Status"), el("dd", {}, isClaim ? status("claimed") : status("open", "Open, not compared")),
      isClaim ? [el("dt", {}, "Source"), el("dd", {}, claim && claim.source ? claim.source : "follows from other claims")] : null,
      claim ? [el("dt", {}, "Lean name"), el("dd", {}, el("a", { href: theoremHref(claim.decl) }, el("code", {}, short(claim.decl))))] : null)),
    numbers,
  ];

  return {
    title: `${title} · Googology`, nav: "open",
    nodes: [
      pageHead([el("a", { href: "#/open" }, "Open comparisons"), isClaim ? "Claim" : "Not compared"], h1, null,
        [isClaim ? status("claimed", "Claimed in the literature, not proved here") : status("open", "Open: no proof and no claim")]),
      el("div", { class: "banner " + (isClaim ? "claimed" : "open") }, el("strong", {}, isClaim ? "Your task: prove it in Lean. " : "Your task: find out which one is bigger, and prove it in Lean. "),
        isClaim ? "The literature states this comparison and nobody has proved it here. A proof that Lean accepts turns the claim into a theorem."
          : "No proof and no recorded claim connects these two numbers. The first proof that Lean accepts settles the pair."),
      el("div", { class: "detail" }, el("div", { class: "col" }, main), el("div", { class: "col side" }, side))],
  };
}

function theoremsPage() {
  const proved = M.g.edges.filter((e) => e.status === "proved");
  const rest = M.g.edges.filter((e) => e.status !== "proved");
  return {
    title: "Theorems · Googology", nav: "theorems",
    nodes: [
      pageHead(null, "Theorems", `${count(proved.length, "comparison")} proved in Lean. Each row is one theorem, and its page shows the whole proof.`),
      sheet(null, edgeTable(proved)),
      rest.length ? [sec("", `Claims, not proved (${rest.length})`, "Statements from the literature, kept with their source until someone proves them."), sheet(null, edgeTable(rest))] : null,
      M.g.derived.length ? [
        sec("", `Instances (${M.g.derived.length})`, "A theorem about a function, or its monotonicity, gives one comparison for each value that appears in the graph. These are derived automatically."),
        sheet(null, el("div", { class: "table-wrap" }, el("table", { class: "list" },
          el("thead", {}, el("tr", {}, el("th", { class: "tag" }, "Comparison"), el("th", { class: "tag" }, "Status"), el("th", { class: "tag" }, "Instance of"))),
          el("tbody", {}, M.g.derived.map((e) => el("tr", {},
            el("td", { class: "stmt" }, nm(edgeText(e))), el("td", {}, status(e.status, e.status === "proved" ? "Proved" : null)),
            el("td", {}, el("a", { href: theoremHref(e.from) }, el("code", {}, short(e.from))))))))))] : null],
  };
}

function theoremPage(key) {
  const e = M.g.edges.find((x) => short(x.decl) === key);
  if (!e) return notFound(`There is no theorem called “${key}”.`);
  const isProved = e.status === "proved";
  const derived = M.g.derived.filter((d) => d.from === e.decl);
  const ends = [...new Set([e.lhs, e.rhs])].map((id) => M.byId.get(id)).filter(Boolean);
  const task = !isProved && M.tasks.find((t) => t.claims.includes(e));
  const main = [];
  if (e.doc) main.push(sheet("In words", el("div", { class: "prose" }, prose(e.doc))));
  main.push(sheet(isProved ? "Statement and proof" : "Statement, with no proof yet", codeBlock(withoutDoc(e.code), { caption: `${e.file}:${e.line}`, href: fileUrl(e) })));
  if (derived.length) main.push(sheet(`What follows from it (${derived.length})`, el("ul", { class: "plain" }, derived.map((d) => el("li", {}, nm(edgeText(d)))))));
  const side = [
    sheet("Details", el("dl", { class: "facts" },
      el("dt", {}, "Status"), el("dd", {}, status(e.status)),
      el("dt", {}, "Lean name"), el("dd", {}, el("code", {}, e.decl)),
      el("dt", {}, "Source file"), el("dd", {}, el("a", { href: fileUrl(e), rel: "noopener" }, `${e.file}:${e.line}`)),
      el("dt", {}, "Axioms"), el("dd", {}, e.axioms.length ? e.axioms.map((a, i) => [i ? ", " : null, el("code", {}, a)]) : "none"),
      e.source ? [el("dt", {}, "Stated by"), el("dd", {}, e.source)] : null,
      el("dt", {}, "About"), el("dd", {}, ends.map((n, i) => [i ? ", " : null, nodeLink(n)])))),
  ];
  return {
    title: `${edgeText(e)} · Googology`, nav: "theorems",
    nodes: [
      pageHead([el("a", { href: "#/theorems" }, "Theorems"), short(e.decl)], nm(edgeText(e)), null, [status(e.status)]),
      isProved
        ? el("div", { class: "banner" }, el("strong", {}, "Checked by Lean. "), "The proof below compiles from the definitions with no ", el("code", {}, "sorry"), " and only the standard axioms.")
        : el("div", { class: "banner claimed" }, el("strong", {}, "Not proved here. "), "This is a statement from the literature, kept with its source. ", task ? el("a", { href: task.href }, "Prove it →") : null),
      el("div", { class: "detail" }, el("div", { class: "col" }, main), el("div", { class: "col side" }, side))],
  };
}

function contributePage() {
  const c = (x) => el("code", {}, x);
  return {
    title: "Contribute · Googology", nav: "contribute",
    nodes: [
      pageHead(null, "Contribute", "Everything on this site comes from one Lean library. You change the site by changing the library: prove something, define something, or record what a source says. Each contribution is one pull request."),
      el("div", { class: "cols" },
        el("section", { class: "sheet open" }, tag("With an agent"),
          el("h3", {}, "One line to start."),
          el("p", {}, "Paste this into Claude Code, Codex, Cursor or any agent that can run a shell. It reads the instructions, picks an open comparison, proves it and prepares the pull request."),
          cmdLine(`Read ${JOIN} and follow it.`)),
        el("section", { class: "sheet" }, tag("By hand"),
          el("h3", {}, "Clone, prove, check, send."),
          codeBlock(`git clone ${REPO}\ncd googology\nlake exe cache get      # the Mathlib build cache\n./scripts/check.sh      # must end with "OK: ..."`, { lang: "shell" }),
          el("p", { class: "fine" }, "You need git and ", el("a", { href: "https://github.com/leanprover/elan", rel: "noopener" }, "elan"), ", which installs Lean."))),

      sec("01", "What you can add"),
      el("div", { class: "cols two" },
        sheet("A proof", el("h3", {}, "Settle an open comparison."),
          el("p", {}, "Take one from ", el("a", { href: "#/open" }, "Open comparisons"), ". Write the theorem, tag it, and put it in a file under ", c("Googology/Catalog"), "."),
          codeBlock("@[googol_edge]\ntheorem googol_lt_googolplex : googol < googolplex :=\n  Nat.cast_lt.mpr (lt_ten_pow_self (10 ^ 100))")),
        sheet("A number", el("h3", {}, "Define it, and say where it comes from."),
          el("p", {}, "A node is a definition of type ", c("Num"), " (a number in ", c("ℕ∞"), ") or ", c("Fn"), " (a function ", c("ℕ → ℕ∞"), "). Its docstring becomes the text of its page, so say what it is, who defined it and where."),
          codeBlock("/-- `10 ^ 100`: a one followed by a hundred zeros. ... -/\n@[googol_node \"Googol\"]\nnoncomputable def googol : Num := ((10 ^ 100 : ℕ) : ℕ∞)")),
        sheet("A claim", el("h3", {}, "Record what a source says."),
          el("p", {}, "A comparison stated in a paper or a wiki, and not proved here, goes under ", c("Googology/Claims"), " with ", c("sorry"), " and its source. It is shown as a claim, never as proved, and it becomes a task for the next person."),
          codeBlock("@[googol_edge \"Wikipedia, “Steinhaus–Moser notation”\"]\ntheorem moser_lt_graham : moser < graham := sorry")),
        sheet("Better text", el("h3", {}, "Fix or extend a page."),
          el("p", {}, "The description of each number is the docstring of its definition. Correct a date, add the history, cite the original paper: edit the docstring and send it."))),

      sec("02", "What counts", "Lean decides whether a proof counts. A person looks only at what Lean cannot judge: whether a new definition says what its source says."),
      sheet(null, el("ul", { class: "plain" },
        el("li", {}, el("strong", {}, "The statement has a fixed shape. "), c("a ≤ b"), ", ", c("a < b"), " or ", c("a = b"), " between numbers; ", c("Fn.LeFrom N f g"), " or ", c("Fn.LeAffine N a b f g"), " between functions; ", c("Monotone f"), " or ", c("StrictMono f"), ". Anything else is rejected when it is registered, so the graph stays machine-readable."),
        el("li", {}, el("strong", {}, "The proof is complete. "), "No ", c("sorry"), ", and no axioms beyond ", c("propext"), ", ", c("Classical.choice"), " and ", c("Quot.sound"), ". That rules out ", c("native_decide"), "."),
        el("li", {}, el("strong", {}, "A claim names its source. "), "A statement without a proof and without a source is refused."),
        el("li", {}, el("strong", {}, "Nothing contradicts. "), "If the edges ever imply that a number is smaller than itself, the check fails."),
        el("li", {}, el("strong", {}, "One command checks all of it. "), c("./scripts/check.sh"), " builds the library and applies these rules. Run it before you send anything."))),

      sec("03", "Verify it yourself", "You do not have to trust this site. The definitions, the proofs and the checker are in the repository, and the pages are drawn from the file the checker writes."),
      codeBlock(`git clone ${REPO}\ncd googology\nlake exe cache get\n./scripts/check.sh        # rebuilds every proof and applies the rules\n./scripts/build-site.sh   # writes site/graph.json, the data behind these pages`, { lang: "shell" }),

      sec("04", "Credit", "A theorem stays under the name of whoever proved it: the author of the pull request is in the git history of the file, next to the proof.")],
  };
}

function notFound(message) {
  return { title: "Not found · Googology", nodes: [pageHead(null, "Not here", message), el("a", { class: "btn", href: "#/" }, "Back to the start")] };
}

// ---------- search ----------

function setupSearch() {
  const dlg = document.getElementById("search"), input = dlg.querySelector("input"), ul = dlg.querySelector("ul");
  const fold = (s) => String(s).toLowerCase().replace(/↑/g, "^");
  const items = [];
  for (const h of M.g.heads) items.push({ type: h.kind === "fn" ? "Function" : "Number", title: h.title, sub: short(h.decl), href: headHref(h.decl), hay: fold(`${h.title} ${h.decl} ${plain(h.doc)}`) });
  for (const t of M.tasks) { const title = `${M.name(t.A)} ${t.kind === "claimed" ? "<" : "?"} ${M.name(t.B)}`; items.push({ type: "Open", title, sub: t.kind === "claimed" ? "claimed" : "not compared", href: t.href, hay: fold(title + " open vs") }); }
  for (const e of M.g.edges) items.push({ type: e.status === "proved" ? "Theorem" : "Claim", title: edgeText(e), sub: short(e.decl), href: theoremHref(e.decl), hay: fold(`${edgeText(e)} ${e.decl} ${plain(e.doc)}`) });
  let shown = [], at = 0;
  const draw = () => {
    const terms = fold(input.value).split(/\s+/).filter(Boolean);
    shown = items.filter((x) => terms.every((t) => x.hay.includes(t))).slice(0, 12);
    at = 0;
    ul.replaceChildren(...(shown.length
      ? shown.map((x, i) => el("li", { role: "option", "aria-selected": i === 0 ? "true" : "false" }, el("a", { href: x.href }, tag(x.type), el("span", { class: "t" }, nm(x.title)), el("code", {}, x.sub))))
      : [el("li", {}, el("p", { class: "none muted" }, "Nothing by that name. If it is a number that belongs here, you can add it."))]));
  };
  const move = (d) => {
    if (!shown.length) return;
    at = (at + d + shown.length) % shown.length;
    [...ul.children].forEach((li, i) => li.setAttribute("aria-selected", i === at ? "true" : "false"));
    ul.children[at].scrollIntoView({ block: "nearest" });
  };
  const open = () => { if (dlg.open) return; input.value = ""; draw(); dlg.showModal(); input.focus(); };
  input.addEventListener("input", draw);
  input.addEventListener("keydown", (ev) => {
    if (ev.key === "ArrowDown") { ev.preventDefault(); move(1); }
    else if (ev.key === "ArrowUp") { ev.preventDefault(); move(-1); }
    else if (ev.key === "Enter" && shown[at]) { ev.preventDefault(); location.hash = shown[at].href; dlg.close(); }
  });
  ul.addEventListener("click", (ev) => { if (ev.target.closest("a")) dlg.close(); });
  dlg.addEventListener("click", (ev) => { if (ev.target === dlg) dlg.close(); });
  document.getElementById("search-open").addEventListener("click", open);
  document.addEventListener("keydown", (ev) => {
    const typing = /^(INPUT|TEXTAREA|SELECT)$/.test((ev.target && ev.target.tagName) || "");
    if ((ev.key === "/" && !typing && !ev.metaKey && !ev.ctrlKey) || ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === "k")) { ev.preventDefault(); open(); }
  });
}

function setupTheme() {
  const root = document.documentElement;
  document.getElementById("theme").addEventListener("click", () => {
    const now = root.dataset.theme || (matchMedia("(prefers-color-scheme: dark)").matches ? "dark" : "light");
    const next = now === "dark" ? "light" : "dark";
    root.dataset.theme = next;
    try { localStorage.setItem("theme", next); } catch {}
  });
}

// ---------- routing ----------

let firstPaint = true;
function route() {
  const [page, a, b] = location.hash.replace(/^#\/?/, "").split("/").map((x) => { try { return decodeURIComponent(x); } catch { return x; } });
  let view;
  if (!page) view = homePage();
  else if (page === "numbers") view = numbersPage();
  else if (page === "n" && a) view = numberPage(a);
  else if (page === "map") view = mapPage();
  else if ((page === "pair" || page === "open") && a && b) view = pairPage(a, b);
  else if (page === "open") view = openPage();
  else if (page === "theorems") view = theoremsPage();
  else if (page === "t" && a) view = theoremPage(a);
  else if (page === "contribute") view = contributePage();
  else view = notFound("That page does not exist.");
  const apply = () => {
    document.title = view.title;
    for (const link of document.querySelectorAll("[data-nav]")) {
      if (link.dataset.nav === view.nav) link.setAttribute("aria-current", "page");
      else link.removeAttribute("aria-current");
    }
    document.getElementById("app").replaceChildren(...view.nodes.flat(Infinity).filter(Boolean));
    window.scrollTo(0, 0);
  };
  const calm = matchMedia("(prefers-reduced-motion: reduce)").matches;
  if (!firstPaint && !calm && document.startViewTransition) document.startViewTransition(apply);
  else apply();
  firstPaint = false;
}

setupTheme();
fetch("graph.json")
  .then((r) => { if (!r.ok) throw new Error(`graph.json could not be read (${r.status})`); return r.json(); })
  .then((g) => { M = buildModel(g); setupSearch(); window.addEventListener("hashchange", route); route(); })
  .catch((err) => {
    document.getElementById("app").replaceChildren(
      el("div", { id: "error" }, "The graph could not be shown.", el("br"), String(err.message || err), el("br"),
        "Run scripts/build-site.sh to create graph.json, then reload."));
  });
