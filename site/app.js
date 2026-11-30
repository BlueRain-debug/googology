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

// The docstrings use backticks and *asterisks*; nothing else is interpreted.
function prose(text) {
  const frag = document.createDocumentFragment();
  for (const para of String(text || "").trim().split(/\n\s*\n/)) {
    const p = el("p");
    for (const part of para.replace(/\s*\n\s*/g, " ").split(/(`[^`]+`|\*[^*]+\*)/)) {
      if (!part) continue;
      if (part[0] === "`") p.append(el("code", {}, part.slice(1, -1)));
      else if (part[0] === "*" && part.length > 2) p.append(el("em", {}, part.slice(1, -1)));
      else p.append(part);
    }
    frag.append(p);
  }
  return frag;
}
const plain = (text) => String(text || "").replace(/[`*]/g, "").replace(/\s+/g, " ").trim();
const firstSentence = (text) => {
  const t = plain(text);
  const m = t.match(/^.*?[.!?](?=\s|$)/);
  return m ? m[0] : t;
};
// A name set in the display face: runs of arrows are wrapped so that CSS can tighten them.
const nm = (text) => String(text).split(/([\u2190-\u21ff]+)/).map((part, i) => (i % 2 ? el("span", { class: "arr" }, part) : part));
const withoutDoc = (code) => String(code || "").replace(/^\s*\/--[\s\S]*?-\/\s*\n/, "");

const STATUS = { proved: "Proved", claimed: "Claimed, not proved", open: "Open", nonstandard: "Non-standard axiom" };
const status = (s, text) => el("span", { class: "status " + s }, text || STATUS[s] || s);
const chip = (text, strong) => el("span", { class: "chip" + (strong ? " strong" : "") }, text);
const card = (label, ...children) => el("section", { class: "card" }, label ? el("div", { class: "label" }, label) : null, children);
const lean = (code) => el("pre", { class: "lean" }, el("code", {}, code));

function copyLine(text, label = "Copy") {
  const btn = el("button", { class: "button", type: "button" }, label);
  btn.addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText(text);
      btn.textContent = "Copied";
    } catch {
      btn.textContent = "Select and copy";
    }
    setTimeout(() => (btn.textContent = label), 1600);
  });
  return el("div", { class: "copy-line" }, el("code", {}, text), btn);
}

// ---------- the model: everything the pages need, computed once from graph.json ----------

function buildModel(g) {
  const byId = new Map(g.nodes.map((n) => [n.id, n]));
  const heads = new Map(g.heads.map((h) => [h.decl, h]));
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

  // The longest proved chain is the spine of the ladder.
  const sorted = classes
    .map((C) => ({ C, n: classes.filter((D) => below(D, C, false)).length }))
    .sort((x, y) => x.n - y.n)
    .map((x) => x.C);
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
    tasks.push({ A, B, kind: ab || ba ? "claimed" : "open", rel: ab || ba || null, claims, href: `#/open/${enc(A[0].id)}/${enc(B[0].id)}` });
  }
  tasks.sort((x, y) => (x.kind === "claimed" ? 0 : 1) - (y.kind === "claimed" ? 0 : 1));
  const tasksOfHead = (decl) => tasks.filter((t) => [...t.A, ...t.B].some((n) => n.head === decl));
  const edgesOfHead = (decl) => g.edges.filter((e) => byId.get(e.lhs)?.head === decl || byId.get(e.rhs)?.head === decl);

  return { g, byId, heads, nums, isLit, classes, classOf, cRel, below, name, chain, floating, span, nearestBelow, nearestAbove, tasks, pairCount, tasksOfHead, edgesOfHead };
}

// ---------- shared pieces ----------

let M;
const T = (id) => (M.byId.get(id) ? M.byId.get(id).title : id);
const headHref = (decl) => `#/n/${enc(short(decl))}`;
const nodeLink = (n, text) => (n && n.head ? el("a", { href: headHref(n.head) }, nm(text || n.title)) : el("span", {}, nm(text || (n ? n.title : ""))));
const idLink = (id) => nodeLink(M.byId.get(id), T(id));
const theoremHref = (decl) => `#/t/${enc(short(decl))}`;
const leanExpr = (n) => (n.lit != null ? `(${n.title} : ℕ∞)` : n.natArg != null ? `${short(n.head)} ${n.natArg}` : short(n.head));
const leanName = (n) => (n.lit != null ? n.title : n.natArg != null ? `${short(n.head)}_${n.natArg}` : short(n.head));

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

const classNames = (C) => C.map((n, i) => [i ? el("span", { class: "eq" }, "=") : null, i ? el("span", { class: "alias" }, nodeLink(n)) : el("b", {}, nodeLink(n))]);
const classList = (Cs, none) => (Cs.length ? Cs.map((C, i) => [i ? ", " : null, nodeLink(C[0])]) : el("span", { class: "muted" }, none));

function taskItem(t) {
  return el("li", {}, el("a", { href: t.href },
    el("span", { class: "pair" }, M.name(t.A), el("span", { class: "vs" }, t.kind === "claimed" ? (t.rel === "lt" ? "<" : "≤") : "vs"), M.name(t.B)),
    status(t.kind === "claimed" ? "claimed" : "open", t.kind === "claimed" ? "Claimed" : "Not compared"),
    el("span", { class: "go" }, "Prove it →")));
}
const taskList = (ts) => el("ul", { class: "tasks" }, ts.map(taskItem));

function edgeTable(edges, withStatus) {
  return el("div", { class: "table-wrap" }, el("table", {},
    el("thead", {}, el("tr", {}, el("th", {}, "Statement"), withStatus ? el("th", {}, "Status") : null, el("th", {}, "Lean theorem"))),
    el("tbody", {}, edges.map((e) => el("tr", {},
      el("td", { class: "stmt" }, el("a", { href: theoremHref(e.decl) }, edgeText(e))),
      withStatus ? el("td", {}, status(e.status)) : null,
      el("td", {}, el("a", { href: theoremHref(e.decl) }, el("code", {}, short(e.decl)))))))));
}

function numberCard(h) {
  const proved = M.edgesOfHead(h.decl).filter((e) => e.status === "proved").length;
  const open = M.tasksOfHead(h.decl).length;
  return el("a", { class: "card number", href: headHref(h.decl) },
    el("div", { class: "kind" }, h.kind === "fn" ? "Function" : "Number"),
    el("div", { class: "name" }, nm(h.title)),
    el("p", { class: "blurb" }, firstSentence(h.doc) || "No description yet."),
    el("div", { class: "counts" }, proved ? status("proved", count(proved, "theorem")) : null, open ? status("open", `${open} open`) : null));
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

  const evidence = (C) => {
    const ids = new Set(C.map((n) => n.id));
    const items = [];
    for (const e of M.g.edges) if (ids.has(e.lhs) || ids.has(e.rhs)) items.push(el("li", {}, el("a", { href: theoremHref(e.decl) }, edgeText(e)), " ", status(e.status)));
    for (const e of M.g.derived) if (ids.has(e.lhs) || ids.has(e.rhs)) items.push(el("li", {}, edgeText(e), " ", status(e.status), " from ", el("a", { href: theoremHref(e.from) }, el("code", {}, short(e.from)))));
    return items;
  };

  const ladder = el("div", { class: "ladder", style: `grid-template-columns: minmax(300px, 1fr) repeat(${lanes.length}, minmax(170px, 200px));` });
  ladder.append(el("div", { class: "zone", style: "grid-column:1; grid-row:1" }));
  chain.forEach((C, c) => {
    const items = evidence(C);
    ladder.append(el("div", { style: `grid-column:1; grid-row:${rungRow(c)}; min-width:0` },
      el("div", { class: "rung" }, el("div", { class: "names" }, classNames(C)),
        items.length ? el("details", {}, el("summary", {}, count(items.length, "theorem") + " about it"), el("ul", {}, items)) : null)));
    if (c > 0) {
      const strict = M.cRel(chain[c - 1], C, false) === "lt";
      ladder.append(el("div", { class: "gap", style: `grid-column:1; grid-row:${rungRow(c) + 1}`, title: `${M.name(chain[c - 1])} ${strict ? "<" : "≤"} ${M.name(C)}` },
        el("span", { "aria-label": strict ? "is smaller than the one above" : "is at most the one above" }, strict ? "<" : "≤")));
    }
  });
  ladder.append(el("div", { class: "zone", style: `grid-column:1; grid-row:${lastRow}` }));

  for (const { F, p, q, sp, sq, lane } of floats) {
    const known = [];
    known.push(p.lo != null ? `above ${M.name(chain[p.lo])}` : "no lower bound yet");
    known.push(p.hi != null ? `below ${M.name(chain[p.hi])}` : "no upper bound yet");
    const placed = p.lo != null || p.hi != null;
    const claimed = [];
    if (q.lo !== p.lo && q.lo != null) claimed.push(`above ${M.name(chain[q.lo])}`);
    if (q.hi !== p.hi && q.hi != null) claimed.push(`below ${M.name(chain[q.hi])}`);
    const href = F[0].head ? headHref(F[0].head) : null;
    ladder.append(el(href ? "a" : "div", { class: "float", href, style: `grid-column:${lane + 2}; grid-row:${sp.start} / ${sp.end}`, title: `${M.name(F)}: ${known.join(", ")}` },
      el("div", { class: "bar" }),
      el("div", { class: "text" }, el("b", {}, nm(F.map((n) => n.title).join(" = "))),
        placed ? el("span", { class: "line" }, status("proved"), " " + known.join(", ")) : el("span", { class: "line" }, status("open", "No bound proved yet")),
        claimed.length ? el("span", { class: "line" }, status("claimed", "Claimed"), " " + claimed.join(", ")) : null)));
    if (claimed.length) ladder.append(el("div", { class: "claim-range", style: `grid-column:${lane + 2}; grid-row:${sq.start} / ${sq.end}` }, el("i")));
  }

  return [
    el("div", { class: "ladder-wrap" }, ladder),
    floating.length ? el("div", { class: "legend" },
      el("span", {}, el("i", { class: "swatch" }), "Range that is proved"),
      el("span", {}, el("i", { class: "swatch c" }), "Range if the claims are true")) : null,
  ];
}

// ---------- pages ----------

function homePage() {
  const { g, tasks } = M;
  const proved = g.edges.filter((e) => e.status === "proved");
  const claimed = g.edges.filter((e) => e.status !== "proved");
  const claimedTasks = tasks.filter((t) => t.kind === "claimed");
  const openTasks = tasks.filter((t) => t.kind === "open");
  // Counted over classes of equal numbers, so that the figures agree with the list of open pairs.
  const pairs = M.pairCount;
  const settledProved = pairs - tasks.length;
  const settledWithClaims = pairs - openTasks.length;
  const pct = (x) => (pairs ? (100 * x) / pairs : 0);

  const hero = el("section", { class: "hero" },
    el("div", { class: "pill" }, `${count(proved.length, "theorem")} checked by Lean · ${count(tasks.length, "comparison")} still open`),
    el("h1", {}, "Large numbers, compared by proof. ", el("em", {}, tasks.length ? "Prove the next one." : "Add the next one.")),
    el("p", { class: "lede" }, "A catalogue of famous large numbers, each defined in Lean 4. Wherever it says one number is bigger than another, that is a theorem the Lean checker accepted. Where nobody has a proof yet, it says so, and the proof is yours to write."),
    copyLine(`Read ${JOIN} and follow it.`, "Copy for your agent"),
    el("p", { class: "fine" }, "Paste the line into Claude Code, Codex, Cursor or any agent that can run a shell. It explains how to pick a comparison, prove it and send a pull request. Working by hand? The same steps are on the ", el("a", { href: "#/contribute" }, "Contribute"), " page."),
    el("div", { class: "actions" }, el("a", { class: "button", href: "#/open" }, "See what is open"), el("a", { class: "button ghost", href: "#/numbers" }, "Browse the numbers")));

  const stat = (value, label) => el("div", {}, el("div", { class: "value" }, value), el("div", { class: "cap" }, label));
  const stats = el("div", { class: "stats" },
    stat(g.heads.length, "numbers and functions defined in Lean"),
    stat(proved.length, "comparisons proved, each one a theorem"),
    stat(claimed.length, claimed.length === 1 ? "claim from the literature waiting for a proof" : "claims from the literature waiting for a proof"),
    stat(openTasks.length, openTasks.length === 1 ? "pair nobody has compared yet" : "pairs nobody has compared yet"));
  const progress = el("div", { class: "progress" },
    el("div", {}, el("strong", {}, `${settledProved} of ${pairs}`), ` pairs of numbers settled in Lean (${pct(settledProved).toFixed(1)}%). Numbers proved equal count as one.`),
    el("div", { class: "meter", role: "img", "aria-label": `${settledProved} pairs proved, ${settledWithClaims - settledProved} only claimed, ${pairs - settledWithClaims} open, of ${pairs}` },
      el("i", { class: "p", style: `width:${pct(settledProved)}%` }),
      el("i", { class: "c", style: `width:${pct(settledWithClaims - settledProved)}%` })),
    el("div", { class: "key" },
      el("span", { class: "p" }, `${settledProved} proved`),
      el("span", { class: "c" }, `${settledWithClaims - settledProved} only claimed`),
      el("span", {}, `${pairs - settledWithClaims} open`)));

  const roles = el("div", { class: "two" },
    el("section", { class: "card" }, el("div", { class: "label" }, "A reference you can check"),
      el("h3", {}, "Every “bigger than” is a theorem."),
      el("p", {}, "Each number has a page with its definition, where it comes from and every comparison known about it. A statement marked proved was compiled by Lean from the definitions up, so it cannot rest on a misread formula or a wrong estimate. What is only stated in a paper or a wiki is kept apart and marked as a claim."),
      el("a", { href: "#/numbers" }, "Browse the numbers →")),
    el("section", { class: "card accent" }, el("div", { class: "label" }, "Open to everyone"),
      el("h3", {}, "A proof checker, not a person, decides."),
      el("p", {}, "Pick a comparison that is still open, prove it in Lean and send a pull request. If the proof compiles with no ", el("code", {}, "sorry"), " and only the standard axioms, it counts, and the page changes from open to proved. You can also add a number, or record a claim for someone else to prove."),
      el("a", { href: "#/contribute" }, "How to contribute →")));

  const start = el("div", { class: "two" },
    card("Claims waiting for a proof",
      claimedTasks.length ? taskList(claimedTasks.slice(0, 6)) : el("p", { class: "empty" }, "Every recorded claim has a proof."),
      el("p", { class: "fine" }, "Stated in the literature, with a source. The direction is known; the Lean proof is missing.")),
    card("Pairs nobody has compared",
      openTasks.length ? taskList(openTasks.slice(0, 6)) : el("p", { class: "empty" }, "Every pair is settled."),
      openTasks.length > 6 ? el("a", { class: "more", href: "#/open" }, `All ${openTasks.length} open pairs →`) : null));

  const how = el("div", { class: "two" },
    card("Three steps", el("ol", { class: "steps" },
      el("li", {}, el("strong", {}, "Pick."), " Open a comparison from the list. Its page shows the exact Lean statement to prove and what is already known about both numbers."),
      el("li", {}, el("strong", {}, "Prove."), " Write the theorem and tag it ", el("code", {}, "@[googol_edge]"), ". Run ", el("code", {}, "./scripts/check.sh"), " until it passes."),
      el("li", {}, el("strong", {}, "Send."), " Open a pull request with that one theorem. Once it is merged, the graph and every page update from it."))),
    card("What you can add",
      el("p", {}, el("strong", {}, "A proof"), " of an open comparison or of a recorded claim."),
      el("p", {}, el("strong", {}, "A number"), ": its definition in Lean, with a docstring saying what it is and where it was defined. The docstring is the text of its page."),
      el("p", {}, el("strong", {}, "A claim"), ": a comparison found in a paper or a wiki, entered with its source so that someone can prove it.")));

  return {
    title: "Googology: large numbers, compared by proof",
    nodes: [hero, stats, progress, roles,
      el("h2", {}, "The ladder"),
      el("p", { class: "section-note" }, "Bigger numbers are higher. The left column is the longest chain in which every step is proved. A number to its right is not yet pinned to one place: its line covers the part of the ladder where it can still be."),
      ladderView(),
      el("h2", {}, "Where to start"),
      el("p", { class: "section-note" }, "Each line is one theorem that nobody has proved here yet."),
      start,
      el("h2", {}, "The numbers"),
      el("p", { class: "section-note" }, "Each one is a definition in Lean with a page of its own."),
      el("div", { class: "grid" }, g.heads.map(numberCard)),
      el("h2", {}, "How to take part"),
      how],
  };
}

function numbersPage() {
  const hs = M.g.heads;
  return {
    title: "Numbers · Googology", nav: "numbers",
    nodes: [
      el("h1", {}, "Numbers"),
      el("p", { class: "section-note" }, `${count(hs.length, "definition")} in Lean so far: single numbers, and functions that give a number for each n. To add one, see `, el("a", { href: "#/contribute" }, "Contribute"), "."),
      el("div", { class: "grid" }, hs.map(numberCard))],
  };
}

function numberPage(key) {
  const h = M.g.heads.find((x) => short(x.decl) === key);
  if (!h) return notFound(`There is no number called “${key}” in the catalogue.`);
  const edges = M.edgesOfHead(h.decl);
  const proved = edges.filter((e) => e.status === "proved");
  const claimed = edges.filter((e) => e.status !== "proved");
  const tasks = M.tasksOfHead(h.decl);
  const isFn = h.kind === "fn";
  const C = M.classOf.get(h.decl);

  const main = [];
  main.push(card("About", el("div", { class: "prose" }, h.doc ? prose(h.doc) : el("p", { class: "muted" }, "Nobody has written a description yet. It goes in the docstring of the definition."))));
  main.push(card("Definition in Lean 4", lean(withoutDoc(h.code))));

  if (!isFn) {
    main.push(card("Where it sits", C ? el("ul", { class: "sits" },
      el("li", {}, el("span", { class: "k" }, "Proved smaller than"), el("span", {}, classList(M.nearestAbove(C), "nothing yet"))),
      el("li", {}, el("span", { class: "k" }, "This number"), el("span", {}, el("span", { class: "here" }, nm(h.title)), C.length > 1 ? [" = ", C.filter((n) => n.id !== h.decl).map((n, i) => [i ? " = " : null, nodeLink(n)])] : null)),
      el("li", {}, el("span", { class: "k" }, "Proved larger than"), el("span", {}, classList(M.nearestBelow(C), "nothing yet"))))
      : el("p", { class: "empty" }, "No comparison mentions this number yet."),
      el("p", { class: "fine" }, "Only the closest proved neighbours are listed. Everything beyond them follows by transitivity.")));
  } else {
    const values = M.g.nodes.filter((n) => n.head === h.decl && n.natArg != null).sort((x, y) => x.natArg - y.natArg);
    main.push(card("Values that appear in the graph", values.length ? el("div", { class: "table-wrap" }, el("table", {},
      el("thead", {}, el("tr", {}, el("th", {}, "Value"), el("th", {}, "Proved larger than"), el("th", {}, "Proved smaller than"))),
      el("tbody", {}, values.map((n) => {
        const D = M.classOf.get(n.id);
        const same = D.filter((x) => x.id !== n.id);
        return el("tr", {},
          el("td", { class: "stmt" }, n.title, same.length ? el("span", { class: "muted" }, " = ", same.map((x, i) => [i ? " = " : null, nodeLink(x)])) : null),
          el("td", {}, classList(M.nearestBelow(D), "nothing yet")),
          el("td", {}, classList(M.nearestAbove(D), "nothing yet")));
      })))) : el("p", { class: "empty" }, "No value of this function appears in a comparison yet.")));
  }

  main.push(card(`Proved (${proved.length})`, proved.length ? edgeTable(proved) : el("p", { class: "empty" }, "No theorem about it yet.")));
  if (claimed.length) main.push(card(`Claimed in the literature, not proved here (${claimed.length})`,
    el("div", { class: "table-wrap" }, el("table", {},
      el("thead", {}, el("tr", {}, el("th", {}, "Claim"), el("th", {}, "Source"), el("th", {}, "Lean statement"))),
      el("tbody", {}, claimed.map((e) => el("tr", {},
        el("td", { class: "stmt" }, el("a", { href: theoremHref(e.decl) }, edgeText(e))),
        el("td", {}, e.source || "no source given"),
        el("td", {}, el("a", { href: theoremHref(e.decl) }, el("code", {}, short(e.decl)))))))))));
  main.push(card(`Open comparisons (${tasks.length})`, tasks.length ? taskList(tasks) : el("p", { class: "empty" }, "Nothing open: every comparison with the other numbers in the graph is proved.")));

  const side = [];
  if (tasks.length) side.push(el("section", { class: "card accent" }, el("div", { class: "label" }, "Put your agent on this number"),
    el("p", {}, `${count(tasks.length, "comparison")} with it ${tasks.length === 1 ? "is" : "are"} still open. Copy this line into your agent:`),
    copyLine(`Read ${JOIN} and prove an open comparison about ${short(h.decl)}.`)));
  side.push(card("Details", el("dl", { class: "facts" },
    el("dt", {}, "Lean name"), el("dd", {}, el("code", {}, h.decl)),
    el("dt", {}, "Kind"), el("dd", {}, isFn ? "Function ℕ → ℕ∞" : "Number in ℕ∞"),
    el("dt", {}, "Defined in"), el("dd", {}, el("a", { href: fileUrl(h), rel: "noopener" }, `${h.file}:${h.line}`)))));
  side.push(card("Improve this page",
    el("p", {}, "The text under “About” is the docstring of the definition. To correct it, add history or cite a source, edit the docstring and send a pull request."),
    el("p", {}, "Know a comparison that is missing? Add it as a theorem, or as a claim with its source."),
    el("a", { href: "#/contribute" }, "How to contribute →")));

  return {
    title: `${h.title} · Googology`, nav: "numbers",
    nodes: [
      el("div", { class: "crumbs" }, el("a", { href: "#/numbers" }, "Numbers"), " / ", h.title),
      el("h1", {}, nm(h.title)),
      el("p", { class: "subtitle" }, firstSentence(h.doc)),
      el("div", { class: "chips" }, chip(isFn ? "Function" : "Number", true), chip(proved.length ? count(proved.length, "theorem") : "No theorem yet"), claimed.length ? chip(count(claimed.length, "claim")) : null, chip(tasks.length ? `${tasks.length} open` : "Nothing open")),
      el("div", { class: "detail" }, el("div", { class: "col" }, main), el("div", { class: "col side" }, side))],
  };
}

function openPage() {
  const claimed = M.tasks.filter((t) => t.kind === "claimed");
  const open = M.tasks.filter((t) => t.kind === "open");
  return {
    title: "Open comparisons · Googology", nav: "open",
    nodes: [
      el("h1", {}, "Open comparisons"),
      el("p", { class: "section-note" }, `${count(M.tasks.length, "pair")} of numbers that no proof settles yet. Each one is a theorem waiting for its first proof. Numbers proved equal count as one.`),
      el("h2", {}, `Claims waiting for a proof (${claimed.length})`),
      el("p", { class: "section-note" }, "The literature says which one is bigger. The Lean proof is missing."),
      claimed.length ? card(null, taskList(claimed)) : el("p", { class: "empty" }, "Every recorded claim has a proof."),
      el("h2", {}, `Not compared yet (${open.length})`),
      el("p", { class: "section-note" }, "No proof and no recorded claim. Finding out which one is bigger is part of the task."),
      open.length ? card(null, taskList(open)) : el("p", { class: "empty" }, "Every pair is settled.")],
  };
}

function taskPage(aId, bId) {
  const t = M.tasks.find((x) => (x.A[0].id === aId && x.B[0].id === bId) || (x.A[0].id === bId && x.B[0].id === aId));
  if (!t) return notFound("This comparison is not open. It may have been proved since the link was made.");
  const a = t.A[0], b = t.B[0];
  const claim = t.claims[0];
  const stmt = `${leanExpr(a)} < ${leanExpr(b)}`;
  const skeleton = `@[googol_edge]\ntheorem ${leanName(a)}_lt_${leanName(b)} : ${stmt} := by\n  sorry`;

  const known = (C) => el("ul", { class: "sits" },
    el("li", {}, el("span", { class: "k" }, "Proved smaller than"), el("span", {}, classList(M.nearestAbove(C), "nothing yet"))),
    el("li", {}, el("span", { class: "k" }, "The number"), el("span", { class: "here" }, classNames(C).map((x) => x))),
    el("li", {}, el("span", { class: "k" }, "Proved larger than"), el("span", {}, classList(M.nearestBelow(C), "nothing yet"))));

  const main = [];
  main.push(t.kind === "claimed"
    ? card("Exact statement in Lean 4 (this is what must be proved)", lean(claim ? withoutDoc(claim.code) : skeleton),
        claim ? el("p", { class: "fine" }, "The statement is already in the library, with ", el("code", {}, "sorry"), " where the proof goes: ", el("a", { href: fileUrl(claim), rel: "noopener" }, `${claim.file}:${claim.line}`), ". Replace the ", el("code", {}, "sorry"), " with a proof and move the theorem to ", el("code", {}, "Googology/Catalog"), ".")
          : el("p", { class: "fine" }, "This follows from recorded claims, so no statement exists yet. Add the theorem above."))
    : card("Statement in Lean 4 (prove this, or the other direction)", lean(skeleton),
        el("p", { class: "fine" }, "Nobody has recorded which one is bigger. If it turns out the other way round, prove ", el("code", {}, `${leanExpr(b)} < ${leanExpr(a)}`), " instead. A theorem with ", el("code", {}, "≤"), " or ", el("code", {}, "="), " settles the pair as well.")));
  main.push(card(`What is known about ${M.name(t.A)}`, known(t.A)));
  main.push(card(`What is known about ${M.name(t.B)}`, known(t.B)));
  main.push(card("How to send it", el("ol", { class: "steps" },
    el("li", {}, "Clone the repository and run ", el("code", {}, "./scripts/check.sh"), " once to see it pass."),
    el("li", {}, "Add the theorem to a file under ", el("code", {}, "Googology/Catalog"), ". You may add lemmas next to it or under ", el("code", {}, "Googology/Notation"), "."),
    el("li", {}, "Run ", el("code", {}, "./scripts/check.sh"), " again. It must accept the proof: no ", el("code", {}, "sorry"), ", standard axioms only."),
    el("li", {}, "Open a pull request with this one comparison."))));

  const side = [
    el("section", { class: "card accent" }, el("div", { class: "label" }, "Put your agent on this comparison"),
      el("p", {}, "Copy this line into your agent. The file it points to explains the setup, the rules and how to send the proof."),
      copyLine(`Read ${JOIN} and prove: ${t.kind === "claimed" && claim ? short(claim.decl) : stmt}`)),
    card("Details", el("dl", { class: "facts" },
      el("dt", {}, "Status"), el("dd", {}, t.kind === "claimed" ? status("claimed") : status("open", "Open, not compared")),
      t.kind === "claimed" ? [el("dt", {}, "Source"), el("dd", {}, claim && claim.source ? claim.source : "follows from other claims")] : null,
      claim ? [el("dt", {}, "Lean name"), el("dd", {}, el("a", { href: theoremHref(claim.decl) }, el("code", {}, claim.decl)))] : null,
      el("dt", {}, "Numbers"), el("dd", {}, nodeLink(a), ", ", nodeLink(b)))),
  ];

  return {
    title: `${M.name(t.A)} vs ${M.name(t.B)} · Googology`, nav: "open",
    nodes: [
      el("div", { class: "crumbs" }, el("a", { href: "#/open" }, "Open comparisons"), " / ", t.kind === "claimed" ? "Claim" : "Not compared"),
      el("h1", {}, nm(M.name(t.A)), t.kind === "claimed" ? (t.rel === "lt" ? " < " : " ≤ ") : el("span", { class: "vs" }, " vs "), nm(M.name(t.B))),
      el("div", { class: "chips" }, chip("Open: no proof yet", true), chip(t.kind === "claimed" ? "Claimed in the literature" : "No claim either way")),
      el("div", { class: "banner" }, el("strong", {}, t.kind === "claimed" ? "Your task: prove it in Lean. " : "Your task: find out which is bigger, and prove it in Lean. "),
        t.kind === "claimed"
          ? "The literature states this comparison, and nobody has proved it here. A proof that Lean accepts turns the claim into a theorem."
          : "No proof and no recorded claim connects these two numbers. The first proof that Lean accepts settles the pair."),
      el("div", { class: "detail" }, el("div", { class: "col" }, main), el("div", { class: "col side" }, side))],
  };
}

function theoremsPage() {
  const proved = M.g.edges.filter((e) => e.status === "proved");
  return {
    title: "Theorems · Googology", nav: "theorems",
    nodes: [
      el("h1", {}, "Theorems"),
      el("p", { class: "section-note" }, `${count(proved.length, "comparison")} proved in Lean. Each row is one theorem; its page shows the full proof. Comparisons between single values that follow from a theorem about a function are derived automatically.`),
      card(null, edgeTable(proved)),
      M.g.derived.length ? [
        el("h2", {}, `Derived from them (${M.g.derived.length})`),
        el("p", { class: "section-note" }, "A theorem about a function, or its monotonicity, gives one comparison for each value that appears in the graph."),
        card(null, el("div", { class: "table-wrap" }, el("table", {},
          el("thead", {}, el("tr", {}, el("th", {}, "Comparison"), el("th", {}, "Status"), el("th", {}, "From"))),
          el("tbody", {}, M.g.derived.map((e) => el("tr", {},
            el("td", { class: "stmt" }, edgeText(e)), el("td", {}, status(e.status)),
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
  if (e.doc) main.push(card("In words", el("div", { class: "prose" }, prose(e.doc))));
  main.push(card(isProved ? "Statement and proof in Lean 4" : "Statement in Lean 4 (no proof yet)", lean(withoutDoc(e.code))));
  if (derived.length) main.push(card(`What follows from it (${derived.length})`, el("ul", {}, derived.map((d) => el("li", {}, edgeText(d))))));
  const side = [
    card("Details", el("dl", { class: "facts" },
      el("dt", {}, "Status"), el("dd", {}, status(e.status)),
      el("dt", {}, "Lean name"), el("dd", {}, el("code", {}, e.decl)),
      el("dt", {}, "Written in"), el("dd", {}, el("a", { href: fileUrl(e), rel: "noopener" }, `${e.file}:${e.line}`)),
      el("dt", {}, "Axioms"), el("dd", {}, e.axioms.length ? e.axioms.map((a, i) => [i ? ", " : null, el("code", {}, a)]) : "none"),
      e.source ? [el("dt", {}, "Source"), el("dd", {}, e.source)] : null,
      el("dt", {}, "About"), el("dd", {}, ends.map((n, i) => [i ? ", " : null, nodeLink(n)])))),
  ];
  return {
    title: `${edgeText(e)} · Googology`, nav: "theorems",
    nodes: [
      el("div", { class: "crumbs" }, el("a", { href: "#/theorems" }, "Theorems"), " / ", short(e.decl)),
      el("h1", {}, nm(edgeText(e))),
      el("div", { class: "chips" }, chip(isProved ? "Proved in Lean" : "Claim, not proved", true)),
      isProved
        ? el("div", { class: "banner good" }, el("strong", {}, "Checked by Lean. "), "The proof below compiles from the definitions with no ", el("code", {}, "sorry"), " and only the standard axioms.")
        : el("div", { class: "banner warn" }, el("strong", {}, "Not proved here. "), "This is a statement from the literature, kept with its source. ", task ? el("a", { href: task.href }, "Prove it →") : null),
      el("div", { class: "detail" }, el("div", { class: "col" }, main), el("div", { class: "col side" }, side))],
  };
}

function contributePage() {
  const c = (x) => el("code", {}, x);
  return {
    title: "Contribute · Googology", nav: "contribute",
    nodes: [
      el("h1", {}, "Contribute"),
      el("p", { class: "section-note" }, "Everything on this site comes from one Lean library. You change the site by changing the library: prove something, define something, or record what a source says. Each contribution is one pull request."),
      el("div", { class: "two" },
        el("section", { class: "card accent" }, el("div", { class: "label" }, "With an agent"),
          el("h3", {}, "One line to start."),
          el("p", {}, "Paste this into Claude Code, Codex, Cursor or any agent that can run a shell. It reads the instructions, picks an open comparison, proves it and prepares the pull request."),
          copyLine(`Read ${JOIN} and follow it.`, "Copy")),
        el("section", { class: "card" }, el("div", { class: "label" }, "By hand"),
          el("h3", {}, "Clone, prove, check, send."),
          lean(`git clone ${REPO}\ncd googology\nlake exe cache get      # the Mathlib build cache\n./scripts/check.sh      # must end with "OK: ..."`),
          el("p", { class: "fine" }, "You need git and ", el("a", { href: "https://github.com/leanprover/elan", rel: "noopener" }, "elan"), ", which installs Lean."))),

      el("h2", {}, "What you can add"),
      el("div", { class: "two" },
        card("A proof", el("h3", {}, "Settle an open comparison."),
          el("p", {}, "Take one from ", el("a", { href: "#/open" }, "Open comparisons"), ". Write the theorem, tag it, and put it in a file under ", c("Googology/Catalog"), "."),
          lean("@[googol_edge]\ntheorem googol_lt_googolplex : googol < googolplex :=\n  Nat.cast_lt.mpr (lt_ten_pow_self (10 ^ 100))")),
        card("A number", el("h3", {}, "Define it, and say where it comes from."),
          el("p", {}, "A node is a definition of type ", c("Num"), " (a number in ", c("ℕ∞"), ") or ", c("Fn"), " (a function ", c("ℕ → ℕ∞"), "). Its docstring becomes the text of its page, so say what it is, who defined it and where."),
          lean("/-- `10 ^ 100`: a one followed by a hundred zeros. ... -/\n@[googol_node \"Googol\"]\nnoncomputable def googol : Num := ((10 ^ 100 : ℕ) : ℕ∞)")),
        card("A claim", el("h3", {}, "Record what a source says."),
          el("p", {}, "A comparison stated in a paper or a wiki, and not proved here, goes under ", c("Googology/Claims"), " with ", c("sorry"), " and its source. It is shown as a claim, never as proved, and it becomes a task for the next person."),
          lean("@[googol_edge \"Wikipedia, “Steinhaus–Moser notation”\"]\ntheorem moser_lt_graham : moser < graham := sorry")),
        card("Better text", el("h3", {}, "Fix or extend a page."),
          el("p", {}, "The description of each number is the docstring of its definition. Correct a date, add the history, cite the original paper: edit the docstring and send it."))),

      el("h2", {}, "What counts"),
      el("p", { class: "section-note" }, "Lean decides whether a proof counts. A person looks only at what Lean cannot judge: whether a new definition says what its source says."),
      card(null, el("ul", {},
        el("li", {}, el("strong", {}, "The statement has a fixed shape. "), c("a ≤ b"), ", ", c("a < b"), " or ", c("a = b"), " between numbers; ", c("Fn.LeFrom N f g"), " or ", c("Fn.LeAffine N a b f g"), " between functions; ", c("Monotone f"), " or ", c("StrictMono f"), ". Anything else is rejected when it is registered, so the graph stays machine-readable."),
        el("li", {}, el("strong", {}, "The proof is complete. "), "No ", c("sorry"), ", and no axioms beyond ", c("propext"), ", ", c("Classical.choice"), " and ", c("Quot.sound"), ". That rules out ", c("native_decide"), "."),
        el("li", {}, el("strong", {}, "A claim names its source. "), "A statement without a proof and without a source is refused."),
        el("li", {}, el("strong", {}, "Nothing contradicts. "), "If the edges ever imply that a number is smaller than itself, the check fails."),
        el("li", {}, el("strong", {}, "One command checks all of it. "), c("./scripts/check.sh"), " builds the library and applies these rules. Run it before you send anything."))),

      el("h2", {}, "Verify it yourself"),
      el("p", { class: "section-note" }, "You do not have to trust this site. The definitions, the proofs and the checker are in the repository, and the pages are drawn from the file the checker writes."),
      card(null, lean(`git clone ${REPO}\ncd googology\nlake exe cache get\n./scripts/check.sh        # rebuilds every proof and applies the rules\n./scripts/build-site.sh   # writes site/graph.json, the data behind these pages`)),

      el("h2", {}, "Credit"),
      el("p", { class: "section-note" }, "A theorem stays under the name of whoever proved it: the author of the pull request is in the git history of the file, next to the proof.")],
  };
}

function notFound(message) {
  return { title: "Not found · Googology", nodes: [el("h1", {}, "Not here"), el("p", { class: "section-note" }, message), el("a", { class: "button", href: "#/" }, "Back to the start")] };
}

// ---------- routing ----------

function route() {
  const [page, a, b] = location.hash.replace(/^#\/?/, "").split("/").map((x) => { try { return decodeURIComponent(x); } catch { return x; } });
  let view;
  if (!page) view = homePage();
  else if (page === "numbers") view = numbersPage();
  else if (page === "n" && a) view = numberPage(a);
  else if (page === "open" && a && b) view = taskPage(a, b);
  else if (page === "open") view = openPage();
  else if (page === "theorems") view = theoremsPage();
  else if (page === "t" && a) view = theoremPage(a);
  else if (page === "contribute") view = contributePage();
  else view = notFound("That page does not exist.");
  document.title = view.title;
  for (const link of document.querySelectorAll("[data-nav]")) {
    if (link.dataset.nav === view.nav) link.setAttribute("aria-current", "page");
    else link.removeAttribute("aria-current");
  }
  document.getElementById("app").replaceChildren(...view.nodes.flat(Infinity).filter(Boolean));
  window.scrollTo(0, 0);
}

fetch("graph.json")
  .then((r) => { if (!r.ok) throw new Error(`graph.json could not be read (${r.status})`); return r.json(); })
  .then((g) => { M = buildModel(g); window.addEventListener("hashchange", route); route(); })
  .catch((err) => {
    document.getElementById("app").replaceChildren(
      el("div", { id: "error" }, "The graph could not be shown.", el("br"), String(err.message || err), el("br"),
        "Run scripts/build-site.sh to create graph.json, then reload."));
  });
