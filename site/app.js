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
const fmt = (n) => Number(n).toLocaleString("en-US");
const count = (n, one, many) => `${fmt(n)} ${n === 1 ? one : many || one + "s"}`;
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

// ---------- shared pieces ----------

// The model is built by model.js. Above this many classes of numbers, a page shows a part of a
// list and a way to the rest, never the whole of it.
let M;
const SMALL = 24;
const isBig = () => M.classes.length > SMALL;
const T = (id) => (M.byId.get(id) ? M.byId.get(id).title : id);
const headHref = (decl) => `#/n/${enc(short(decl))}`;
const theoremHref = (decl) => `#/t/${enc(short(decl))}`;
const nodeLink = (n, text) => (n && n.head ? el("a", { href: headHref(n.head) }, nm(text || n.title)) : el("span", {}, nm(text || (n ? n.title : ""))));
const leanExpr = (n) => (n.lit != null ? `(${n.title} : ℕ∞)` : n.natArg != null ? `${short(n.head)} ${n.natArg}` : short(n.head));
const leanName = (n) => (n.lit != null ? n.title : n.natArg != null ? `${short(n.head)}_${n.natArg}` : short(n.head));
const theoremsIn = (steps) => [...new Set(steps.filter((s) => s.decl).map((s) => s.decl))];
const terms = (text) => M.fold(text).split(/\s+/).filter(Boolean);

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
const classList = (Cs, none, most = 8) => (Cs.length
  ? [Cs.slice(0, most).map((C, i) => [i ? ", " : null, nodeLink(C[0])]), Cs.length > most ? el("span", { class: "muted" }, ` and ${fmt(Cs.length - most)} more`) : null]
  : el("span", { class: "muted" }, none));

// A long list is drawn a part at a time, so a page stays light however long the list grows.
function paged(items, draw, { step = 40, into } = {}) {
  const box = into || el("div");
  const more = el("button", { type: "button", class: "btn ghost small" });
  const foot = el("div", { class: "pager" });
  let shown = 0;
  const add = () => {
    const part = items.slice(shown, shown + step);
    box.append(...part.map(draw));
    shown += part.length;
    const left = items.length - shown;
    more.textContent = `Show ${fmt(Math.min(step, left))} more`;
    foot.replaceChildren(...(left > 0 ? [more, el("span", { class: "fine" }, `${fmt(shown)} of ${fmt(items.length)}`)] : []));
    foot.hidden = left <= 0;
  };
  more.addEventListener("click", add);
  add();
  return { box, foot };
}

// A row of choices, one of which is on.
function choice(label, options, onPick) {
  const box = el("div", { class: "seg", role: "group", "aria-label": label });
  options.forEach((o, i) => {
    const b = el("button", { type: "button", "aria-pressed": i === 0 ? "true" : "false" }, o.label);
    b.addEventListener("click", () => {
      for (const x of box.children) x.setAttribute("aria-pressed", x === b ? "true" : "false");
      onPick(o);
    });
    box.append(b);
  });
  return box;
}

function filterField(placeholder, onType) {
  const input = el("input", { type: "search", class: "filter", placeholder, "aria-label": placeholder, autocomplete: "off", spellcheck: "false" });
  let timer;
  input.addEventListener("input", () => { clearTimeout(timer); timer = setTimeout(() => onType(input.value), 90); });
  return input;
}

// A field for choosing a number by typing part of its name. It never lists more than thirty.
function picker(label, onPick, placeholder = "Type a name…") {
  const input = el("input", { type: "text", role: "combobox", "aria-label": label, "aria-expanded": "false", "aria-autocomplete": "list", autocomplete: "off", spellcheck: "false", placeholder });
  const menu = el("ul", { class: "menu", role: "listbox" });
  menu.hidden = true;
  let value = null, found = [], at = 0;
  const draw = (query) => {
    found = M.findClasses(query, 30);
    at = 0;
    menu.replaceChildren(...(found.length
      ? found.map((C, i) => el("li", { role: "option", "aria-selected": i === 0 ? "true" : "false", "data-i": i },
          el("span", { class: "t" }, nm(M.name(C))), C.length > 1 ? el("span", { class: "eq" }, "= ", nm(C[1].title)) : null))
      : [el("li", { class: "none" }, "No number by that name.")]));
    menu.hidden = false;
    input.setAttribute("aria-expanded", "true");
  };
  const close = () => { menu.hidden = true; input.setAttribute("aria-expanded", "false"); input.value = value ? M.name(value) : ""; };
  const pick = (C) => { value = C; close(); onPick(C); };
  const move = (d) => {
    if (!found.length) return;
    at = (at + d + found.length) % found.length;
    [...menu.children].forEach((li, i) => li.setAttribute("aria-selected", i === at ? "true" : "false"));
    menu.children[at].scrollIntoView({ block: "nearest" });
  };
  input.addEventListener("focus", () => { input.select(); draw(""); });
  input.addEventListener("input", () => draw(input.value));
  input.addEventListener("blur", close);
  input.addEventListener("keydown", (ev) => {
    if (ev.key === "ArrowDown" || ev.key === "ArrowUp") { ev.preventDefault(); if (menu.hidden) draw(""); else move(ev.key === "ArrowDown" ? 1 : -1); }
    else if (ev.key === "Enter" && !menu.hidden && found[at]) { ev.preventDefault(); pick(found[at]); }
    else if (ev.key === "Escape" && !menu.hidden) { ev.preventDefault(); close(); }
  });
  menu.addEventListener("mousedown", (ev) => {
    ev.preventDefault();
    const li = ev.target.closest("li[data-i]");
    if (li) { pick(found[li.dataset.i]); input.blur(); }
  });
  return { node: el("div", { class: "pick" }, input, menu), get: () => value, set: (C) => { value = C; input.value = C ? M.name(C) : ""; } };
}

const relSym = (t) => (t.kind === "claimed" ? (t.rel === "lt" ? "<" : t.rel === "eq" ? "=" : "≤") : "?");
function taskItem(t) {
  return el("li", {}, el("a", { href: t.href },
    el("span", { class: "pair" }, nm(M.name(t.A)), sym(relSym(t)), nm(M.name(t.B))),
    status(t.kind, t.kind === "claimed" ? "Claimed" : "Not compared"),
    el("span", { class: "go" }, "Prove it →")));
}
const taskList = (ts) => el("ul", { class: "rows" }, ts.map(taskItem));
function pagedTasks(ts, step = 25) {
  const { box, foot } = paged(ts, taskItem, { step, into: el("ul", { class: "rows" }) });
  return [box, foot];
}

const edgeRow = (e) => el("tr", {},
  el("td", { class: "stmt" }, el("a", { href: theoremHref(e.decl) }, nm(edgeText(e)))),
  el("td", {}, status(e.status, e.status === "proved" ? "Proved" : null)),
  el("td", {}, el("a", { href: theoremHref(e.decl) }, el("code", {}, short(e.decl)))));
const derivedRow = (e) => el("tr", {},
  el("td", { class: "stmt" }, nm(edgeText(e))), el("td", {}, status(e.status, e.status === "proved" ? "Proved" : null)),
  el("td", {}, el("a", { href: theoremHref(e.from) }, el("code", {}, short(e.from)))));
function table(heads, items, row, step = 40) {
  const { box, foot } = paged(items, row, { step, into: el("tbody") });
  return [el("div", { class: "table-wrap" }, el("table", { class: "list" }, el("thead", {}, el("tr", {}, heads.map((h) => el("th", { class: "tag" }, h)))), box)), foot];
}
const edgeTable = (edges) => table(["Statement", "Status", "Lean theorem"], edges, edgeRow);
const derivedTable = (ds) => table(["Comparison", "Status", "Instance of"], ds, derivedRow);

function numberCard(h) {
  const { proved, open } = M.headInfo(h.decl);
  return el("a", { class: "ncard", href: headHref(h.decl) },
    el("div", { class: "top" }, tag(h.kind === "fn" ? "Function" : "Number"), el("code", { class: "tag" }, short(h.decl))),
    el("div", { class: "name" }, nm(h.title)),
    el("p", { class: "blurb" }, doc(firstSentence(h.doc) || "No description yet.")),
    el("div", { class: "counts" }, proved ? status("proved", count(proved, "theorem")) : null, open ? status("open", `${fmt(open)} open`) : status("proved", "Nothing open")));
}

// A chain of names with one link per step: a < b < c. A long one keeps its two ends.
function chainLine(first, steps) {
  const name = (id) => el("span", { class: "n" }, nm(T(id)));
  const out = [name(first)];
  const cut = steps.length > 9 ? [3, steps.length - 3] : null;
  steps.forEach((s, i) => {
    if (cut && i >= cut[0] && i < cut[1]) {
      if (i === cut[0]) out.push(" ", el("span", { class: "skip" }, `… ${fmt(cut[1] - cut[0])} more steps …`), " ", name(steps[cut[1] - 1].to));
      return;
    }
    out.push(" ", s.decl
      ? el("a", { class: "rel" + (s.proved ? "" : " claimed"), href: theoremHref(s.decl), title: short(s.decl) + (s.derived ? " (an instance of it)" : "") }, s.sym)
      : el("span", { class: "rel", title: "arithmetic on numerals" }, s.sym));
    out.push(" ", name(s.to));
  });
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
  const out = el("div", { "aria-live": "polite" });
  const show = () => { if (a.get() && b.get()) out.replaceChildren(verdict(a.get(), b.get())); };
  const a = picker("First number", show), b = picker("Second number", show);
  const set = (A, B) => { a.set(A); b.set(B); show(); };

  // In a small register the longest proof is looked for; in a large one, the two ends of the scale.
  const longest = () => {
    const { classes, chain } = M;
    if (isBig()) return chain.length > 1 ? { A: chain[0], B: chain[chain.length - 1] } : null;
    let best = null;
    for (const A of classes) for (const B of classes) {
      const info = M.pairInfo(A, B);
      if (info.state !== "proved" || info.lo !== A) continue;
      const k = M.stepsOf(info).length;
      if (!best || k > best.k) best = { A, B, k };
    }
    return best;
  };
  const quick = (label, fn) => { const btn = el("button", { type: "button" }, label); btn.addEventListener("click", fn); return btn; };
  let openOnes = null, turn = 0, long = null;
  const nextOpen = () => {
    openOnes = openOnes || [...M.claimedTasks.slice(0, 12), ...M.topOpen(24)];
    const t = openOnes[turn++ % openOnes.length];
    set(t.A, t.B);
  };

  const g1 = M.classOf.get("Googology.googol"), g2 = M.classOf.get("Googology.graham");
  if (g1 && g2 && g1 !== g2) set(g1, g2);
  else if (M.chain.length > 1) set(M.chain[0], M.chain[M.chain.length - 1]);
  else if (M.classes.length > 1) set(M.classes[0], M.classes[1]);

  return el("section", { class: "sheet ink cmp" },
    el("div", { class: "head" }, tag("Comparator"), tag(`${fmt(M.pairCount)} pairs`)),
    el("div", { class: "picks" }, a.node, el("span", { class: "vs" }, "against"), b.node),
    el("div", { class: "quick" },
      M.counts.open + M.counts.claimed > 0 ? quick("Show one nobody has proved", nextOpen) : null,
      M.chain.length > 1 ? quick(isBig() ? "Show a long proof" : "Show the longest proof", () => { long = long || longest(); if (long) set(long.A, long.B); }) : null,
      quick("Swap", () => set(b.get(), a.get()))),
    out);
}

// ---------- the ladder ----------

// The rungs a short ladder shows when the chain is long: both ends, and from each of ten
// stretches the number with the most theorems.
function landmarks() {
  const { chain } = M, m = chain.length;
  if (m <= 16) return chain.map((_, i) => i);
  const picks = new Set([0, m - 1]);
  for (let s = 0; s < 10; s++) {
    const a = 1 + Math.floor((s * (m - 2)) / 10), b = 1 + Math.floor(((s + 1) * (m - 2)) / 10);
    let best = -1;
    for (let i = a; i < b; i++) if (best < 0 || worth(chain[i]) > worth(chain[best])) best = i;
    if (best >= 0) picks.add(best);
  }
  return [...picks].sort((x, y) => x - y);
}
// A named number counts for more than a value of a function, and more the more is proved about it.
const worth = (C) => (C[0].head && C[0].natArg == null ? 1000 : 0) + (C[0].head ? M.edgesOfHead(C[0].head).length : 0);

// `shown` lists the rungs to draw, as positions on the chain; `floating` the numbers off the chain.
function ladderView(shown, floating) {
  const { chain } = M;
  const m = shown.length;
  const rungRow = (p) => 2 * (m - 1 - p) + 2;
  const lastRow = 2 * m + 1;
  // A range on the chain becomes a range of drawn rungs: the nearest drawn rung on either side.
  const place = ({ lo, hi }) => {
    let a = null, b = null;
    shown.forEach((c, p) => { if (lo != null && c <= lo) a = p; if (b == null && hi != null && c >= hi) b = p; });
    return { start: b == null ? 1 : rungRow(b) + 1, end: a == null ? lastRow + 1 : rungRow(a) };
  };

  // Numbers off the chain share a column when their ranges do not overlap.
  const floats = floating
    .map((F) => { const p = M.span(F, false), q = M.span(F, true); return { F, p, q, sp: place(p), sq: place(q) }; })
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
  shown.forEach((c, p) => {
    const C = chain[c];
    ladder.append(el("div", { class: "rung", style: `grid-row:${rungRow(p)}` },
      el("div", { class: "name" }, nodeLink(C[0])),
      C.length > 1 ? el("div", { class: "alias" }, C.slice(1).map((n) => [el("span", { class: "eq" }, "="), nodeLink(n)])) : null));
    if (p === 0) return;
    const d = shown[p - 1];
    if (c - d > 1) {
      ladder.append(el("div", { class: "step gap", style: `grid-row:${rungRow(p) + 1}` },
        el("a", { href: `#/ladder/${chain.length - 1 - c}` }, el("b", {}, "⋮"), `${count(c - d - 1, "number")} in between, every step a theorem`)));
      return;
    }
    const info = M.pairInfo(chain[d], C), steps = M.stepsOf(info), names = theoremsIn(steps);
    ladder.append(el("div", { class: "step", style: `grid-row:${rungRow(p) + 1}` },
      el("a", { href: M.pairHref(chain[d], C), title: `${M.name(chain[d])} ${info.sym} ${M.name(C)}` },
        el("b", {}, info.sym), names.length === 1 && steps.length === 1 ? short(names[0]) : count(steps.length, "step"))));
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
      floats.length ? el("span", {}, el("i", { style: "width:0;height:18px;border-top:0;border-left:1.5px solid var(--ink-2)" }), "Where a number can still be, by proof") : null,
      floats.some((f) => f.q.lo !== f.p.lo || f.q.hi !== f.p.hi) ? el("span", {}, el("i", { class: "c" }), "Where it is if the claims hold") : null),
  ];
}

// The ladder as a page section: all of it while it is short, its landmarks once it is long.
function ladderSection() {
  const { chain, floating } = M;
  const shown = landmarks();
  const whole = shown.length === chain.length && floating.length <= 6;
  const floats = whole ? floating : [...floating].sort((x, y) => worth(y) - worth(x)).slice(0, 3);
  const nodes = ladderView(shown, floats);
  if (!whole) nodes.push(el("p", { class: "fine", style: "margin-top:14px" },
    `The scale has ${count(chain.length, "number")}, and ${fmt(shown.length)} of them are drawn here. `,
    floating.length ? `${count(floating.length, "more number")} ${floating.length === 1 ? "is" : "are"} not pinned to one place on it yet; ${fmt(floats.length)} of them ${floats.length === 1 ? "is" : "are"} drawn. ` : null,
    el("a", { href: "#/ladder" }, "The whole ladder →")));
  return nodes;
}

function ladderPage(from) {
  const { chain, floating } = M, m = chain.length;
  const start = Math.max(0, Math.min(Math.max(0, m - 1), Number(from) || 0));   // counted from the top
  const holder = el("div");
  let len = Math.min(40, m - start);
  const draw = () => {
    const top = m - 1 - start, shown = [];
    for (let c = top - len + 1; c <= top; c++) shown.push(c);
    const left = top - len + 1;
    const more = el("button", { type: "button", class: "btn ghost small" }, `Show ${fmt(Math.min(40, left))} more below`);
    more.addEventListener("click", () => { len = Math.min(m - start, len + 40); draw(); });
    holder.replaceChildren(ladderView(shown, [])[0],
      el("div", { class: "pager" }, left > 0 ? more : null, el("span", { class: "fine" }, `Rungs ${fmt(start + 1)} to ${fmt(start + len)} of ${fmt(m)}, counted from the top`)));
  };
  if (m) draw();

  const out = el("div");
  const show = (text) => {
    const ts = terms(text);
    const list = ts.length ? floating.filter((F) => { const hay = M.fold(F.map((n) => n.title).join(" ")); return ts.every((t) => hay.includes(t)); }) : floating;
    const none = (what) => el("span", { class: "muted" }, what);
    out.replaceChildren(...(list.length ? table(["Number", "Proved bigger than", "Proved smaller than"], [...list].reverse(), (F) => {
      const p = M.span(F, false);
      return el("tr", {}, el("td", { class: "stmt" }, classNames(F)),
        el("td", {}, p.lo != null ? nodeLink(chain[p.lo][0]) : none("nothing on the scale")),
        el("td", {}, p.hi != null ? nodeLink(chain[p.hi][0]) : none("nothing on the scale")));
    }) : [el("p", { class: "empty" }, "No number by that name is off the scale.")]));
  };
  show("");

  return {
    title: "The ladder · Googology", nav: "map",
    nodes: [
      pageHead([el("a", { href: "#/map" }, "Map"), "Ladder"], "The ladder", `The longest chain of numbers in which every step is a theorem: ${count(m, "number")}, the biggest at the top.`,
        start > 0 ? [el("a", { href: "#/ladder" }, "Start from the top")] : null),
      holder,
      floating.length ? [
        sec("", `Not on the scale (${fmt(floating.length)})`, "These numbers are not pinned to one place yet. Each line gives the closest rungs that are proved to lie below and above it."),
        floating.length > 12 ? el("div", { class: "controls" }, filterField("Filter by name…", show)) : null,
        sheet(null, out)] : null],
  };
}

// ---------- the map ----------

const WORD = { "<": "is smaller than", ">": "is bigger than", "≤": "is at most", "≥": "is at least", "=": "equals", "?": "has not been compared with" };

// The cells for some rows and columns of the map. `read` is told which cell is pointed at.
function matrixTable(rows, cols, read) {
  const colHeads = cols.map((C) => el("th", { class: "col", scope: "col" }, el("span", {}, nm(M.name(C)))));
  const rowHeads = [];
  const body = rows.map((R, r) => {
    const th = el("th", { class: "row", scope: "row" }, nodeLink(R[0]));
    rowHeads.push(th);
    return el("tr", {}, th, cols.map((C, c) => {
      if (R === C) return el("td", { class: "self" });
      const info = M.pairInfo(R, C);
      return el("td", { class: info.state, "data-r": r, "data-c": c },
        el("a", { href: M.pairHref(R, C), "aria-label": `${M.name(R)} ${WORD[info.sym]} ${M.name(C)}: ${info.state}` }, info.sym));
    }));
  });
  const tbl = el("table", { class: "matrix" }, el("thead", {}, el("tr", {}, el("th"), colHeads)), el("tbody", {}, body));
  let hot = [];
  const point = (ev) => {
    const td = ev.target.closest && ev.target.closest("td[data-r]");
    if (!td) return;
    hot.forEach((x) => x.classList.remove("hot"));
    hot = [rowHeads[td.dataset.r], colHeads[td.dataset.c]];
    hot.forEach((x) => x.classList.add("hot"));
    read(rows[td.dataset.r], cols[td.dataset.c]);
  };
  tbl.addEventListener("mouseover", point);
  tbl.addEventListener("focusin", point);
  return tbl;
}

function readout() {
  const big = el("div", { class: "big" }, "Point at a cell.");
  const line = el("div", {}, el("p", { class: "fine" }, "Each cell is one pair of numbers. A click opens its proof, or the task of proving it."));
  const show = (R, C) => {
    const info = M.pairInfo(R, C);
    big.replaceChildren(...nm(M.name(R)), sym(info.sym), ...nm(M.name(C)));
    const n = info.lo ? theoremsIn(M.stepsOf(info)).length : 0;
    line.replaceChildren(
      status(info.state, info.state === "proved" ? (n ? `Proved, from ${count(n, "theorem")}` : "Proved by arithmetic") : info.state === "claimed" ? "Claimed, not proved" : "Open: not compared"),
      el("p", { class: "fine", style: "margin-top:8px" }, info.state === "proved" ? "Click to read the proof path." : "Click to see the statement to prove."));
  };
  return { node: el("aside", { class: "sheet readout" }, tag("Reading"), big, line), show };
}
const pairLegend = () => el("div", { class: "legend" },
  status("proved", `${fmt(M.counts.proved)} proved`), status("claimed", `${fmt(M.counts.claimed)} claimed, not proved`), status("open", `${fmt(M.counts.open)} open`));

function matrixView() {
  const read = readout();
  if (isBig()) return el("div", { class: "matrix-note" }, el("div", {}, bigMap(read), pairLegend()), read.node);
  const list = [...M.classes].reverse();
  return el("div", { class: "matrix-note" }, el("div", {}, el("div", { class: "matrix-wrap" }, matrixTable(list, list, read.show)), pairLegend()), read.node);
}

// A map too large to draw cell by cell: a picture of the whole of it, where each dot stands for
// many pairs, and a window of single cells that can be moved over it.
function bigMap(read) {
  const K = M.classes.length, size = Math.min(K, innerWidth < 720 ? 7 : 12);
  const at = (d) => M.classes[K - 1 - d];   // position 0 is the biggest number
  const { B, share } = M.blocks(220);
  const canvas = el("canvas", { width: B, height: B, role: "img", "aria-label": `The whole map of ${fmt(K)} numbers. A dot with more ink has more of its pairs proved.` });
  const img = canvas.getContext("2d").createImageData(B, B);
  for (let i = 0; i < B * B; i++) {
    const s = share[i];
    img.data[4 * i] = 20; img.data[4 * i + 1] = 22; img.data[4 * i + 2] = 27;
    img.data[4 * i + 3] = s > 0 ? Math.round(36 + 219 * s) : 0;
  }
  canvas.getContext("2d").putImageData(img, 0, 0);
  const frame = el("i", { class: "frame" });
  const where = el("p", { class: "fine" });
  const holder = el("div", { class: "matrix-wrap" });
  let r0 = 0, c0 = 0;
  const go = (r, c) => {
    const clamp = (x) => Math.max(0, Math.min(K - size, Math.round(x)));
    r0 = clamp(r); c0 = clamp(c);
    const rows = [], cols = [];
    for (let i = 0; i < size; i++) { rows.push(at(r0 + i)); cols.push(at(c0 + i)); }
    holder.replaceChildren(matrixTable(rows, cols, read.show));
    frame.style.cssText = `left:${(c0 / K) * 100}%; top:${(r0 / K) * 100}%; width:${(size / K) * 100}%; height:${(size / K) * 100}%`;
    where.textContent = `Rows ${fmt(r0 + 1)} to ${fmt(r0 + size)} and columns ${fmt(c0 + 1)} to ${fmt(c0 + size)} of ${fmt(K)}, counted from the biggest number.`;
  };
  const whole = el("div", { class: "overview" }, canvas, frame);
  whole.addEventListener("click", (ev) => {
    const box = whole.getBoundingClientRect();
    go(((ev.clientY - box.top) / box.height) * K - size / 2, ((ev.clientX - box.left) / box.width) * K - size / 2);
  });
  const centre = picker("Centre the window on a number", (C) => go(K - 1 - C.ix - size / 2, K - 1 - C.ix - size / 2), "Centre on a number…");
  const arrow = (label, text, dr, dc) => { const b = el("button", { type: "button", class: "btn ghost small", "aria-label": label }, text); b.addEventListener("click", () => go(r0 + dr * (size - 1), c0 + dc * (size - 1))); return b; };
  const first = M.topOpen(1)[0];
  if (first) go(K - 1 - Math.max(first.A.ix, first.B.ix) - size / 2, K - 1 - Math.min(first.A.ix, first.B.ix) - size / 2);
  else go(0, 0);
  const per = Math.ceil(K / B);
  return [
    el("div", { class: "mapbig" }, whole,
      el("div", {},
        el("p", {}, `The whole map: ${fmt(K)} numbers down and across, the biggest at the top left. `, per > 1 ? `Each dot stands for about ${fmt(per * per)} pairs` : "Each dot is one pair", ", and the more ink it has, the more of them are proved. The frame marks the cells drawn below. Click anywhere to move it."),
        centre.node,
        el("div", { class: "arrows" }, arrow("Move the window up", "↑", -1, 0), arrow("Move the window down", "↓", 1, 0), arrow("Move the window left", "←", 0, -1), arrow("Move the window right", "→", 0, 1)),
        where)),
    holder,
  ];
}

// ---------- pages ----------

function homePage() {
  const { g, counts } = M;
  const proved = g.edges.filter((e) => e.status === "proved");
  const claimed = g.edges.filter((e) => e.status !== "proved");
  const claimedTasks = M.claimedTasks, openTasks = M.topOpen(6);
  const pairs = counts.pairs, settled = counts.proved, todo = counts.claimed + counts.open;
  const big = isBig();

  const hero = el("section", { class: "hero" },
    el("div", {},
      el("div", { class: "eyebrow" }, tag(`A register of large numbers · Lean ${g.lean || "4"}`)),
      el("h1", {}, "Large numbers, compared by proof.", el("em", {}, todo ? "Prove the next one." : "Add the next one.")),
      el("p", { class: "lede" }, "Every number here is a definition in Lean 4, and every “bigger than” is a theorem that Lean has checked. Where nobody has a proof yet, the page says so, and ", el("b", {}, "the proof is yours to write.")),
      cmdLine(`Read ${JOIN} and follow it.`, "Copy for your agent"),
      el("p", { class: "fine" }, "Paste that line into Claude Code, Codex, Cursor or any agent that can run a shell. It picks an open comparison, proves it and prepares the pull request. By hand, the same steps are on the ", el("a", { href: "#/contribute" }, "Contribute"), " page."),
      el("div", { class: "actions" }, el("a", { class: "btn signal", href: "#/open" }, `See the ${count(todo, "comparison")} to prove`), el("a", { class: "btn ghost", href: "#/numbers" }, "Browse the numbers"))),
    comparator());

  const cell = (label, value, note) => el("div", {}, tag(label), el("div", { class: "v" }, fmt(value)), el("div", { class: "d" }, note));
  const block = el("section", { class: "block", "aria-label": "The register in figures" },
    cell("Numbers", g.heads.length, "numbers and functions, each a definition in Lean"),
    cell("Theorems", proved.length, "comparisons proved, with no sorry and only the standard axioms"),
    cell("Claims", claimed.length, "stated in the literature, waiting for a proof"),
    cell("Open", counts.open, "pairs nobody has compared"),
    el("div", {}, tag("Pairs settled by proof"),
      el("div", { class: "v" }, fmt(settled), el("small", {}, ` of ${fmt(pairs)}`)),
      el("div", { class: "meter", role: "img", "aria-label": `${fmt(settled)} pairs proved, ${fmt(counts.claimed)} only claimed, ${fmt(counts.open)} open, of ${fmt(pairs)}` },
        settled ? el("i", { class: "p", style: `flex:${settled}` }) : null,
        counts.claimed ? el("i", { class: "c", style: `flex:${counts.claimed}` }) : null,
        counts.open ? el("i", { class: "o", style: `flex:${counts.open}` }) : null),
      el("div", { class: "key" }, status("proved", `${fmt(settled)} proved`), status("claimed", `${fmt(counts.claimed)} claimed`), status("open", `${fmt(counts.open)} open`))));

  const start = el("div", { class: "cols" },
    el("section", { class: "sheet" }, tag("Claims waiting for a proof"),
      claimedTasks.length ? taskList(claimedTasks.slice(0, 6)) : el("p", { class: "empty" }, "Every recorded claim has a proof."),
      el("p", { class: "fine", style: "margin-top:12px" }, "The literature says which one is bigger, and the claim is kept with its source. What is missing is the Lean proof."),
      claimedTasks.length > 6 ? el("a", { class: "more", href: "#/open" }, `All ${fmt(claimedTasks.length)} claims →`) : null),
    el("section", { class: "sheet open" }, tag("Pairs nobody has compared"),
      openTasks.length ? taskList(openTasks) : el("p", { class: "empty" }, "Every pair is settled."),
      counts.open > 6 ? el("a", { class: "more", href: "#/open" }, `All ${fmt(counts.open)} open pairs →`) : null));

  const featured = g.heads.length > 12 ? [...g.heads].sort((x, y) => M.edgesOfHead(y.decl).length - M.edgesOfHead(x.decl).length).slice(0, 12) : g.heads;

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
      ladderSection(),
      sec("02", "The map of what is known", big
        ? "Every pair of numbers, read from the row to the column. The picture shows where the proofs are; the cells show a part of it one pair at a time. A solid cell is a theorem. The dotted ones are open: that is where the work is."
        : "Every pair of numbers, read from the row to the column. A solid cell is a theorem. The dotted ones are open: that is where the work is."),
      matrixView(),
      sec("03", "Where to start", counts.open > 6 ? "Each line is one theorem that nobody has proved here yet. The open pairs listed first are the ones whose proof would settle the most other pairs." : "Each line is one theorem that nobody has proved here yet."),
      start,
      sec("04", "The numbers", featured.length < g.heads.length
        ? `Each one is a definition in Lean with a page of its own: what it is, where it comes from, and everything proved about it. These are the ${fmt(featured.length)} with the most theorems.`
        : "Each one is a definition in Lean with a page of its own: what it is, where it comes from, and everything proved about it."),
      el("div", { class: "grid" }, featured.map(numberCard)),
      featured.length < g.heads.length ? el("a", { class: "more", href: "#/numbers" }, `All ${fmt(g.heads.length)} numbers →`) : null,
      sec("05", "Take part", "Everything on this site comes from one Lean library. You change the site by changing the library."),
      how],
  };
}

const pageHead = (crumbs, h1, lede, meta) => el("header", { class: "page-head" },
  crumbs ? el("div", { class: "crumbs tag" }, crumbs.map((c, i) => [i ? el("span", { class: "sep" }, "/") : null, c])) : null,
  el("h1", {}, h1), lede ? el("p", { class: "lede" }, lede) : null, meta ? el("div", { class: "meta" }, meta) : null);

function numbersPage() {
  const hs = M.g.heads;
  const hay = new Map();
  const text = (h) => { if (!hay.has(h)) hay.set(h, M.fold(`${h.title} ${h.decl} ${plain(h.doc)}`)); return hay.get(h); };
  const state = { q: "", kind: null, sort: null };
  const out = el("div");
  const draw = () => {
    const ts = terms(state.q);
    let list = hs.filter((h) => (!state.kind || h.kind === state.kind) && ts.every((t) => text(h).includes(t)));
    if (state.sort === "theorems") list = [...list].sort((x, y) => M.edgesOfHead(y.decl).length - M.edgesOfHead(x.decl).length);
    else if (state.sort === "open") list = [...list].sort((x, y) => M.headInfo(y.decl).open - M.headInfo(x.decl).open);
    else if (state.sort === "name") list = [...list].sort((x, y) => x.title.localeCompare(y.title, "en", { numeric: true }));
    if (!list.length) return out.replaceChildren(el("p", { class: "empty" }, "No number by that name. If it belongs here, you can add it."));
    const { box, foot } = paged(list, numberCard, { step: 48, into: el("div", { class: "grid" }) });
    out.replaceChildren(box, foot);
  };
  draw();
  const set = (key) => (o) => { state[key] = o.value; draw(); };
  return {
    title: "Numbers · Googology", nav: "numbers",
    nodes: [
      pageHead(null, "Numbers", [`${count(hs.length, "definition")} in Lean so far: single numbers, and functions that give a number for each n. To add one, see `, el("a", { href: "#/contribute" }, "Contribute"), "."]),
      hs.length > 12 ? el("div", { class: "controls" },
        filterField("Filter by name or description…", (v) => { state.q = v; draw(); }),
        choice("Kind", [{ label: "All", value: null }, { label: "Numbers", value: "num" }, { label: "Functions", value: "fn" }], set("kind")),
        choice("Order", [{ label: "As in the library", value: null }, { label: "Most theorems", value: "theorems" }, { label: "Most open", value: "open" }, { label: "A to Z", value: "name" }], set("sort"))) : null,
      out],
  };
}

function mapPage() {
  return {
    title: "Map · Googology", nav: "map",
    nodes: [
      pageHead(null, "The map of what is known", `${count(M.pairCount, "pair")} of numbers, read from the row to the column. Numbers proved equal share one row.`),
      matrixView(),
      sec("", "The ladder", "The same knowledge as a scale. Bigger numbers are higher, and each step names its theorem."),
      ladderSection()],
  };
}

// One number against the others: all of them in a small register, its closest neighbours in a large one.
function versusList(C) {
  const me = el("li", { class: "me" }, el("div", {}, sym("•"), el("span", { class: "nm" }, nm(C.map((n) => n.title).join(" = "))), tag("this number")));
  const line = (D) => {
    const info = M.pairInfo(C, D);
    return el("li", { class: info.state }, el("a", { href: M.pairHref(C, D) },
      sym(info.sym), el("span", { class: "nm" }, nm(M.name(D))),
      status(info.state, info.state === "proved" ? "Proved" : info.state === "claimed" ? "Claimed" : "Open")));
  };
  if (!isBig()) return el("ul", { class: "versus" }, [...M.classes].reverse().map((D) => (D === C ? me : line(D))));
  const above = M.nearestAbove(C), below = M.nearestBelow(C), k = M.known(C);
  const more = (n, what) => (n > 0 ? el("li", { class: "skip" }, el("div", {}, sym("⋮"), el("span", { class: "nm" }, `${count(n, "more number")} proved ${what}`))) : null);
  const go = picker("Compare with another number", (D) => { if (D !== C) location.hash = M.pairHref(C, D); }, "Compare with any number…");
  return [
    el("ul", { class: "versus" }, more(k.above - Math.min(8, above.length), "bigger"), above.slice(0, 8).reverse().map(line), me, below.slice(0, 8).map(line), more(k.below - Math.min(8, below.length), "smaller")),
    el("div", { class: "meta-row" }, status("proved", `Smaller than ${fmt(k.above)}`), status("proved", `Bigger than ${fmt(k.below)}`), k.unsettled ? status("open", `${fmt(k.unsettled)} not settled`) : null),
    go.node,
  ];
}

function numberPage(key) {
  const h = M.headShort.get(key);
  if (!h) return notFound(`There is no number called “${key}” in the register.`);
  const edges = M.edgesOfHead(h.decl);
  const { proved, open } = M.headInfo(h.decl);
  const tasks = open ? M.tasksOfHead(h.decl, 4) : [];
  const isFn = h.kind === "fn";
  const C = M.classOf.get(h.decl);

  const main = [];
  main.push(sheet("About", el("div", { class: "prose" }, h.doc ? prose(h.doc) : el("p", { class: "muted" }, "Nobody has written a description yet. It goes in the docstring of the definition."))));
  main.push(sheet("Definition", codeBlock(withoutDoc(h.code), { caption: `${h.file}:${h.line}`, href: fileUrl(h) })));

  if (!isFn && C) {
    main.push(sheet(isBig() ? `${h.title} and its closest neighbours` : `${h.title} against every other number`, versusList(C),
      el("p", { class: "fine", style: "margin-top:12px" }, isBig()
        ? "The lines are the closest numbers proved bigger and smaller. Read each from this number: “<” means it is the smaller one."
        : "Read each line from this number: “<” means it is the smaller one. Every line opens the proof, or the task of proving it.")));
  } else if (isFn) {
    const values = M.valuesOfHead(h.decl);
    main.push(sheet(`Values that appear in the graph (${fmt(values.length)})`, values.length ? table(["Value", "Proved bigger than", "Proved smaller than"], values, (n) => {
      const D = M.classOf.get(n.id);
      const same = D.filter((x) => x.id !== n.id);
      return el("tr", {},
        el("td", { class: "stmt" }, nm(n.title), same.length ? el("span", { class: "muted" }, " = ", same.map((x, i) => [i ? " = " : null, nodeLink(x)])) : null),
        el("td", {}, classList(M.nearestBelow(D).slice(0, 4), "nothing yet")),
        el("td", {}, classList(M.nearestAbove(D).slice(0, 4), "nothing yet")));
    }, 30) : el("p", { class: "empty" }, "No value of this function appears in a comparison yet.")));
  }
  main.push(sheet(`Theorems that mention it (${fmt(edges.length)})`, edges.length ? edgeTable(edges) : el("p", { class: "empty" }, "No theorem about it yet.")));

  const side = [];
  if (open) side.push(el("section", { class: "sheet open" }, tag("Put your agent on this number"),
    el("p", {}, `${count(open, "comparison")} with it ${open === 1 ? "is" : "are"} still open. Hand your agent this line:`),
    cmdLine(`Read ${JOIN} and prove an open comparison about ${short(h.decl)}.`),
    el("div", { style: "margin-top:14px" }, taskList(tasks)),
    open > tasks.length ? el("a", { class: "more", href: C && !isFn ? `#/open/with/${enc(h.decl)}` : "#/open" }, C && !isFn ? `All ${fmt(open)} of them →` : "All open comparisons →") : null));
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
        [proved ? status("proved", count(proved, "theorem")) : null, open ? status("open", `${fmt(open)} open`) : status("proved", "Nothing open")]),
      el("div", { class: "detail" }, el("div", { class: "col" }, main), el("div", { class: "col side" }, side))],
  };
}

// The open pairs are too many to list once the register is large. The page shows the claims, the
// open pairs worth the most, and the open pairs of any one number.
function openPage(withId) {
  const { counts, claimedTasks } = M;
  const total = counts.claimed + counts.open;
  const top = M.topOpen(300);
  const ranked = counts.open > top.length;
  const one = el("div");
  const showOne = (C) => {
    const { total: n, tasks } = M.openWith(C, 200);
    const mine = claimedTasks.filter((t) => t.A === C || t.B === C);
    one.replaceChildren(
      sec("", `Open with ${M.name(C)} (${fmt(n + mine.length)})`, n > tasks.length ? `The ${fmt(tasks.length)} whose proof would settle the most are listed.` : null),
      mine.length + tasks.length ? sheet(null, pagedTasks([...mine, ...tasks])) : el("p", { class: "empty" }, "Every pair with this number is settled."));
  };
  const pick = picker("The open comparisons of one number", showOne, "The open comparisons of one number…");
  const C0 = withId && M.classOf.get(withId);
  if (C0) { pick.set(C0); showOne(C0); }
  return {
    title: "Open comparisons · Googology", nav: "open",
    nodes: [
      pageHead(null, "Open comparisons", `${count(total, "pair")} of numbers that no proof settles yet. Each one is a theorem waiting for its first proof.`),
      el("div", { class: "sheet open", style: "margin-bottom:8px" }, tag("With an agent"),
        el("p", {}, "This line is enough to start. The agent picks one of the comparisons below, proves it and prepares the pull request."),
        cmdLine(`Read ${JOIN} and follow it.`)),
      ranked || C0 ? [el("div", { class: "controls", style: "margin-top:28px" }, pick.node), one] : null,
      sec("", `Claims waiting for a proof (${fmt(claimedTasks.length)})`, counts.claimed > claimedTasks.length
        ? `The literature says which one is bigger. The Lean proof is missing. Together these claims would settle ${count(counts.claimed, "pair")}.`
        : "The literature says which one is bigger. The Lean proof is missing."),
      claimedTasks.length ? sheet(null, pagedTasks(claimedTasks)) : el("p", { class: "empty" }, "Every recorded claim has a proof."),
      sec("", `Not compared yet (${fmt(counts.open)})`, ranked
        ? `No proof and no recorded claim. Listed are the ${fmt(top.length)} whose proof would settle the most other pairs; for the rest, choose a number above.`
        : "No proof and no recorded claim. Finding out which one is bigger is part of the task."),
      top.length ? sheet(null, pagedTasks(top)) : el("p", { class: "empty" }, "Every pair is settled.")],
  };
}

// The steps of a proof path, in words. A very long path keeps its two ends until asked for the rest.
function pathList(first, steps, all) {
  const node = (id) => el("li", { class: "node" }, nodeLink(M.byId.get(id), T(id)));
  const via = (s) => {
    const edge = s.decl && M.edgeOf.get(s.decl);
    return el("li", { class: "via" + (s.proved ? "" : " claimed") },
      el("div", { class: "how" }, sym(s.sym),
        s.arith ? "arithmetic on numerals"
          : [s.derived ? "an instance of " : null, el("a", { href: theoremHref(s.decl) }, el("code", {}, short(s.decl))), s.proved ? null : status("claimed", "claimed, not proved")]),
      edge && edge.doc ? el("p", {}, doc(firstSentence(edge.doc))) : null);
  };
  const ol = el("ol", { class: "path" }, node(first));
  const cut = !all && steps.length > 40 ? [12, steps.length - 12] : null;
  steps.forEach((s, i) => {
    if (cut && i >= cut[0] && i < cut[1]) {
      if (i > cut[0]) return;
      const btn = el("button", { type: "button", class: "btn ghost small" }, `Show the ${fmt(cut[1] - cut[0])} steps in between`);
      btn.addEventListener("click", () => ol.replaceWith(pathList(first, steps, true)));
      ol.append(el("li", { class: "via gap" }, btn), node(steps[cut[1] - 1].to));
      return;
    }
    ol.append(via(s), node(s.to));
  });
  return ol;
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
  const t = M.task(A, B);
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
  const derived = M.g.derived;
  const head = pageHead(null, "Theorems", `${count(proved.length, "comparison")} proved in Lean. Each row is one theorem, and its page shows the whole proof.`);
  if (M.g.edges.length + derived.length <= 60) {
    return {
      title: "Theorems · Googology", nav: "theorems",
      nodes: [head,
        sheet(null, edgeTable(proved)),
        rest.length ? [sec("", `Claims, not proved (${rest.length})`, "Statements from the literature, kept with their source until someone proves them."), sheet(null, edgeTable(rest))] : null,
        derived.length ? [
          sec("", `Instances (${derived.length})`, "A theorem about a function, or its monotonicity, gives one comparison for each value that appears in the graph. These are derived automatically."),
          sheet(null, derivedTable(derived))] : null],
    };
  }
  const kinds = [
    { label: `Proved (${fmt(proved.length)})`, list: proved, draw: edgeTable, note: "Checked by Lean, with no sorry and only the standard axioms." },
    { label: `Claims (${fmt(rest.length)})`, list: rest, draw: edgeTable, note: "Statements from the literature, kept with their source until someone proves them." },
    { label: `Instances (${fmt(derived.length)})`, list: derived, draw: derivedTable, note: "A theorem about a function, or its monotonicity, gives one comparison for each value that appears in the graph. These are derived automatically." },
  ];
  const hay = new Map();
  const text = (e) => { if (!hay.has(e)) hay.set(e, M.fold(`${edgeText(e)} ${e.decl || e.from}`)); return hay.get(e); };
  const state = { q: "", kind: kinds[0] };
  const out = el("div");
  const draw = () => {
    const ts = terms(state.q);
    const list = ts.length ? state.kind.list.filter((e) => ts.every((t) => text(e).includes(t))) : state.kind.list;
    out.replaceChildren(el("p", { class: "fine" }, state.kind.note, ts.length ? ` ${count(list.length, "match", "matches")}.` : ""),
      ...(list.length ? state.kind.draw(list) : [el("p", { class: "empty" }, "No theorem matches.")]));
  };
  draw();
  return {
    title: "Theorems · Googology", nav: "theorems",
    nodes: [head,
      el("div", { class: "controls" }, filterField("Filter by statement or Lean name…", (v) => { state.q = v; draw(); }), choice("Kind", kinds, (k) => { state.kind = k; draw(); })),
      sheet(null, out)],
  };
}

function theoremPage(key) {
  const e = M.edgeShort.get(key);
  if (!e) return notFound(`There is no theorem called “${key}”.`);
  const isProved = e.status === "proved";
  const derived = M.derivedOf(e.decl);
  const ends = [...new Set([e.lhs, e.rhs])].map((id) => M.byId.get(id)).filter(Boolean);
  const A = M.classOf.get(e.lhs), B = M.classOf.get(e.rhs);
  const task = !isProved && A && B && A !== B ? M.task(A, B) : null;
  const main = [];
  if (e.doc) main.push(sheet("In words", el("div", { class: "prose" }, prose(e.doc))));
  main.push(sheet(isProved ? "Statement and proof" : "Statement, with no proof yet", codeBlock(withoutDoc(e.code), { caption: `${e.file}:${e.line}`, href: fileUrl(e) })));
  if (derived.length) {
    const { box, foot } = paged(derived, (d) => el("li", {}, nm(edgeText(d))), { step: 30, into: el("ul", { class: "plain" }) });
    main.push(sheet(`What follows from it (${fmt(derived.length)})`, box, foot));
  }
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
  const fold = M.fold;
  // The index is made when the search is first opened. It holds the numbers, the theorems, the
  // claims and the open pairs worth the most; the open pairs of one number are on its own page.
  let items = null;
  const index = () => {
    items = [];
    for (const h of M.g.heads) items.push({ type: h.kind === "fn" ? "Function" : "Number", title: h.title, sub: short(h.decl), href: headHref(h.decl), hay: fold(`${h.title} ${h.decl} ${plain(h.doc)}`) });
    for (const t of [...M.claimedTasks, ...M.topOpen(200)]) { const title = `${M.name(t.A)} ${relSym(t)} ${M.name(t.B)}`; items.push({ type: "Open", title, sub: t.kind === "claimed" ? "claimed" : "not compared", href: t.href, hay: fold(title + " open vs") }); }
    for (const e of M.g.edges) items.push({ type: e.status === "proved" ? "Theorem" : "Claim", title: edgeText(e), sub: short(e.decl), href: theoremHref(e.decl), hay: fold(`${edgeText(e)} ${e.decl} ${plain(e.doc)}`) });
  };
  let shown = [], at = 0;
  const draw = () => {
    const ts = terms(input.value);
    shown = [];
    for (const x of items) { if (ts.every((t) => x.hay.includes(t))) { shown.push(x); if (shown.length === 12) break; } }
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
  const open = () => { if (dlg.open) return; if (!items) index(); input.value = ""; draw(); dlg.showModal(); input.focus(); };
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
  else if (page === "ladder") view = ladderPage(a);
  else if (page === "open" && a === "with" && b) view = openPage(b);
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
  // A transition that a quicker one replaces is dropped, which is not an error.
  if (!firstPaint && !calm && document.startViewTransition) document.startViewTransition(apply).ready.catch(() => {});
  else apply();
  firstPaint = false;
}

// The graph is graph.json. A file made by scripts/stress-graph.mjs can be shown in its place with
// ?graph=stress.json, to see how the pages hold up with many more numbers.
const asked = new URLSearchParams(location.search).get("graph");
const GRAPH = asked && /^[\w-]+\.json$/.test(asked) ? asked : "graph.json";

setupTheme();
fetch(GRAPH)
  .then((r) => { if (!r.ok) throw new Error(`${GRAPH} could not be read (${r.status})`); return r.json(); })
  .then((g) => {
    M = buildModel(g);
    M.headShort = new Map(g.heads.map((h) => [short(h.decl), h]));
    M.edgeShort = new Map(g.edges.map((e) => [short(e.decl), e]));
    setupSearch();
    window.addEventListener("hashchange", route);
    route();
  })
  .catch((err) => {
    document.getElementById("app").replaceChildren(
      el("div", { id: "error" }, "The graph could not be shown.", el("br"), String(err.message || err), el("br"),
        "Run scripts/build-site.sh to create graph.json, then reload."));
  });
