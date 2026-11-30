import { createPaperPages } from "./paper-pages.js";
import * as researchHandoffs from "./handoffs.js";
import { REPO, leanExpr, leanName, proposalLinks, refinementGoals, short } from "./register.js";
import { createCreditPages, monthUTC } from "./credit-pages.js";
import { authorsOf, proofStandings } from "./standings.js";


// The Void renderer and the browser draw the same pages from the checked graph.
export function createViews({ document, model: M, origin, href, navigate = (url) => document.location.assign(url) }) {
  const JOIN = origin + "/join.txt";
  const definitionPrompt = `Read ${JOIN} and draft a proposal for a number or function. Include its source passage, definition and first comparison to investigate.`;

  // ---------- small helpers ----------

  const el = (tag, attrs = {}, ...children) => {
    const node = document.createElement(tag);
    for (const [k, v] of Object.entries(attrs)) {
      if (v == null || v === false) continue;
      if (k === "class") node.className = v;
      else if (k === "style") node.style.cssText = v;
      else node.setAttribute(k, k === "href" ? href(v) : v);
    }
    for (const c of children.flat(Infinity)) {
      if (c == null || c === false) continue;
      node.append(c.nodeType ? c : document.createTextNode(String(c)));
    }
    return node;
  };
  const enc = encodeURIComponent;
  const fmt = (n) => Number(n).toLocaleString("en-US");
  const count = (n, one, many) => `${fmt(n)} ${n === 1 ? one : many || one + "s"}`;
  const fileUrl = (x) => M.g.revision
    ? `${REPO}/blob/${M.g.revision}/${x.file}${x.line ? `#L${x.line}-L${x.endLine}` : ""}`
    : null;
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
        const d = m[3], first = d.length % 3 || 3;
        const groups = [d.slice(0, first)];
        for (let i = first; i < d.length; i += 3) groups.push(d.slice(i, i + 3));
        out.push(el("span", { class: d.length > 18 ? "dg long" : "dg" }, groups.map((x) => el("span", {}, x))));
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
  const SMALL = 24;
  const isBig = () => M.classes.length > SMALL;
  const T = (id) => (M.byId.get(id) ? M.byId.get(id).title : id);
  const headHref = (decl) => `#/n/${enc(short(decl))}`;
  const theoremHref = (decl) => `#/t/${enc(short(decl))}`;
  const nodeHref = (n) => n.natArg == null ? headHref(n.head) : headHref(n.head) + "/" + enc(n.id.slice(n.head.length + 1));
  const nodeLink = (n, text) => (n && n.head ? el("a", { href: nodeHref(n) }, nm(text || n.title)) : el("span", {}, nm(text || (n ? n.title : ""))));
  const theoremsIn = (steps) => [...new Set(steps.filter((s) => s.decl).map((s) => s.decl))];
  const terms = (text) => M.fold(text).split(/\s+/).filter(Boolean);

  function edgeText(e) {
    const L = T(e.lhs), R = T(e.rhs);
    if (e.rel === "le") return `${L} ≤ ${R}`;
    if (e.rel === "lt") return `${L} < ${R}`;
    if (e.rel === "eq") return `${L} = ${R}`;
    if (e.rel === "finite") return M.byId.get(e.lhs)?.kind === "fn" ? `Every value of ${L} is finite` : `${L} is finite`;
    if (e.rel === "mono") return `${L} never decreases as n grows`;
    if (e.rel === "strictMono") return `${L} is strictly increasing in n`;
    const N = e.params[0];
    const range = N > 0 ? `for every n ≥ ${N}` : "for every n";
    if (e.rel === "leFrom") return `${L} ≤ ${R} ${range}`;
    if (e.rel === "leAffine") return `${L} ≤ ${R} with n replaced by ${e.params[1]}·n + ${e.params[2]}, ${range}`;
    return `${L} ? ${R}`;
  }

  const classNames = (C) => C.map((n, i) => [i ? " = " : null, nodeLink(n)]);
  function boundLink(C, D) {
    const b = M.bound(C, D);
    const evidence = b.theorems.length ? b.theorems.map(short).join(", ") : "arithmetic";
    const statement = `${M.name(C)} ${b.relation} ${b.title}`;
    return el("a", { href: b.page, title: `${statement} — ${evidence}`, "aria-label": `Proof of ${statement}` }, b.relation, " ", nm(b.title));
  }
  const boundList = (C, neighbours, none, most = 8) => (neighbours.length
    ? [neighbours.slice(0, most).map((D, i) => [i ? ", " : null, boundLink(C, D)]),
      neighbours.length > most ? el("span", { class: "muted" }, ` and ${fmt(neighbours.length - most)} more`) : null]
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
  function boundConsequences(A, B, direction) {
    const examples = direction.examples.map(({ lo, hi }) =>
      el("a", { href: M.pairHref(lo, hi) }, nm(M.name(lo)), " ≤ ", nm(M.name(hi))));
    return el("div", { class: "consequences" },
      el("p", {}, "If ", nm(M.name(A)), " ≤ ", nm(M.name(B)), ", ",
        el("strong", {}, count(direction.count, "open pair")), direction.count === 1 ? " is settled." : " are settled."),
      examples.length ? el("p", { class: "fine" }, "Including ", examples.flatMap((link, i) => i ? [", ", link] : [link]), ".") : null);
  }
  function taskItem(t) {
    const refinement = t.kind === "refinement";
    return el("li", {}, el("a", { href: t.href },
      el("span", { class: "pair" }, nm(t.edge ? T(t.edge.lhs) : M.name(t.A)), sym(refinement ? "≤" : relSym(t)), nm(t.edge ? T(t.edge.rhs) : M.name(t.B))),
      refinement ? status("proved", "Bound proved") : status(t.kind, t.kind === "claimed" ? "Claimed" : "Not compared"),
      el("span", { class: "go" }, refinement ? "Strict or equal? →" : "Prove it →")),
      t.kind === "open" && Math.max(t.forward.count, t.reverse.count) > 1
        ? el("details", { class: "task-impact" }, el("summary", {}, "Comparisons this proof could settle"),
            boundConsequences(t.A, t.B, t.forward), boundConsequences(t.B, t.A, t.reverse)) : null);
  }
  const taskList = (ts) => el("ul", { class: "rows" }, ts.map(taskItem));
  const questionActions = () => el("div", { class: "actions" },
    el("a", { class: "btn ghost small", href: proposalLinks.questions.list }, "Browse proposed questions"),
    el("a", { class: "btn small", href: proposalLinks.questions.form }, "Propose a question"));
  function pagedTasks(ts, step = 25) {
    const { box, foot } = paged(ts, taskItem, { step, into: el("ul", { class: "rows" }) });
    return [box, foot];
  }

  // Who added a declaration, from credits.json. A person is a GitHub login.
  const creditOf = (decl) => M.credits.decls[decl] || null;
  const credited = () => M.credits.people.length > 0;
  const personHref = (login) => `#/a/${enc(login)}`;
  const personLink = (login) => el("a", { class: "who", href: personHref(login) }, "@" + login);
  const researchPersonLink = (login) => M.byPerson.has(login.toLowerCase()) ? personLink(login)
    : el("a", { href: "https://github.com/" + enc(login) }, "@" + login);
  function lemmaLink(decl) {
    const h = M.lemmaOf.get(decl);
    const url = M.edgeOf.has(decl) ? theoremHref(decl) : h && fileUrl(h);
    return url ? el("a", { href: url }, el("code", {}, short(decl))) : el("code", {}, short(decl));
  }
  function creditedDecl(decl) {
    const c = creditOf(decl);
    return [lemmaLink(decl), c ? [" · ", contributorLinks(c)] : null];
  }
  const researchCreditLink = (r) => el("li", {}, el("a", { href: r.page }, r.label),
    r.status ? " · " + r.status : null, r.contributors.map((login) => [" · ", researchPersonLink(login)]),
    r.agent ? " · " + r.agent + " (agent)" : null, r.authoredBy ? " · Recorded by " + r.authoredBy : null);
  const day = (iso) => new Date(iso).toLocaleDateString("en-GB", { day: "numeric", month: "short", year: "numeric", timeZone: "UTC" });
  const toolOf = (c) => [c.agent, c.model].filter(Boolean).join(" · ");
  const commitLink = (c) => el("a", { href: `${REPO}/commit/${c.commit}`, rel: "noopener" }, el("code", {}, c.commit.slice(0, 7)));
  const creditFacts = (decl, verb) => {
    const c = creditOf(decl);
    if (!c) return null;
    return [
      el("dt", {}, c.role === "recorded" ? "Recorded by" : verb), el("dd", {}, contributorLinks(c)),
      toolOf(c) ? [el("dt", {}, "With"), el("dd", {}, toolOf(c))] : null,
      el("dt", {}, c.checked ? "Submitted" : c.pr ? "Merged" : "Git record"), el("dd", {}, day(c.date), " · ", M.credits.editions[c.commit] ? evidenceLink(c) : commitLink(c)),
      c.recorded ? [el("dt", {}, "Claim recorded by"), el("dd", {}, contributorLinks(c.recorded))] : null];
  };

  const edgeRow = (e) => el("tr", {},
    el("td", { class: "stmt" }, el("a", { href: theoremHref(e.decl) }, nm(edgeText(e)))),
    el("td", {}, status(e.status, e.status === "proved" ? "Proved" : null)),
    el("td", {}, el("a", { href: theoremHref(e.decl) }, el("code", {}, short(e.decl)))),
    credited() ? el("td", {}, creditOf(e.decl) ? contributorLinks(creditOf(e.decl)) : el("span", { class: "muted" }, "—")) : null);
  const derivedRow = (e) => el("tr", {},
    el("td", { class: "stmt" }, nm(edgeText(e))), el("td", {}, status(e.status, e.status === "proved" ? "Proved" : null)),
    el("td", {}, el("a", { href: theoremHref(e.from) }, el("code", {}, short(e.from)))));
  function table(heads, items, row, step = 40) {
    const { box, foot } = paged(items, row, { step, into: el("tbody") });
    return [el("div", { class: "table-wrap" }, el("table", { class: "list" }, el("thead", {}, el("tr", {}, heads.map((h) => el("th", { class: "tag" }, h)))), box)), foot];
  }
  const edgeTable = (edges) => table(["Statement", "Status", "Lean theorem", ...(credited() ? ["By"] : [])], edges, edgeRow);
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
      return el("div", { class: "verdict open" }, big, status("open", "No comparison recorded here"),
        el("p", {}, "No proof and no recorded claim says which one is bigger. The first proof that Lean accepts settles it."),
        el("div", { class: "go" }, el("a", { class: "btn signal", href: M.pairHref(A, B) }, "Prove it →")));
    }
    const steps = M.stepsOf(info), n = theoremsIn(steps).length;
    if (info.state === "claimed") {
      const src = steps.map((s) => s.edge && !s.proved && s.edge.source).find(Boolean);
      return el("div", { class: "verdict claimed" }, big, status("claimed", "Claimed in the literature, not proved here"),
        steps.length > 1 ? chainLine(info.lo[0].id, steps) : null,
        el("p", {}, src ? ["Stated by ", literatureLink(src), ". "] : "", "Lean has not checked it. A proof turns the claim into a theorem."),
        el("div", { class: "go" }, el("a", { class: "btn signal", href: M.pairHref(A, B) }, "Prove it →")));
    }
    return el("div", { class: "verdict" }, big, status("proved", n ? `Proved in Lean, from ${count(n, "theorem")}` : "Proved by arithmetic"),
      steps.length ? chainLine(info.lo[0].id, steps) : null,
      el("div", { class: "go" }, el("a", { class: "btn ghost small", href: M.pairHref(A, B) }, "Read the proof path →")));
  }

  function literatureLink(source) {
    const cite = source.match(/^(.+?)[.]? (https?:\/\/\S+)$/);
    return cite ? el("a", { href: cite[2], rel: "noopener" }, cite[1]) : source;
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

    const graham = M.classOf.get("Googology.graham"), tree = M.classOf.get("Googology.tree 3");
    const googol = M.classOf.get("Googology.googol");
    if (graham && tree && graham !== tree) set(graham, tree);
    else if (googol && graham && googol !== graham) set(googol, graham);
    else if (M.chain.length > 1) set(M.chain[0], M.chain[M.chain.length - 1]);
    else if (M.classes.length > 1) set(M.classes[0], M.classes[1]);

    return el("section", { class: "sheet ink cmp" },
      el("div", { class: "head" }, tag("Comparator"), tag(`${fmt(M.pairCount)} pairs`)),
      el("div", { class: "picks" }, a.node, el("span", { class: "vs" }, "against"), b.node),
      el("div", { class: "quick" },
        M.counts.open + M.counts.claimed > 0 ? quick("Show one awaiting proof here", nextOpen) : null,
        M.chain.length > 1 ? quick(isBig() ? "Show a long proof" : "Show the longest proof", () => { long = long || longest(); if (long) set(long.A, long.B); }) : null,
        quick("Swap", () => set(b.get(), a.get()))),
      out);
  }

  // ---------- the scale ----------

  // The scale is the longest chain of numbers in which every step is a theorem. It is drawn the same
  // way at every size: about a dozen rungs, and between two of them a line that says how many
  // numbers lie in between. Opening that line draws the stretch between the two rungs in the same
  // way, until every rung is drawn. A number off the chain belongs to the smallest stretch that it
  // is proved to lie in, so it comes into view as the stretch around it is opened.

  // A named number counts for more than a value of a function, and more the more is proved about it.
  const worth = (C) => (C[0].head && C[0].natArg == null ? 1000 : 0) + (C[0].head ? M.edgesOfHead(C[0].head).length : 0);
  const spanOf = (F) => { let s = M.spans.get(F); if (!s) M.spans.set(F, (s = M.span(F, false))); return s; };
  const scaleHref = (lo, hi) => (lo <= 0 && hi >= M.chain.length - 1 ? "#/scale" : `#/scale/${enc(M.chain[lo][0].id)}/${enc(M.chain[hi][0].id)}`);
  // The stretch to open for one number: a few rungs on either side of it, or the part where it can still be.
  function scaleHrefFor(C) {
    const m = M.chain.length, p = M.chainPos.get(C);
    if (m < 2) return "#/scale";
    if (p != null) return scaleHref(Math.max(0, p - 7), Math.min(m - 1, p + 7));
    const s = spanOf(C);
    return scaleHref(s.lo == null ? 0 : s.lo, s.hi == null ? m - 1 : s.hi);
  }

  // The rungs drawn for the stretch from lo to hi: all of them while they are few; otherwise both
  // ends, from each of ten parts the number with the most theorems, and whatever a fold would hardly hide.
  function rungsBetween(lo, hi) {
    const { chain } = M, n = hi - lo + 1, shown = [];
    if (n <= 16) { for (let i = lo; i <= hi; i++) shown.push(i); return shown; }
    const picks = new Set([lo, hi]);
    for (let s = 0; s < 10; s++) {
      const a = lo + 1 + Math.floor((s * (n - 2)) / 10), b = lo + 1 + Math.floor(((s + 1) * (n - 2)) / 10);
      let best = -1, most = -1;
      for (let i = a; i < b; i++) { const w = worth(chain[i]); if (w > most) { most = w; best = i; } }
      if (best >= 0) picks.add(best);
    }
    // A fold that would hide one or two numbers is not worth a click: those are drawn.
    const sorted = [...picks].sort((x, y) => x - y);
    for (let k = 1; k < sorted.length; k++) if (sorted[k] - sorted[k - 1] <= 3) for (let i = sorted[k - 1] + 1; i < sorted[k]; i++) picks.add(i);
    return [...picks].sort((x, y) => x - y);
  }

  // `shown` lists the rungs to draw, as positions on the chain; `floats` the numbers off the chain to
  // draw beside them; `inGap[p]` how many more numbers off the chain lie below drawn rung p.
  function ladderView(shown, floats, inGap) {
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

    // Numbers off the chain share a column when their ranges do not overlap. Three columns are drawn.
    const placed = floats
      .map((F) => { const p = spanOf(F), q = M.span(F, true); return { F, p, q, sp: place(p), sq: place(q) }; })
      .sort((x, y) => x.sp.start - y.sp.start || y.sp.end - x.sp.end);
    const lanes = [];
    for (const f of placed) {
      let k = lanes.findIndex((e) => e <= f.sp.start);
      if (k < 0) { k = lanes.length; lanes.push(0); }
      lanes[k] = f.sp.end;
      f.lane = k;
    }
    const drawn = placed.filter((f) => f.lane < 3);
    const cols = Math.min(3, lanes.length);

    const ladder = el("div", { class: "ladder", style: `grid-template-columns: minmax(320px, 1fr) repeat(${cols}, minmax(190px, 230px));` });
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
        const more = inGap ? inGap[p] : 0;
        ladder.append(el("div", { class: "step gap", style: `grid-row:${rungRow(p) + 1}` },
          el("a", { href: scaleHref(d, c), title: `Open the stretch from ${M.name(chain[d])} to ${M.name(C)}` },
            el("span", { class: "what" },
              el("span", {}, el("b", {}, fmt(c - d - 1)), c - d === 2 ? " number in between" : " numbers in between"),
              more ? el("small", {}, `and ${fmt(more)} more with no fixed place`) : null),
            el("i", {}, "Open →"))));
        return;
      }
      const info = M.pairInfo(chain[d], C), steps = M.stepsOf(info), names = theoremsIn(steps);
      ladder.append(el("div", { class: "step", style: `grid-row:${rungRow(p) + 1}` },
        el("a", { href: M.pairHref(chain[d], C), title: `${M.name(chain[d])} ${info.sym} ${M.name(C)}` },
          el("b", {}, info.sym), names.length === 1 && steps.length === 1 ? short(names[0]) : count(steps.length, "step"))));
    });
    ladder.append(el("div", { class: "zone", style: `grid-row:${lastRow}` }, tag("smaller")));

    for (const { F, p, q, sp, sq, lane } of drawn) {
      const boundText = (rung) => `${M.pairInfo(F, chain[rung]).sym} ${M.name(chain[rung])}`;
      const known = [p.lo != null ? boundText(p.lo) : null, p.hi != null ? boundText(p.hi) : null].filter(Boolean);
      const claimed = [];
      if (q.lo !== p.lo && q.lo != null) claimed.push(boundText(q.lo));
      if (q.hi !== p.hi && q.hi != null) claimed.push(boundText(q.hi));
      const href = F[0].head ? nodeHref(F[0]) : null;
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
        drawn.length ? el("span", {}, el("i", { style: "width:0;height:18px;border-top:0;border-left:1.5px solid var(--ink-2)" }), "Where a number can still be, by proof") : null,
        drawn.some((f) => f.q.lo !== f.p.lo || f.q.hi !== f.p.hi) ? el("span", {}, el("i", { class: "c" }), "Where it is if the claims hold") : null),
    ];
  }

  // The stretch of the scale from rung lo to rung hi, with the numbers off the chain that lie in it.
  function scaleView(lo, hi) {
    const { chain, floating } = M, m = chain.length;
    const shown = m ? rungsBetween(lo, hi) : [];
    // The two ends of the scale take the numbers that have no bound on that side.
    const lower = lo === 0 ? -1 : lo, upper = hi === m - 1 ? m : hi;
    const inGap = shown.map(() => 0), inside = [], wide = [];
    for (const F of floating) {
      const s = spanOf(F), a = s.lo == null ? -1 : s.lo, b = s.hi == null ? m : s.hi;
      if (a < lower || b > upper) continue;
      inside.push(F);
      // It goes into the gap between two drawn rungs that holds all of its range, if that gap can be
      // opened. Otherwise it is drawn beside the rungs.
      let p = 0;
      while (p + 1 < shown.length && shown[p + 1] <= a) p++;
      const fits = p + 1 < shown.length && shown[p + 1] - shown[p] > 1 && (b <= shown[p + 1] || (p + 2 === shown.length && b === m));
      if (fits) inGap[p + 1]++; else wide.push(F);
    }
    const beside = wide.length > 6 ? [...wide].sort((x, y) => worth(y) - worth(x)).slice(0, 6) : wide;
    return { shown, inside, nodes: ladderView(shown, beside, inGap), members: [...chain.slice(lo, hi + 1), ...inside] };
  }

  function scaleSection(no) {
    // Prefer a change of family when several named rungs compete for space.
    const named = M.chain.filter(([n]) => n.head && n.natArg == null);
    const limit = 5;
    const family = ([n]) => M.headOf.get(n.head)?.module;
    const transitions = named.filter((C, i) => i === 0 || i === named.length - 1 || family(C) !== family(named[i - 1]));
    const pool = transitions.length >= limit ? transitions : named;
    const landmarks = pool.length <= limit ? pool : Array.from({ length: limit }, (_, i) =>
      pool[Math.round(i * (pool.length - 1) / (limit - 1))]);
    const heading = sec(no, "The scale", landmarks.length > 1 ? "Named numbers in proved order. Each comparison sign opens its proof." : null);
    if (!M.chain.length) return [heading, el("p", { class: "empty" }, "No comparison is proved yet, so there is no scale to draw.")];

    const marks = landmarks.map((C, i) => {
      const item = el("li", {}, nodeLink(C[0]));
      if (i > 0) {
        const A = landmarks[i - 1], { sym } = M.pairInfo(A, C);
        const label = `Proof that ${M.name(A)} ${WORD[sym]} ${M.name(C)}`;
        item.prepend(el("a", { class: "relation", href: M.pairHref(A, C), title: label, "aria-label": label }, sym));
      }
      return item;
    });
    return [heading,
      marks.length ? el("ol", { class: "scale-landmarks", "aria-label": "Selected numbers in proved order" }, marks)
        : el("p", { class: "empty" }, "There are no named numbers on this scale yet."),
      el("a", { class: "more", href: "#/scale" }, `Explore the full scale (${count(M.chain.length, "rung")}) →`)];
  }

  const boundsRow = (F) => {
    const p = spanOf(F), none = (what) => el("span", { class: "muted" }, what);
    return el("tr", {}, el("td", { class: "stmt" }, classNames(F)),
      el("td", {}, p.lo != null ? boundLink(F, M.chain[p.lo]) : none("nothing on the scale")),
      el("td", {}, p.hi != null ? boundLink(F, M.chain[p.hi]) : none("nothing on the scale")));
  };

  function scalePage(aId, bId) {
    const { chain, floating } = M, m = chain.length;
    let lo = 0, hi = Math.max(0, m - 1);
    if (aId || bId) {
      const A = M.classOf.get(aId), B = M.classOf.get(bId);
      const i = A && M.chainPos.get(A), j = B && M.chainPos.get(B);
      if (i == null || j == null || i >= j) return notFound("That stretch of the scale does not exist. The scale changes as theorems are added.");
      lo = i; hi = j;
    }
    const whole = lo === 0 && hi === m - 1, n = hi - lo + 1;
    const v = m ? scaleView(lo, hi) : { nodes: [el("p", { class: "empty" }, "No comparison is proved yet, so there is no scale to draw.")], inside: floating, members: floating, shown: [] };
    const folded = v.shown.length < n;
    const by = Math.ceil(4.5 * (hi - lo));
    const out = scaleHref(Math.max(0, lo - by), Math.min(m - 1, hi + by));

    // The numbers of this stretch that are off the chain, the biggest first.
    const off = [...v.inside].sort((x, y) => y.ix - x.ix);
    const list = el("div");
    const show = (text) => {
      const ts = terms(text);
      const hits = ts.length ? off.filter((F) => { const hay = M.fold(F.map((x) => x.title).join(" ")); return ts.every((t) => hay.includes(t)); }) : off;
      list.replaceChildren(...(hits.length ? table(["Number", "Proved lower bound", "Proved upper bound"], hits, boundsRow, 30) : [el("p", { class: "empty" }, "No number by that name here.")]));
    };
    show("");

    const members = [...v.members].sort((x, y) => y.ix - x.ix);
    const head = whole
      ? pageHead(null, "The scale", [`The longest chain of numbers in which every step is a theorem: ${count(m, "number")}, the biggest at the top.`, folded ? " A line between two rungs opens the stretch in between." : null])
      : pageHead([el("a", { href: "#/scale" }, "Scale"), "A stretch of it"], [nm(M.name(chain[lo])), sym("…"), nm(M.name(chain[hi]))],
          [`${count(n, "number")} of the scale, from ${M.name(chain[lo])} up to ${M.name(chain[hi])}`, v.inside.length ? `, and ${count(v.inside.length, "number")} with no fixed place that ${v.inside.length === 1 ? "is" : "are"} proved to lie between the two.` : "."],
          [out !== "#/scale" ? el("a", { href: out }, "← Zoom out") : null, el("a", { href: "#/scale" }, "The whole scale")]);
    return {
      title: whole ? "The scale · Googology" : `${M.name(chain[lo])} … ${M.name(chain[hi])} · Googology`, nav: "scale",
      nodes: [head, v.nodes,
        members.length > 1 && members.length <= SMALL ? [
          sec("", whole ? "The map of what is known" : "Every pair in this stretch", "Read from the row to the column. A solid cell is a theorem. The dotted ones are open: that is where the work is."),
          matrixView(members)] : null,
        off.length ? [
          sec("", `No fixed place yet (${fmt(off.length)})`, whole
            ? "Each number has a rung it has not been compared with. The table links its closest proved bounds to their proofs."
            : "Each number lies within this stretch. The table links its closest proved bounds to their proofs."),
          off.length > 12 ? el("div", { class: "controls" }, filterField("Filter by name…", show)) : null,
          sheet(null, list)] : null],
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

  // Every pair among a couple of dozen numbers at most, the biggest first.
  function matrixView(list) {
    const read = readout();
    let n = M.counts;
    if (list.length !== M.classes.length) {
      n = { proved: 0, claimed: 0, open: 0 };
      list.forEach((A, i) => { for (let j = 0; j < i; j++) n[M.pairState(A, list[j])]++; });
    }
    return el("div", { class: "matrix-note" },
      el("div", {}, el("div", { class: "matrix-wrap" }, matrixTable(list, list, read.show)),
        el("div", { class: "legend" }, status("proved", `${fmt(n.proved)} proved`), status("claimed", `${fmt(n.claimed)} claimed, not proved`), status("open", `${fmt(n.open)} open`))),
      read.node);
  }

  // ---------- pages ----------

  function homePage() {
    const { g, counts } = M;
    const proved = g.edges.filter((e) => e.status === "proved");
    const claimed = g.edges.filter((e) => e.status !== "proved");
    const claimedTasks = M.declaredClaims, openTasks = M.topOpen(6);
    const pairs = counts.pairs, settled = counts.proved, todo = counts.claimed + counts.open + M.refinements().total;
    const big = isBig();
    let at = 0;
    const no = () => String(++at).padStart(2, "0");
    const featuredClaims = claimedTasks.filter(t => t.A && t.B && t.A !== t.B && t.rel !== "eq" && !M.leq(t.A, t.B, false)).slice(0, 24);
    const openSlot = featuredClaims.map(t => ({ task: t, gain: M.confirmedByBound(t.A, t.B) }))
      .sort((a, b) => b.gain - a.gain)[0]?.task || openTasks[0] || claimedTasks.find(t => t.A && t.B && t.A !== t.B);
    const monthly = proofStandings(M.credits, monthUTC()), hasMonthlyPairs = monthly.some(p => p.pairs);

    const hero = el("section", { class: "hero" },
      el("div", {},
        el("div", { class: "eyebrow" }, tag(`A register of large numbers · Lean ${g.lean || "4"}`)),
        el("h1", {}, "Which number is bigger?", el("em", {}, "Be first to prove it here.")),
        el("p", { class: "lede" }, "Put your name on a comparison of large numbers. Every accepted Lean proof has a public record you can cite, with the bounds it improved and the proofs that use it."),
        cmdLine(`Read ${JOIN} and follow it.`, "Copy for your agent"),
        el("p", { class: "fine" }, "Paste that line into Claude Code, Codex, Cursor or any agent that can run a shell. It picks an open comparison, proves it and prepares the pull request. By hand, the same steps are on the ", el("a", { href: "#/contribute" }, "Contribute"), " page."),
        el("div", { class: "actions" }, el("a", { class: "btn signal", href: "#/open" }, todo > 999 ? "See what is left to prove" : `See the ${count(todo, "comparison")} to prove`), el("a", { class: "btn ghost", href: "#/numbers" }, "Browse the numbers"))),
      openSlot ? firstProofSlot(openSlot) : comparator());

    const cell = (label, value, note) => el("div", {}, tag(label), el("div", { class: "v" }, fmt(value)), el("div", { class: "d" }, note));
    const block = el("section", { class: "block", "aria-label": "The register in figures" },
      cell("Numbers", g.heads.length, "numbers and functions, each a definition in Lean"),
      cell("Theorems", proved.length, "comparisons proved, with no sorry and only the standard axioms"),
      cell("Claims", claimed.length, "stated in the literature, waiting for a proof"),
      el("div", {}, tag("On the scale"), el("div", { class: "v" }, fmt(M.chain.length), el("small", {}, ` of ${fmt(M.classes.length)}`)), el("div", { class: "d" }, "numbers with a fixed place in the longest chain of theorems")),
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
        el("p", { class: "fine", style: "margin-top:12px" }, "Each claim gives the recorded comparison and its source. A Lean proof would settle it."),
        claimedTasks.length > 6 ? el("a", { class: "more", href: "#/open" }, `All ${fmt(claimedTasks.length)} claims →`) : null),
      el("section", { class: "sheet open" }, tag("Pairs with no recorded comparison"),
        openTasks.length ? taskList(openTasks) : el("p", { class: "empty" }, "Every pair has a recorded comparison."),
        counts.open > 6 ? el("a", { class: "more", href: "#/open" }, `All ${fmt(counts.open)} open pairs →`) : null));

    // The numbers waiting for a definition, and the latest theorems with who proved them.
    const wantedLine = M.wanted.length ? el("section", { class: "sheet", style: "margin-top:20px" }, tag("Numbers waiting for a definition"),
      el("p", {}, `${count(M.wanted.length, "number")} that the literature names ${M.wanted.length === 1 ? "has" : "have"} no definition in Lean yet. Defining one puts it on the site and opens its comparisons.`),
      el("div", { class: "chips", style: "margin:12px 0 0" }, M.wanted.slice(0, 8).map((w) => el("a", { href: "#/open/wanted" }, nm(w.title))),
        M.wanted.length > 8 ? el("a", { href: "#/open/wanted" }, `${fmt(M.wanted.length - 8)} more →`) : null)) : null;
    const latest = M.latest.slice(0, 6);
    const latestSheet = latest.length ? el("section", { class: "sheet" }, tag("Latest theorems"),
      el("ul", { class: "rows by" }, latest.map(({ e, c }) => el("li", {}, el("a", { href: theoremHref(e.decl) },
        el("span", { class: "pair" }, nm(edgeText(e))),
        el("span", { class: "who" }, authorsOf(c).map(login => "@" + login).join(", ")),
        el("span", { class: "when" }, day(c.date)))))),
      el("a", { class: "more", href: "#/people" }, credited() && M.credits.people.length > 1 ? `All ${fmt(M.credits.people.length)} people →` : "Who has contributed →")) : null;

    const featured = g.heads.length > 12 ? [...g.heads].sort((x, y) => M.edgesOfHead(y.decl).length - M.edgesOfHead(x.decl).length).slice(0, 12) : g.heads;

    const how = el("div", { class: "cols three" },
      sheet("How it goes", el("ol", { class: "steps" },
        el("li", {}, el("strong", {}, "Pick."), " Open a comparison. Its page has the exact Lean statement and what is already known about both numbers."),
        el("li", {}, el("strong", {}, "Prove."), " Write the theorem, tag it ", el("code", {}, "@[googol_edge]"), " and run ", el("code", {}, "./scripts/check.sh"), " until it passes."),
        el("li", {}, el("strong", {}, "Send."), " One pull request with that one theorem. When it is merged, every page redraws from the new graph."))),
      sheet("What you can add",
        el("p", {}, el("strong", {}, "A proof"), " of an open comparison, a recorded claim or a ", el("a", { href: "#/open/refinements" }, "sharper bound"), "."),
        el("p", {}, el("a", { href: proposalLinks.questions.form }, "A research question"), " that another contributor can take up."),
        el("p", {}, el("strong", {}, "A number"), ": a definition in Lean. Its docstring is the text of its page.", M.wanted.length ? [" ", el("a", { href: "#/open/wanted" }, `${fmt(M.wanted.length)} are waiting`), "."] : null),
        el("p", {}, el("strong", {}, "A claim"), ": a comparison from a paper or a wiki, with its source, for someone to prove."),
        el("p", {}, el("strong", {}, "Better text"), ": history, dates and sources, by editing a docstring.")),
      sheet("Why you can trust it",
        el("p", {}, "A proof checker decides what counts, not a person. It runs on every pull request. A proof with ", el("code", {}, "sorry"), " or an extra axiom is never shown as proved."),
        el("p", {}, "You do not have to take this site's word for it: clone the library and run the same check."),
        el("a", { class: "more", href: "#/contribute" }, "How to contribute and verify →")));

    return {
      title: "Googology: large numbers, compared by proof",
      nodes: [hero,
        el("div", { class: "cols credit-front" },
          sheet(hasMonthlyPairs ? "Pairs settled this month · UTC" : "Pairs settled · all time", standingsTable(hasMonthlyPairs ? monthly : proofStandings(M.credits, null), "pairs", 3),
            el("a", { class: "more", href: "#/people" }, "Full leaderboard and all-time records →")),
          latestSheet || sheet("First proofs", el("p", {}, "The first credited proof will appear here."))),
        M.research.length ? [sec(no(), "Beyond the current scale", "These research projects build the definitions, finiteness proofs and comparisons needed to bring much larger numbers into the register."),
          el("div", {class:"chips"}, M.research.filter(p => p.stages.some(s => !s.complete)).slice(0,6).map(p => el("a",{href:researchHref(p.name)},nm(p.title))),
            el("a",{href:"#/open/research"},"All research projects →"))] : null,
        block, openSlot ? [sec(no(), "Compare two numbers"), comparator()] : null,
        scaleSection(no()),
        big ? null : [
          sec(no(), "The map of what is known", "Every pair of numbers, read from the row to the column. A solid cell is a theorem. The dotted ones are open: that is where the work is."),
          matrixView([...M.classes].reverse())],
        sec(no(), "Where to start", counts.open > 6 ? "Each line is one theorem that nobody has proved here yet. Expand a pair to see which other comparisons each direction would settle." : "Each line is one theorem that nobody has proved here yet."),
        start, wantedLine,
        sec(no(), "The numbers", featured.length < g.heads.length
          ? `Each one is a definition in Lean with a page of its own: what it is, where it comes from, and everything proved about it. These are the ${fmt(featured.length)} with the most theorems.`
          : "Each one is a definition in Lean with a page of its own: what it is, where it comes from, and everything proved about it."),
        el("div", { class: "grid" }, featured.map(numberCard)),
        featured.length < g.heads.length ? el("a", { class: "more", href: "#/numbers" }, `All ${fmt(g.heads.length)} numbers →`) : null,
        sec(no(), "Take part", "Everything on this site comes from one Lean library. You change the site by changing the library."),
        how],
    };
  }

  const pageHead = (crumbs, h1, lede, meta) => el("header", { class: "page-head" },
    crumbs ? el("div", { class: "crumbs tag" }, crumbs.map((c, i) => [i ? el("span", { class: "sep" }, "/") : null, c])) : null,
    el("h1", {}, h1), lede ? el("p", { class: "lede" }, lede) : null, meta ? el("div", { class: "meta" }, meta) : null);

  // A choice from a list that may be long.
  function selectField(label, options, onPick, value) {
    const sel = el("select", { "aria-label": label }, options.map((o, i) => el("option", { value: String(i) }, o.label)));
    const at = options.findIndex((o) => o.value === value);
    if (at >= 0) sel.options[at].selected = true;
    sel.addEventListener("change", () => onPick(options[sel.value]));
    return el("label", { class: "sel" }, el("span", { class: "tag" }, label), sel);
  }

  // Where a number stands: its rung, or the rungs it is proved to lie between.
  function placeOf(h) {
    const muted = (text) => el("span", { class: "muted" }, text);
    if (h.kind === "fn") { const n = M.valuesOfHead(h.decl).length; return muted(n ? `${count(n, "value")} in the graph` : "No value compared yet"); }
    const C = M.classOf.get(h.decl), m = M.chain.length;
    if (!C) return muted("Not compared yet");
    const p = M.chainPos.get(C);
    if (p != null) return el("a", { href: scaleHrefFor(C) }, `Rung ${fmt(m - p)} of ${fmt(m)}`);
    const s = spanOf(C), lo = s.lo != null && M.chain[s.lo], hi = s.hi != null && M.chain[s.hi];
    if (!lo && !hi) return status("open", "No bound proved yet");
    return el("span", {}, lo ? boundLink(C, lo) : null, lo && hi ? ", " : null, hi ? boundLink(C, hi) : null);
  }
  const onScale = (h) => { const C = h.kind !== "fn" && M.classOf.get(h.decl); return C ? M.chainPos.has(C) : null; };

  const numberRow = (h) => {
    const { proved, open } = M.headInfo(h.decl);
    return el("tr", {},
      el("td", { class: "stmt" }, el("a", { href: headHref(h.decl) }, nm(h.title)), h.kind === "fn" ? el("span", { class: "tag kind" }, "Function") : null,
        h.doc ? el("div", { class: "blurb" }, doc(firstSentence(h.doc))) : null),
      el("td", { class: "place" }, placeOf(h)),
      el("td", { class: "fig" }, proved ? fmt(proved) : el("span", { class: "muted" }, "0")),
      el("td", { class: "fig" }, open ? status("open", fmt(open)) : el("span", { class: "muted" }, "0")));
  };

  // The register of numbers. It is a table, in order of size, that can be cut down by name, by
  // family, by kind and by place; a family is one file of the library.
  function numbersPage(key) {
    const hs = M.g.heads, fams = M.families;
    const fam = key ? fams.find((f) => f.key === key) : null;
    if (key && !fam) return notFound(`There is no family called “${key}”.`);
    const hay = new Map();
    const text = (h) => {
      if (!hay.has(h)) {
        const values = h.kind === "fn" ? M.valuesOfHead(h.decl).map((n) => n.title).join(" ") : "";
        hay.set(h, M.fold(`${h.title} ${h.decl} ${plain(h.doc)} ${values}`));
      }
      return hay.get(h);
    };
    const size = (h) => { const C = h.kind !== "fn" && M.classOf.get(h.decl); return C ? C.ix : -1; };
    const state = { q: "", kind: null, place: null, family: fam ? fam.module : null, sort: "big" };
    const out = el("div");
    const draw = () => {
      const ts = terms(state.q);
      let list = hs.filter((h) => (!state.kind || h.kind === state.kind) && (!state.family || h.module === state.family)
        && (state.place == null || onScale(h) === state.place) && ts.every((t) => text(h).includes(t)));
      if (state.sort === "big") list = [...list].sort((x, y) => size(y) - size(x));
      else if (state.sort === "small") list = [...list].sort((x, y) => (size(x) < 0) - (size(y) < 0) || size(x) - size(y));
      else if (state.sort === "theorems") list = [...list].sort((x, y) => M.edgesOfHead(y.decl).length - M.edgesOfHead(x.decl).length);
      else if (state.sort === "open") list = [...list].sort((x, y) => M.headInfo(y.decl).open - M.headInfo(x.decl).open);
      else if (state.sort === "name") list = [...list].sort((x, y) => x.title.localeCompare(y.title, "en", { numeric: true }));
      if (!list.length) return out.replaceChildren(el("p", { class: "empty" }, "No number matches. If one is missing, you can add it."));
      out.replaceChildren(el("p", { class: "fine tally" }, list.length === hs.length ? `All ${count(hs.length, "definition")}` : `${fmt(list.length)} of ${count(hs.length, "definition")}`),
        ...table(["Number", "Where it stands", "Theorems", "Open"], list, numberRow, 50));
    };
    draw();
    const set = (name) => (o) => { state[name] = o.value; draw(); };
    const mine = (f) => hs.filter((h) => h.module === f.module).length;
    return {
      title: fam ? `${fam.title} · Googology` : "Numbers · Googology", nav: "numbers",
      nodes: [
        fam
          ? pageHead([el("a", { href: "#/numbers" }, "Numbers"), "Family"], nm(fam.title), fam.about ? doc(plain(fam.about)) : `The numbers defined in ${fam.file}.`,
              [el("a", { href: fileUrl(fam), rel: "noopener" }, el("code", {}, fam.file))])
          : pageHead(null, "Numbers", [`${count(hs.length, "definition")} in Lean so far: single numbers, and functions that give a number for each n. To add one, see `, el("a", { href: "#/contribute" }, "Contribute"), "."]),
        !fam && fams.length > 1 && fams.length <= 12 ? el("div", { class: "chips" }, tag("Families"), fams.map((f) => el("a", { href: `#/numbers/${enc(f.key)}` }, nm(f.title), el("span", {}, fmt(mine(f))))) ) : null,
        el("div", { class: "controls" },
          hs.length > 12 ? filterField("Filter by name or description…", (v) => { state.q = v; draw(); }) : null,
          choice("Kind", [{ label: "All", value: null }, { label: "Numbers", value: "num" }, { label: "Functions", value: "fn" }], set("kind")),
          M.floating.length ? choice("Place", [{ label: "Any place", value: null }, { label: "On the scale", value: true }, { label: "No fixed place", value: false }], set("place")) : null,
          !fam && fams.length > 12 ? selectField("Family", [{ label: "Every family", value: null }, ...fams.map((f) => ({ label: `${f.title} (${mine(f)})`, value: f.module }))], set("family"), null) : null,
          selectField("Order", [{ label: "Biggest first", value: "big" }, { label: "Smallest first", value: "small" }, { label: "Most theorems", value: "theorems" }, { label: "Most open", value: "open" }, { label: "A to Z", value: "name" }, { label: "As in the library", value: null }], set("sort"), "big")),
        sheet(null, out)],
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
    const more = (n, what) => (n > 0 ? el("li", { class: "skip" }, el("div", {}, sym("⋮"), el("span", { class: "nm" }, count(n, "more " + what)))) : null);
    const go = picker("Compare with another number", (D) => { if (D !== C) navigate(href(M.pairHref(C, D))); }, "Compare with any number…");
    return [
      el("ul", { class: "versus" }, more(k.above - Math.min(8, above.length), "upper bound"), above.slice(0, 8).reverse().map(line), me, below.slice(0, 8).map(line), more(k.below - Math.min(8, below.length), "lower bound")),
      el("div", { class: "meta-row" }, status("proved", count(k.above, "upper bound")), status("proved", count(k.below, "lower bound")), k.unsettled ? status("open", `${fmt(k.unsettled)} not settled`) : null),
      go.node,
    ];
  }

  // The source comparison is an editorial reading; its result belongs to the recorded fingerprint.
  function sourceReviewPanel(decl) {
    const item = M.sourceReviews.get(decl);
    if (!item) return null;
    const { status: state, source, conventions, review } = item;
    const labels = {
      planned: "Planned definition · conventions to check",
      pending: "Definition registered · source comparison pending",
      checked: "Definition matches the cited source",
      mismatch: "Discrepancy with the cited source",
      stale: "Definition changed · compare it with the source again",
      missing: "Previously reviewed definition is no longer registered",
    };
    const people = review ? [
      ...review.contributors.map(researchPersonLink),
      ...(review.agent ? [review.agent + " (agent)"] : []),
    ] : [];
    return sheet("Source comparison",
      el("p", {}, el("strong", {}, labels[state])),
      source ? el("p", {}, source.url ? el("a", { href: source.url, rel: "noopener" }, source.title) : source.title,
        source.locator ? " · " + source.locator : null) : null,
      conventions.length ? el("ul", {}, conventions.map((c) => el("li", {}, c))) : null,
      review ? [el("p", {}, ["stale", "missing"].includes(state) ? `Earlier assessment (${review.outcome}): ` : null, review.note),
        el("p", { class: "fine" }, people.map((p, i) => [i ? ", " : null, p]), " · ", review.date, " · ",
          el("a", { href: review.evidence, rel: "noopener" }, "Review evidence"))] : null);
  }

  function valuePage(key, argument) {
    const h = M.headShort.get(key);
    const n = h && M.byId.get(h.decl + " " + argument);
    if (h?.kind !== "fn" || n?.natArg == null) return notFound("This function value has no entry in the graph.");
    const C = M.classOf.get(n.id);
    const edges = M.edgesOfHead(h.decl).filter((e) => e.lhs === n.id || e.rhs === n.id);
    const finite = M.finiteOf(n.id);
    return {
      title: n.title + " · Googology", nav: "numbers",
      nodes: [
        pageHead([el("a", { href: "#/numbers" }, "Numbers"), el("a", { href: headHref(h.decl) }, nm(h.title))], nm(n.title),
          doc(firstSentence(h.doc))),
        sheet("Definition", el("p", {}, "The value of ", el("a", { href: headHref(h.decl) }, nm(h.title)), " at ", nm(argument), "."),
          el("code", { class: "exact-value" }, leanExpr(n)),
          finite ? el("p", {}, el("a", { href: theoremHref(finite.decl) }, status(finite.status,
            finite.status === "proved" ? "Proved finite in Lean" : "Finiteness stated in the literature"))) : null),
        numberPapers(key, argument),
        edges.length ? sheet("Theorems and claims about this value", edgeTable(edges)) : null,
        sheet("Compare with other numbers", versusList(C)),
      ],
    };
  }

  function numberPage(key) {
    const h = M.headShort.get(key);
    if (!h) return notFound(`There is no number called “${key}” in the register.`);
    const edges = M.edgesOfHead(h.decl);
    const finite = M.finiteOf(h.decl);
    const { proved, open } = M.headInfo(h.decl);
    const tasks = open ? M.tasksOfHead(h.decl, 4) : [];
    const isFn = h.kind === "fn";
    const C = M.classOf.get(h.decl);

    const main = [];
    main.push(sheet("About", el("div", { class: "prose" }, h.doc ? prose(h.doc) : el("p", { class: "muted" }, "Nobody has written a description yet. It goes in the docstring of the definition."))));
    main.push(sheet("Definition", codeBlock(withoutDoc(h.code), { caption: `${h.file}:${h.line}`, href: fileUrl(h) })));
    main.push(numberPapers(key), sourceReviewPanel(h.decl));

    if (!isFn && C) {
      main.push(sheet(isBig() ? `${h.title} and its closest neighbours` : `${h.title} against every other number`, versusList(C),
        el("p", { class: "fine", style: "margin-top:12px" }, isBig()
          ? "Each line links a proved bound to its proof. Read the sign from this number: “≤” means it is at most the number on that line."
          : "Read each line from this number: “<” means it is the smaller one. Every line opens the proof, or the task of proving it.")));
    } else if (isFn) {
      const values = M.valuesOfHead(h.decl);
      main.push(sheet(`Values that appear in the graph (${fmt(values.length)})`, values.length ? table(["Value", "Proved lower bound", "Proved upper bound"], values, (n) => {
        const D = M.classOf.get(n.id);
        const same = D.filter((x) => x.id !== n.id);
        return el("tr", {},
          el("td", { class: "stmt" }, nodeLink(n), same.length ? el("span", { class: "muted" }, " = ", same.map((x, i) => [i ? " = " : null, nodeLink(x)])) : null),
          el("td", {}, boundList(D, M.nearestBelow(D), "nothing yet", 4)),
          el("td", {}, boundList(D, M.nearestAbove(D), "nothing yet", 4)));
      }, 30) : el("p", { class: "empty" }, "No value of this function appears in a comparison yet.")));
    }
    main.push(sheet(`Theorems that mention it (${fmt(edges.length)})`, edges.length ? edgeTable(edges) : el("p", { class: "empty" }, "No theorem about it yet.")));

    const side = [];
    const research = M.research.find((p) => p.name === key);
    if (research) side.push(sheet("Research plan", el("a", { href: researchHref(research.name) }, "See contributions, dependencies and evidence →")));
    if (open) side.push(el("section", { class: "sheet open" }, tag("Put your agent on this number"),
      el("p", {}, `${count(open, "comparison")} with it ${open === 1 ? "is" : "are"} still open. Hand your agent this line:`),
      cmdLine(`Read ${JOIN} and prove an open comparison about ${short(h.decl)}.`),
      el("div", { style: "margin-top:14px" }, taskList(tasks)),
      open > tasks.length ? el("a", { class: "more", href: C && !isFn ? `#/open/with/${enc(h.decl)}` : "#/open" }, C && !isFn ? `All ${fmt(open)} of them →` : "All open comparisons →") : null));
    side.push(sheet("Details", el("dl", { class: "facts" },
      el("dt", {}, "Lean name"), el("dd", {}, el("code", {}, h.decl)),
      el("dt", {}, "Kind"), el("dd", {}, isFn ? "Function ℕ → ℕ∞" : "Number in ℕ∞"),
      el("dt", {}, isFn ? "Finite at every input" : "Finiteness"),
      el("dd", {}, finite ? el("a", { href: theoremHref(finite.decl) }, finite.status === "proved" ? "Proved in Lean" : "Claim with a source") : "No finiteness theorem registered"),
      creditFacts(h.decl, "Defined by"),
      el("dt", {}, "Source"), el("dd", {}, el("a", { href: fileUrl(h), rel: "noopener" }, `${h.file}:${h.line}`)),
      M.familyOf.has(h.module) ? [el("dt", {}, "Family"), el("dd", {}, el("a", { href: `#/numbers/${enc(M.familyOf.get(h.module).key)}` }, nm(M.familyOf.get(h.module).title)))] : null,
      !isFn ? [el("dt", {}, "Place"), el("dd", {}, placeOf(h))] : null,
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

  // What is left to prove. The open pairs grow with the square of the numbers, so they are not the
  // unit of work in a large register: the claims are, and the numbers that have no fixed place on
  // the scale. The pairs are ranked, and those of one number can be listed.
  const NEEDS = {
    library: ["Ready to define", "The library already has the notation it takes."],
    notation: ["New notation", "It takes a notation or a recursive definition that the library does not have yet."],
    theory: ["Needs a theorem", "The function may be defined in ℕ∞ before its finiteness is proved."],
    semantics: ["Needs a formal model", "It takes a formal model of machines or of a language."],
  };
  const researchHref = (name) => "#/research/" + enc(name);
  const stageLabel = { ready: "Ready", waiting: "Waiting", reviewed: "Reviewed", implemented: "Included in definition", defined: "Defined", proved: "Proved", claimed: "Claimed" };

  function researchSection() {
    if (!M.research.length) return null;
    return [el("div", { id: "open-research" }, sec("", "Research projects", "Each project has a source, contributions you can take separately, and links to completed work.")),
      sheet(null, table(["Project", "Completed", "Available contributions"], M.research, (p) => el("tr", {},
        el("td", {}, el("a", { href: researchHref(p.name) }, nm(p.title))),
        el("td", {}, `${p.stages.filter((s) => s.complete).length} / ${p.stages.length}`),
        el("td", {}, p.stages.filter((s) => !s.waitingFor.length && !s.complete).map((s) => s.title).join(", ") || "—"))))];
  }

  function handoffSummary(project) {
    return sheet("Research handoffs",
      project.handoffs.length ? el("ul", { class: "plain" }, project.handoffs.map((n) => el("li", {},
        el("a", { href: n.page }, n.title), " · ", researchHandoffs.labels[n.outcome]))) : el("p", {}, "No handoff recorded yet."),
      el("a", { class: "more", href: project.handoffIssue }, "Share findings in a GitHub issue →"));
  }

  function handoffPage(id) {
    const project = M.research.find((p) => p.handoffs.some((n) => n.id === id));
    if (!project) return notFound("There is no research handoff with that identifier.");
    const n = project.handoffs.find((note) => note.id === id);
    const stage = project.stages.find((s) => s.id === n.stage);
    const link = (r) => el("a", { href: r.url, rel: "noopener" }, r.label);
    const credits = n.contributors.map(researchPersonLink);
    return { title: n.title + " · Googology", nav: "open", nodes: [
      pageHead([el("a", { href: researchHref(project.name) }, nm(project.title)), stage.title], n.title, n.scope),
      sheet(researchHandoffs.labels[n.outcome], el("p", {}, n.finding),
        el("p", { class: "fine" }, "Recorded by ", n.authoredBy, " · ", n.date, credits.length ? [" · Contributors ", credits.map((c, i) => [i ? ", " : null, c])] : null)),
      sheet("Method and evidence", el("p", {}, n.method),
        n.searchScope ? el("p", {}, el("strong", {}, "Search scope. "), n.searchScope) : null,
        n.witness ? el("p", {}, el("strong", {}, "Witness. "), n.witness) : null,
        el("ul", {}, [n.origin, ...n.evidence, ...(n.verification ? [n.verification] : [])].map((r) => el("li", {}, link(r))))),
      n.usedBy?.length ? sheet("Used in registered proofs", el("ul", {}, n.usedBy.map((d) => el("li", {},
        el("a", { href: theoremHref(d) }, el("code", {}, d)))))) : null,
      sheet("Next lemma at the time of this handoff", el("p", {}, n.nextLemma),
        el("p", {}, el("a", { href: researchHref(project.name) }, "Current research stages and proof status")),
        el("a", { class: "more", href: researchHandoffs.issueUrl(project.name, n.stage) }, "Report a follow-up on GitHub →")),
    ] };
  }

  function researchPage(key) {
    const p = M.research.find((project) => project.name === key);
    if (!p) return notFound("There is no such research plan.");
    const titleOf = (id) => p.stages.find((stage) => stage.id === id).title;
    return { title: `${p.title} research plan · Googology`, nav: "open", nodes: [
      pageHead([el("a", { href: "#/open/research" }, "Research projects")], nm(p.title), null),
      sourceReviewPanel("Googology." + key),
      handoffSummary(p),
      ...p.stages.map((s) => sheet(s.title, el("p", {}, s.contribution),
        el("p", { class: "fine" }, el("strong", {}, stageLabel[s.status]), s.after.length ? " · Depends on " + s.after.map(titleOf).join(", ") : null,
          s.evidence ? [" · ", el("a", { href: s.evidence.href }, s.evidence.label)] : null),
        !s.complete && !s.waitingFor.length ? cmdLine(`Read ${JOIN} and contribute the "${s.title}" stage of ${p.title}. See https://googology.org/${researchHref(p.name)}.`) : null)),
    ] };
  }

  // The numbers that have no definition yet, from wanted.json.
  function wantedSection() {
    const all = M.wanted;
    const out = el("div");
    const row = (w) => el("tr", {},
      el("td", { class: "stmt" }, w.research ? el("a", { href: researchHref(w.name) }, nm(w.title)) : nm(w.title), w.kind === "fn" ? el("span", { class: "tag kind" }, "Function") : null, el("div", { class: "blurb full" }, doc(w.about))),
      el("td", {}, el("span", { class: "st " + (w.needs === "library" ? "proved" : "claimed"), title: (NEEDS[w.needs] || [])[1] }, (NEEDS[w.needs] || [w.needs])[0])),
      el("td", {}, el("code", {}, w.name)),
      el("td", {}, w.url ? el("a", { href: w.url, rel: "noopener" }, w.source) : w.source));
    const draw = (list) => out.replaceChildren(...table(["Number", "What it takes", "Lean name", "Source"], list, row, 30));
    const kinds = [{ label: `All (${fmt(all.length)})`, list: all }, ...Object.keys(NEEDS).map((k) => ({ label: NEEDS[k][0], list: all.filter((w) => w.needs === k) })).filter((k) => k.list.length)];
    draw(all);
    return [
      el("div", { id: "open-wanted" }, sec("", `Numbers waiting for a definition (${fmt(all.length)})`, "A reviewer checks each proposed definition against the passage that names the number or function.")),
      all.length ? el("div", { class: "sheet open", style: "margin-bottom:20px" }, tag("With an agent"),
        el("p", {}, "Name the number you want, or let the agent take one that is ready to define."),
        cmdLine(`Read ${JOIN} and define one of the wanted numbers.`)) : null,
      kinds.length > 2 ? el("div", { class: "controls" }, choice("What it takes", kinds, (k) => draw(k.list))) : null,
      all.length ? sheet(null, out) : null,
      sheet("Suggest a definition", el("p", {}, "For a number or function missing from the list, identify the original passage, the definition it gives and a first comparison worth checking."),
        el("div", { class: "actions" }, el("a", { class: "btn small", href: proposalLinks.definitions.form }, "Propose a number or function")),
        cmdLine(definitionPrompt, "Copy for your agent"))];
  }

  // The functions that no theorem compares. One such theorem settles a pair of numbers at every
  // argument, so these come before single pairs in what a proof is worth.
  const fnSkeleton = (f, g) => `@[googol_edge]\ntheorem ${short(f.decl)}_le_${short(g.decl)} : Fn.LeFrom 0 ${short(f.decl)} ${short(g.decl)} := by\n  sorry`;
  const growthSkeleton = (f) => `@[googol_edge]\ntheorem ${short(f.decl)}_strictMono : StrictMono ${short(f.decl)} := by\n  sorry`;
  function functionSection() {
    const F = M.fnTasks();
    if (F.functions < 2 && !F.growth.length) return null;
    const fnLink = (h) => el("a", { href: headHref(h.decl) }, nm(h.title));
    const values = (h) => M.valuesOfHead(h.decl).length;
    const row = (t) => {
      const brief = M.briefs.functions(t.f, t.g);
      return el("tr", {},
        el("td", { class: "stmt" }, fnLink(t.f), " and ", fnLink(t.g)),
        el("td", {}, t.state === "claimed" ? status("claimed", "Claimed") : status("open", "Open")),
        el("td", {}, `${fmt(values(t.f))} and ${fmt(values(t.g))}`),
        el("td", {}, copyButton(fnSkeleton(t.f, t.g), "Copy the statement"),
          brief.examples.length || brief.lemmas.length ? el("details", {}, el("summary", {}, "Proof brief"), briefContents(brief)) : null));
    };
    const growRow = (h) => el("tr", {}, el("td", { class: "stmt" }, fnLink(h)), el("td", {}, el("code", {}, `StrictMono ${short(h.decl)}`)), el("td", {}, copyButton(growthSkeleton(h), "Copy the statement")));
    const left = F.open + F.claimed;
    return [
      el("div", { id: "open-functions" }, sec("", `Function comparisons awaiting proof (${fmt(left)})`, left
        ? `A theorem that one function stays below another settles a pair of numbers at every argument at once. ${F.compared ? `${count(F.compared, "pair")} of ${fmt(F.pairs)} ${F.compared === 1 ? "is" : "are"} proved. ` : ""}Which one is below, and from which argument on, is part of the task: the statement to copy has a direction and a threshold to correct, and Fn.LeAffine allows a shift of the argument.${left > F.list.length ? ` Listed are the ${fmt(F.list.length)} with the most values in the register.` : ""}`
        : "Every pair of functions is compared by a proof.")),
      left ? sheet(null, table(["Functions", "State", "Values in the register", "To prove"], F.list, row, 20)) : null,
      F.growth.length ? [el("p", { class: "fine" }, `${count(F.growth.length, "function")} ${F.growth.length === 1 ? "is" : "are"} not proved to be increasing. Without that, a comparison at one argument says nothing about the next.`),
        sheet(null, table(["Function", "To prove", ""], F.growth, growRow, 20))] : null];
  }

  function openPage(withId) {
    const { counts, declaredClaims: claimedTasks, floating } = M;
    const refinements = M.refinements();
    const top = M.topOpen(300);
    const ranked = counts.open > top.length;
    const one = el("div");
    const showOne = (C) => {
      const { total: n, tasks } = M.openWith(C, 200);
      const mine = claimedTasks.filter((t) => t.A === C || t.B === C);
      const weak = M.refinements(C);
      const listed = [...mine, ...weak.tasks, ...tasks];
      one.replaceChildren(
        sec("", `Tasks for ${M.name(C)} (${fmt(n + mine.length + weak.total)})`, n + mine.length + weak.total > listed.length ? `Showing ${fmt(listed.length)} tasks.` : null),
        listed.length ? sheet(null, pagedTasks(listed)) : el("p", { class: "empty" }, "Every pair with this number is settled."));
    };
    const pick = picker("The open comparisons of one number", showOne, "The open comparisons of one number…");
    const C0 = withId && M.classOf.get(withId);
    if (C0) { pick.set(C0); showOne(C0); }

    // A number with no fixed place, with the comparison that would narrow its place the most.
    const loose = floating.length > 1 ? [...floating].sort((x, y) => worth(y) - worth(x)) : floating;
    const looseRow = (F) => {
      const p = spanOf(F), t = M.openWith(F, 1).tasks[0], none = (what) => el("span", { class: "muted" }, what);
      return el("tr", {}, el("td", { class: "stmt" }, classNames(F)),
        el("td", {}, p.lo != null ? boundLink(F, M.chain[p.lo]) : none("nothing yet")),
        el("td", {}, p.hi != null ? boundLink(F, M.chain[p.hi]) : none("nothing yet")),
        el("td", {}, t ? el("a", { class: "go", href: t.href }, "against ", nm(M.name(t.A === F ? t.B : t.A)), " →") : none("nothing open")));
    };
    const figure = (n, label, href) => el("a", { href }, el("b", {}, fmt(n)), el("span", {}, label));
    const fnLeft = M.fnTasks().open + M.fnTasks().claimed;
    return {
      title: "Open comparisons · Googology", nav: "open",
      nodes: [
        pageHead(null, "Open comparisons", "Choose a comparison to prove, sharpen an existing bound, or ask a research question. The counts describe what this Lean library has established."),
        el("nav", { class: "figures", "aria-label": "What is open" },
          figure(claimedTasks.length, claimedTasks.length === 1 ? "claim waiting for a proof" : "claims waiting for a proof", "#/open/claims"),
          figure(floating.length, floating.length === 1 ? "number with no fixed place" : "numbers with no fixed place", "#/open/places"),
          figure(counts.open, counts.open === 1 ? "pair with no recorded comparison" : "pairs with no recorded comparison", "#/open/pairs"),
          figure(refinements.total, refinements.total === 1 ? "bound to sharpen" : "bounds to sharpen", "#/open/refinements"),
          fnLeft ? figure(fnLeft, fnLeft === 1 ? "function comparison awaiting proof" : "function comparisons awaiting proof", "#/open/functions") : null,
          M.research.length ? figure(M.research.length, "research projects", "#/open/research") : null,
          M.wanted.length ? figure(M.wanted.length, M.wanted.length === 1 ? "number waiting for a definition" : "numbers waiting for a definition", "#/open/wanted") : null),
        el("div", { class: "sheet open", style: "margin-bottom:8px" }, tag("With an agent"),
          el("p", {}, "This line is enough to start. The agent picks one of the comparisons below, proves it and prepares the pull request."),
          cmdLine(`Read ${JOIN} and follow it.`)),
        questionActions(),
        M.briefs.worked().map((w) => el("p", { class: "fine" }, "Worked comparison: ",
          el("a", { href: w.page }, nm(T(w.lhs)), " and ", nm(T(w.rhs))), ".")),
        C0 ? one : null,
        el("div", { id: "open-claims" }, sec("", `Claims waiting for a proof (${fmt(claimedTasks.length)})`, counts.claimed > claimedTasks.length
          ? `These comparisons have sources and await Lean proofs. Together these claims would settle ${count(counts.claimed, "pair")}.`
          : "These comparisons have sources and await Lean proofs.")),
        claimedTasks.length ? sheet(null, pagedTasks(claimedTasks)) : el("p", { class: "empty" }, "Every recorded claim has a proof."),
        el("div", { id: "open-refinements" }, sec("", `Bounds to sharpen (${fmt(refinements.total)})`,
          "Each pair has a proof of ≤. Determine whether the inequality is strict or the two numbers are equal.")),
        refinements.total > refinements.tasks.length ? el("p", { class: "fine" }, `Showing ${fmt(refinements.tasks.length)} bounds.`) : null,
        refinements.total ? sheet(null, pagedTasks(refinements.tasks)) : el("p", { class: "empty" }, "Every proved numerical bound already has a strict comparison or an equality."),
        el("div", { id: "open-places" }, sec("", `Numbers with no fixed place (${fmt(floating.length)})`, "These numbers have not been compared with every rung. Each row links the closest proved bounds and a comparison to work on.")),
        loose.length ? sheet(null, table(["Number", "Proved lower bound", "Proved upper bound", "Compare next"], loose, looseRow, 20)) : el("p", { class: "empty" }, "Every number has its place on the scale."),
        el("div", { id: "open-pairs" }, sec("", `Pairs with no recorded comparison (${fmt(counts.open)})`, ranked
          ? `Showing ${fmt(top.length)} candidates, ranked by the smaller of the two gains. Expand a pair to see what follows from each possible bound.`
          : "Expand a pair to see what follows from each possible bound. Each count includes the pair itself.")),
        ranked && !C0 ? [el("div", { class: "controls" }, pick.node), one] : null,
        top.length ? sheet(null, pagedTasks(top)) : el("p", { class: "empty" }, "Every pair has a recorded comparison."),
        functionSection(),
        wantedSection(), researchSection()],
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

  function briefContents(brief) {
    const comparison = (s) => el("a", { href: s.page }, nm(T(s.lhs)), " " + s.relation + " ", nm(T(s.rhs)));
    const theorem = (d) => el("a", { href: theoremHref(d) }, el("code", {}, short(d)));
    return [
      brief.routes?.length ? el("ul", { class: "plain" }, brief.routes.map((r) =>
        el("li", {}, "Via ", nodeLink(M.byId.get(r.via)), r.conclusion.status === "proved" ? ", the proof gives " : ", the proposed route would give ",
          comparison(r.conclusion), ".", el("ul", {}, r.steps.map((s) =>
          el("li", {}, s.status === "proved" ? "Proved: " : "Would suffice: ", comparison(s))))))) : null,
      brief.examples?.length ? el("p", {}, "Proved for these inputs: ", brief.examples.flatMap((s, i) => [i ? ", " : null, comparison(s)]),
        ". A function comparison also needs a proof for every input above its threshold.") : null,
      brief.relatedTheorems?.length ? el("p", { class: "fine" }, "Nearby theorems: ",
        brief.relatedTheorems.flatMap((d, i) => [i ? ", " : null, theorem(d)])) : null,
      brief.lemmas.length ? el("details", {}, el("summary", {}, "Lean lemmas used in these proofs"),
        el("ul", { class: "plain" }, brief.lemmas.map((h) => el("li", {},
          el(h.source ? "a" : "span", { href: h.source, rel: "noopener" }, el("code", {}, short(h.decl))),
          el("div", { class: "fine" }, el("code", {}, h.type)),
          el("div", { class: "fine" }, "Used by ", h.usedBy.flatMap((d, i) => [i ? ", " : null, theorem(d)])))))) : null,
    ];
  }

  function pairPage(aId, bId) {
    const A = M.classOf.get(aId), B = M.classOf.get(bId);
    if (!A || !B || A === B) return notFound("There is no such pair of numbers in the register.");
    const info = M.pairInfo(A, B);
    const a = A[0], b = B[0];
    const title = `${M.name(A)} ${info.sym} ${M.name(B)}`;
    const h1 = [nm(M.name(A)), sym(info.sym, info.state === "open" ? "open" : ""), nm(M.name(B))];
    const brief = M.briefs.pair(A, B);
    const briefPanel = brief.routes.length || brief.lemmas.length || brief.relatedTheorems.length
      ? sheet(info.state === "proved" ? "How to reuse this proof" : "Proof brief", briefContents(brief)) : null;
    const numbers = sheet("The two numbers", el("dl", { class: "facts" },
      el("dt", {}, "First"), el("dd", {}, classNames(A)),
      el("dt", {}, "Second"), el("dd", {}, classNames(B))));

    if (info.state === "proved") {
      const steps = M.stepsOf(info), used = theoremsIn(steps);
      const goals = info.strict ? null : refinementGoals(info.lo[0], info.hi[0]);
      return {
        title: `${title} · Googology`, nav: "scale",
        nodes: [
          pageHead([el("a", { href: "#/scale" }, "Scale"), "Proved"], h1, null, [status("proved", used.length ? `Proved in Lean, from ${count(used.length, "theorem")}` : "Proved by arithmetic")]),
          el("div", { class: "banner" }, el("strong", {}, "Checked by Lean. "), "Each step below is a theorem that compiles from the definitions with no ", el("code", {}, "sorry"), " and only the standard axioms. Together they give the comparison."),
          el("div", { class: "detail" },
            el("div", { class: "col" },
              sheet(`Proof path: ${count(steps.length, "step")}`, pathList(info.lo[0].id, steps)),
              goals ? sheet("Strict or equal?",
                el("p", {}, "The bound is proved. Which stronger statement holds?"),
                cmdLine(goals.strict, "Copy strict goal"),
                cmdLine(goals.equality, "Copy equality goal"),
                cmdLine(`Read ${JOIN} and refine this proved bound. Determine which holds and prove it: ${goals.strict} or ${goals.equality}.`, "Copy for your agent"),
                el("a", { class: "more", href: "#/open/refinements" }, "All bounds to sharpen →")) : null,
              briefPanel,
              sheet("Further contributions", steps.length > 1 ? el("p", {}, "This is the shortest proof path in the library. A direct theorem can shorten it.") : null,
                el("a", { class: "more", href: "#/contribute" }, "How to contribute →"))),
            el("div", { class: "col side" }, numbers,
              sheet("Theorems used", used.length ? el("ul", { class: "plain" }, used.map((d) => el("li", {}, creditedDecl(d)))) : el("p", { class: "muted" }, "None: both are numerals."))))],
      };
    }

    // An open pair is a task.
    const t = M.task(A, B);
    const claim = t && t.claims[0];
    const [lo, hi] = info.lo ? [info.lo[0], info.hi[0]] : [a, b];
    const isClaim = info.state === "claimed";
    const relation = isClaim ? t.rel : "lt";
    const stmt = `${leanExpr(lo)} ${relation === "lt" ? "<" : relation === "le" ? "≤" : "="} ${leanExpr(hi)}`;
    const skeleton = `@[googol_edge]\ntheorem ${leanName(lo)}_${relation}_${leanName(hi)} : ${stmt} := by\n  sorry`;
    const known = (C) => el("dl", { class: "facts" },
      el("dt", {}, "Upper bounds"), el("dd", {}, boundList(C, M.nearestAbove(C), "nothing proved yet")),
      el("dt", {}, "It is"), el("dd", {}, el("strong", {}, classNames(C))),
      el("dt", {}, "Lower bounds"), el("dd", {}, boundList(C, M.nearestBelow(C), "nothing proved yet")));
    const steps = isClaim ? M.stepsOf(info) : [];

    const main = [];
    main.push(isClaim
      ? sheet("The exact statement to prove", claim ? codeBlock(withoutDoc(claim.code), { caption: `${claim.file}:${claim.line}`, href: fileUrl(claim) }) : codeBlock(skeleton),
          claim ? el("p", { class: "fine" }, "The statement is already in the library, with ", el("code", {}, "sorry"), " where the proof goes. Replace the ", el("code", {}, "sorry"), " and move the theorem to ", el("code", {}, "Googology/Catalog"), ".")
            : el("p", { class: "fine" }, "This follows from recorded claims, so no statement for it exists yet. Add the theorem above."))
      : sheet("The statement to prove, in one direction or the other", codeBlock(skeleton),
          el("p", { class: "fine" }, "Nobody has recorded which one is bigger. If it turns out the other way round, prove ", el("code", {}, `${leanExpr(hi)} < ${leanExpr(lo)}`), " instead. A theorem with ", el("code", {}, "≤"), " or ", el("code", {}, "="), " settles the pair as well.")));
    if (briefPanel) main.push(briefPanel);
    if (!isClaim) main.push(sheet("Comparisons this proof could settle",
      boundConsequences(A, B, t.forward), boundConsequences(B, A, t.reverse),
      el("p", { class: "fine" }, "Each count includes this pair and uses only proved results. An equality gives both groups.")));
    if (steps.length > 1) main.push(sheet("How it follows if the claims hold", pathList(info.lo[0].id, steps)));
    main.push(el("div", { class: "cols" }, sheet(`Known about ${M.name(A)}`, known(A)), sheet(`Known about ${M.name(B)}`, known(B))));
    main.push(sheet("How to send it", el("ol", { class: "steps" },
      el("li", {}, "Clone the repository and run ", el("code", {}, "./scripts/check.sh"), " once to see it pass."),
      el("li", {}, "Add the theorem to a file under ", el("code", {}, "Googology/Catalog"), ". Lemmas go next to it or under ", el("code", {}, "Googology/Notation"), "."),
      el("li", {}, "Run ", el("code", {}, "./scripts/check.sh"), " again. It must accept the proof: no ", el("code", {}, "sorry"), ", standard axioms only."),
      el("li", {}, "Open a pull request with this one comparison."))));

    const side = [
      firstProofSlot(t, false),
      el("section", { class: "sheet open" }, tag("Put your agent on it"),
        el("p", {}, "Hand your agent this line. The file it points to explains the setup, the rules and how to send the proof."),
        cmdLine(isClaim && claim ? `Read ${JOIN} and prove ${short(claim.decl)}.` : `Read ${JOIN} and determine the comparison between ${leanExpr(lo)} and ${leanExpr(hi)}. Prove the direction that holds.`)),
      sheet("Details", el("dl", { class: "facts" },
        el("dt", {}, "Status"), el("dd", {}, isClaim ? status("claimed") : status("open", "Open, not compared")),
        isClaim ? [el("dt", {}, "Source"), el("dd", {}, claim && claim.source ? literatureLink(claim.source) : "follows from other claims")] : null,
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
    const isNumericClaim = e.status === "claimed" && ["lt", "le", "eq"].includes(e.rel);
    const main = [];
    main.push(...proofEvidence(e));
    if (e.doc) main.push(sheet("In words", el("div", { class: "prose" }, prose(e.doc))));
    main.push(sheet(isProved ? "Statement and proof" : "Statement, with no proof yet", codeBlock(withoutDoc(e.code), { caption: `${e.file}:${e.line}`, href: fileUrl(e) })));
    if (isProved) {
      const support = M.credits.proofs[e.decl] || {};
      const records = (ids) => (ids || []).map((id) => M.researchCredits.get(id)).filter(Boolean);
      const sources = records(support.sourceReviews), handoffs = records(support.handoffs);
      if (e.lemmas?.length) main.push(sheet("Lemmas used in the proof",
        el("ul", { class: "plain" }, e.lemmas.map((d) => el("li", {}, creditedDecl(d))))));
      if (sources.length) main.push(sheet("Source reviews of the definitions", el("ul", { class: "plain" }, sources.map(researchCreditLink))));
      if (handoffs.length) main.push(sheet("Research acknowledged by this proof", el("ul", { class: "plain" }, handoffs.map(researchCreditLink))));
    }
    if (isNumericClaim) {
      const brief = M.briefs.pair(A, B, e.rel);
      if (brief.routes.length || brief.relatedTheorems.length || brief.lemmas.length)
        main.push(sheet("Proof brief for this claim", briefContents(brief)));
    }
    if (derived.length) {
      const { box, foot } = paged(derived, (d) => el("li", {}, nm(edgeText(d))), { step: 30, into: el("ul", { class: "plain" }) });
      main.push(sheet(`What follows from it (${fmt(derived.length)})`, box, foot));
    }
    const side = [
      sheet("Details", el("dl", { class: "facts" },
        el("dt", {}, "Status"), el("dd", {}, status(e.status)),
        el("dt", {}, "Lean name"), el("dd", {}, el("code", {}, e.decl)),
        creditFacts(e.decl, "Proved by"),
        el("dt", {}, "Source file"), el("dd", {}, el("a", { href: fileUrl(e), rel: "noopener" }, `${e.file}:${e.line}`)),
        el("dt", {}, "Axioms"), el("dd", {}, e.axioms.length ? e.axioms.map((a, i) => [i ? ", " : null, el("code", {}, a)]) : "none"),
        e.source ? [el("dt", {}, "Stated by"), el("dd", {}, literatureLink(e.source))] : null,
        el("dt", {}, "About"), el("dd", {}, ends.map((n, i) => [i ? ", " : null, nodeLink(n)])))),
    ];
    return {
      title: `${edgeText(e)} · Googology`, nav: "theorems",
      nodes: [
        pageHead([el("a", { href: "#/theorems" }, "Theorems"), short(e.decl)], nm(edgeText(e)), null,
          [status(e.status), isProved && creditOf(e.decl) ? el("span", { class: "by" }, "First formal proof here by ", contributorLinks(creditOf(e.decl)), toolOf(creditOf(e.decl)) ? ` with ${toolOf(creditOf(e.decl))}` : "", `, ${day(creditOf(e.decl).date)}`) : null]),
        isProved
          ? el("div", { class: "banner" }, el("strong", {}, "Checked by Lean. "), "The proof below compiles from the definitions with no ", el("code", {}, "sorry"), " and only the standard axioms.")
          : el("div", { class: "banner claimed" }, el("strong", {}, "Not proved here. "), "This is a statement from the literature, kept with its source. ", isNumericClaim && A !== B ? el("a", { href: M.pairHref(A, B) }, "Compare these numbers →") : null),
        el("div", { class: "detail" }, el("div", { class: "col" }, main), el("div", { class: "col side" }, side))],
    };
  }

  function personPage(login) {
    const p = M.credits.people.find((x) => x.login.toLowerCase() === String(login).toLowerCase());
    if (!p) return notFound(`Nobody called “${login}” has a recorded contribution here yet.`);
    const mine = M.byPerson.get(p.login.toLowerCase());
    const parts = [p.theorems ? count(p.theorems, "theorem") + " proved" : null, p.numbers ? count(p.numbers, "number") + " defined" : null, p.claims ? count(p.claims, "claim") + " recorded" : null,
      p.lemmas ? count(p.lemmas, "supporting lemma") : null, p.reviews ? count(p.reviews, "source review") : null,
      p.handoffs ? count(p.handoffs, "research handoff") : null].filter(Boolean);
    const said = parts.length > 1 ? parts.slice(0, -1).join(", ") + " and " + parts[parts.length - 1] : parts[0] || "nothing yet";
    const url = new URL(href(personHref(p.login)), origin).href;
    const post = `My contributions to Googology include ${said}. ${url}`;
    const tools = [...new Set([...mine.theorems, ...mine.numbers, ...mine.lemmas].map((x) => toolOf(creditOf(x.decl) || {})).filter(Boolean))];
    return {
      title: `@${p.login} · Googology`, nav: "people",
      nodes: [
        pageHead([el("a", { href: "#/people" }, "People"), "Contributor"], "@" + p.login, `${said[0].toUpperCase()}${said.slice(1)}${p.first ? `, since ${day(p.first)}` : ""}.`,
          [el("a", { href: `https://github.com/${enc(p.login)}`, rel: "noopener" }, "GitHub profile"), tools.length ? el("span", { class: "by" }, "With " + tools.slice(0, 3).join(", ")) : null]),
        el("div", { class: "detail" },
          el("div", { class: "col" },
            profileImpact(p.login),
            mine.theorems.length ? sheet(`Theorems proved (${fmt(mine.theorems.length)})`, edgeTable(mine.theorems)) : null,
            mine.lemmas.length ? sheet("Supporting lemmas", el("ul", { class: "plain" }, mine.lemmas.map((h) => el("li", {}, lemmaLink(h.decl))))) : null,
            mine.records.length ? sheet("Source reviews and research handoffs", el("ul", { class: "plain" }, mine.records.map(researchCreditLink))) : null,
            mine.numbers.length ? sheet(`Numbers defined (${fmt(mine.numbers.length)})`, table(["Number", "Where it stands", "Theorems", "Open"], mine.numbers, numberRow, 30)) : null,
            mine.claims.length ? sheet(`Claims recorded (${fmt(mine.claims.length)})`, edgeTable(mine.claims)) : null),
          el("div", { class: "col side" },
            sheet("Share", el("p", {}, post), el("div", { class: "actions", style: "margin-top:12px" }, Object.assign(copyButton(post, "Copy"), { className: "btn small" }),
              el("a", { class: "btn ghost small", href: `https://x.com/intent/post?text=${encodeURIComponent(post)}`, rel: "noopener" }, "Post on X"))),
            sheet("Verify it", el("p", {}, "These counts use the Git history and the contributors listed in research records. Rebuild them with ", el("code", {}, "node scripts/credits.mjs"), "."))))],
    };
  }

  function contributePage() {
    const c = (x) => el("code", {}, x);
    return {
      title: "Contribute · Googology", nav: "contribute",
      nodes: [
        pageHead(null, "Contribute", "Send a Lean proof or definition in a pull request. Use a GitHub issue to propose a question for another contributor or a new number to define."),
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
          sheet("A research question", el("h3", {}, "Give someone a question to work on."),
            el("p", {}, "State the question, link what is already known, and explain what an answer would help establish. A proof or counterexample can follow in a linked pull request."),
            questionActions(),
            cmdLine(`Read ${JOIN} and draft a research question with the known results and what an answer would establish.`, "Copy for your agent")),
          sheet("A proof", el("h3", {}, "Settle an open comparison."),
            el("p", {}, "Take one from ", el("a", { href: "#/open" }, "Open comparisons"), ". Write the theorem, tag it, and put it in a file under ", c("Googology/Catalog"), "."),
            codeBlock("@[googol_edge]\ntheorem googol_lt_googolplex : googol < googolplex :=\n  Nat.cast_lt.mpr (lt_ten_pow_self (10 ^ 100))")),
          sheet("A number", el("h3", {}, "Define it, and say where it comes from."),
            el("p", {}, "Choose a ", el("a", { href: "#/open/wanted" }, "wanted definition"), " or ", el("a", { href: proposalLinks.definitions.form }, "propose a number or function"), ". A proposal gives the original passage, the exact definition and a first comparison to investigate."),
            codeBlock("/-- `10 ^ 100`: a one followed by a hundred zeros. ... -/\n@[googol_node \"Googol\"]\nnoncomputable def googol : Num := ((10 ^ 100 : ℕ) : ℕ∞)"),
            cmdLine(definitionPrompt, "Copy for your agent")),
          sheet("A claim", el("h3", {}, "Record what a source says."),
            el("p", {}, "A comparison stated in a paper or a wiki, and not proved here, goes under ", c("Googology/Claims"), " with ", c("sorry"), " and its source. It is shown as a claim, never as proved, and it becomes a task for the next person."),
            codeBlock("@[googol_edge \"Wikipedia, “Steinhaus–Moser notation”\"]\ntheorem moser_lt_graham : moser < graham := sorry")),
          sheet("Better text", el("h3", {}, "Fix or extend a page."),
            el("p", {}, "The description of each number is the docstring of its definition. Correct a date, add the history, cite the original paper: edit the docstring and send it."))),

        sec("02", "Who decides", "There are infinitely many large numbers, and most of them are not worth a page. So a comparison and a number are judged differently."),
        el("div", { class: "cols two" },
          sheet("A comparison", el("h3", {}, "The machine decides."),
            el("p", {}, "A proof about numbers that are already in the register is correct or it is not, and the checker says which. Nobody's opinion is needed. It only has to make something known that was not: settle a pair that was open or only claimed, sharpen ", c("≤"), " to ", c("<"), " or ", c("="), ", compare two functions, or prove that a function increases.")),
          sheet("A number", el("h3", {}, "A person decides."),
            el("p", {}, "Whether a number deserves a place is not something Lean can say. A number is first put on the ", el("a", { href: "#/open/wanted" }, "list of wanted numbers"), ", and then defined; a person reads the definition against its source. A pull request that defines a number which is not on the list is not accepted."))),
        sheet("What gets a number on the list", el("ul", { class: "plain" },
          el("li", {}, el("strong", {}, "Someone else named it. "), "It has a name and a definition in a source that the proposer did not write: a paper, a book, or an article of a long-standing reference work that cites one."),
          el("li", {}, el("strong", {}, "The definition is definite. "), "Where the source leaves a choice open, the entry says which reading is meant. A number whose definition was found not to make sense is left out."),
          el("li", {}, el("strong", {}, "It is not a variant of one that is there. "), "Not a registered number plus one, and not a registered function at another argument. The values of a function need no definition: one enters the register when a theorem mentions it, and a person looks at that too."),
          el("li", {}, el("strong", {}, "Check existing proposals. "), el("a", { href: proposalLinks.definitions.list }, "Numbers and functions under discussion"), " are listed on GitHub."))),
        el("p", { class: "fine", style: "margin-top:14px" }, "Every pull request gets a verdict in the summary of its check: proof only, needs a person, or not accepted as it is. ", c("./scripts/verdict.sh"), " gives the same verdict before you send it."),

        sec("03", "What counts", "Lean decides whether a proof counts. A person looks only at what Lean cannot judge: whether a number belongs here, and whether its definition says what its source says."),
        sheet(null, el("ul", { class: "plain" },
          el("li", {}, el("strong", {}, "The statement has a fixed shape. "), c("a ≤ b"), ", ", c("a < b"), " or ", c("a = b"), " between numbers; ", c("Fn.LeFrom N f g"), " or ", c("Fn.LeAffine N a b f g"), " between functions; ", c("Monotone f"), ", ", c("StrictMono f"), ", ", c("a ≠ ⊤"), " or ", c("Fn.AllFinite f"), ". Anything else is rejected when it is registered, so the graph stays machine-readable."),
          el("li", {}, el("strong", {}, "The proof is complete. "), "No ", c("sorry"), ", and no axioms beyond ", c("propext"), ", ", c("Classical.choice"), " and ", c("Quot.sound"), ". That rules out ", c("native_decide"), "."),
          el("li", {}, el("strong", {}, "A claim names its source. "), "A statement without a proof and without a source is refused."),
          el("li", {}, el("strong", {}, "Nothing contradicts. "), "If the edges ever imply that a number is smaller than itself, the check fails."),
          el("li", {}, el("strong", {}, "Definitions stay as they are. "), "The graph carries a fingerprint of what every definition and statement means. A definition changed under a statement that reads the same is found, and goes to a person."),
          el("li", {}, el("strong", {}, "One command checks all of it. "), c("./scripts/check.sh"), " builds the library and applies these rules. Run it before you send anything. The same script runs on every pull request, and its result is public on the pull request."))),

        sec("04", "Verify it yourself", "You do not have to trust this site. The definitions, the proofs and the checker are in the repository, and the pages are drawn from the file the checker writes."),
        codeBlock(`git clone ${REPO}\ncd googology\nlake exe cache get\n./scripts/check.sh        # rebuilds every proof and applies the rules\n./scripts/build-site.sh   # writes site/graph.json, the data behind these pages`, { lang: "shell" }),

        sec("05", "Credit", "Each theorem links its first formal proof here, its contributors and dated evidence. Published mathematical work has its own source record. You can copy a citation and verify the signed edition."),
        el("a", { class: "btn ghost", href: "#/people" }, "See the proof leaderboard")],
    };
  }

  function notFound(message) {
    return { status: 404, title: "Not found · Googology", nodes: [pageHead(null, "Not here", message), el("a", { class: "btn", href: "#/" }, "Back to the start")] };
  }

  // ---------- search ----------

  function setupSearch() {
    const dlg = document.getElementById("search"), input = dlg.querySelector("input"), ul = dlg.querySelector("ul");
    const fold = M.fold;
    // The index is made when the search is first opened. It holds the numbers, the theorems, the
    // claims and the open pairs worth the most; the open pairs of one number are on its own page.
    let items = null;
    const byName = new Map();
    const index = () => {
      items = [];
      for (const h of M.g.heads) items.push({ type: h.kind === "fn" ? "Function" : "Number", title: h.title, sub: short(h.decl), href: headHref(h.decl), hay: fold(`${h.title} ${h.decl} ${plain(h.doc)}`) });
      for (const n of M.nums) {
        if (n.natArg != null) items.push({ type: "Number", title: n.title, sub: short(n.head), href: nodeHref(n), hay: fold(n.title + " " + n.id) });
      }
      for (const item of items) byName.set(fold(item.title), item);
      for (const paper of M.papers) items.push({ type: "Paper", title: paper.title, sub: paper.authors + " · " + paper.year,
        href: "#/papers/" + paper.id, hay: fold([paper.title, paper.authors, paper.year, paper.venue, ...paper.passages.map((p) => p.at)].join(" ")) });
      for (const p of M.credits.people) items.push({ type: "Person", title: "@" + p.login, sub: count(p.theorems + p.numbers + p.claims + (p.lemmas || 0) + (p.reviews || 0) + (p.handoffs || 0), "contribution"), href: personHref(p.login), hay: fold(p.login) });
      for (const p of M.research) for (const n of p.handoffs) items.push({ type: "Handoff", title: n.title, sub: p.title, href: n.page, hay: fold(p.title + " " + n.title + " " + n.finding) });
      for (const p of M.research) items.push({ type: "Research", title: p.title, sub: "research plan", href: researchHref(p.name), hay: fold(p.title + " research " + p.name) });
      for (const w of M.wanted) items.push({ type: "Wanted", title: w.title, sub: "no definition yet", href: "#/open/wanted", hay: fold(`${w.title} ${w.name} ${w.about}`) });
      for (const f of M.families) items.push({ type: "Family", title: f.title, sub: f.key, href: `#/numbers/${enc(f.key)}`, hay: fold(`${f.title} ${f.module} ${plain(f.about)}`) });
      for (const t of [...M.claimedTasks, ...M.topOpen(200)]) { const title = `${M.name(t.A)} ${relSym(t)} ${M.name(t.B)}`; items.push({ type: "Open", title, sub: t.kind === "claimed" ? "claimed" : "not compared", href: t.href, hay: fold(title + " open vs") }); }
      for (const e of M.g.edges) items.push({ type: e.status === "proved" ? "Theorem" : "Claim", title: edgeText(e), sub: short(e.decl), href: theoremHref(e.decl), hay: fold(`${edgeText(e)} ${e.decl} ${plain(e.doc)}`) });
    };
    let shown = [], at = 0;
    const draw = () => {
      const ts = terms(input.value);
      const exact = byName.get(fold(input.value.trim()));
      shown = exact ? [exact] : [];
      for (const x of items) {
        if (x !== exact && ts.every((t) => x.hay.includes(t))) shown.push(x);
        if (shown.length === 12) break;
      }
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
      else if (ev.key === "Enter" && shown[at]) { ev.preventDefault(); navigate(href(shown[at].href)); dlg.close(); }
    });
    ul.addEventListener("click", (ev) => { if (ev.target.closest("a")) dlg.close(); });
    dlg.addEventListener("click", (ev) => { if (ev.target === dlg) dlg.close(); });
    document.getElementById("search-open").addEventListener("click", open);
    document.addEventListener("keydown", (ev) => {
      const typing = /^(INPUT|TEXTAREA|SELECT)$/.test((ev.target && ev.target.tagName) || "");
      if ((ev.key === "/" && !typing && !ev.metaKey && !ev.ctrlKey) || ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === "k")) { ev.preventDefault(); open(); }
    });
  }

  function pageView(path) {
    const [page, a, b] = path.replace(/^#?\/?/, "").replace(/\/$/, "").split("/").map((x) => { try { return decodeURIComponent(x); } catch { return x; } });
    let view;
    if (!page) view = homePage();
    else if (page === "numbers") view = numbersPage(a);
    else if (page === "papers" && !b) view = papersPage(a);
    else if (page === "n" && a) view = b ? valuePage(a, b) : numberPage(a);
    else if (page === "research" && a) view = researchPage(a);
    else if (page === "handoff" && a) view = handoffPage(a);
    else if (page === "scale" || page === "map" || page === "ladder") view = page === "scale" ? scalePage(a, b) : scalePage();
    else if (page === "open" && a === "with" && b) view = openPage(b);
    else if (page === "open" && !b && ["claims", "places", "pairs", "refinements", "functions", "wanted", "research"].includes(a)) view = { ...openPage(), anchor: "open-" + a };
    else if (page === "people") view = leaderboardPage();
    else if (page === "credit" && a) view = contributionPage(a);
    else if (page === "a" && a) view = personPage(a);
    else if ((page === "pair" || page === "open") && a && b) view = pairPage(a, b);
    else if (page === "open") view = openPage();
    else if (page === "theorems") view = theoremsPage();
    else if (page === "t" && a) view = theoremPage(a);
    else if (page === "contribute") view = contributePage();
    else view = notFound("That page does not exist.");
    return view;
  }

  const { contributorLinks, evidenceLink, firstProofSlot, profileImpact,
    standingsTable, leaderboardPage, contributionPage, proofEvidence } = createCreditPages({
    M, T, el, nm, sym, tag, sheet, sec, pageHead, selectField, choice, table, paged,
    fmt, count, day, relSym, edgeText, fileUrl, headHref, theoremHref, personLink,
    creditOf, commitLink, toolOf, copyButton, notFound,
  });
  const { numberPapers, papersPage } = createPaperPages({ M, el, nm, pageHead, sheet, notFound });
  return { pageView, setupSearch };
}
