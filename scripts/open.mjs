// Writes site/open.json from site/graph.json: the comparisons that no proof settles yet, as tasks
// that an agent can take without reading the whole graph. Run by scripts/build-site.sh.
//
// The claims come first, each with the Lean statement that is already in the library. Then the
// pairs nobody has compared, the ones whose proof would settle the most other pairs first; the
// file holds the first few hundred of them, and "counts" says how many there are in all.
import { readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const site = join(dirname(fileURLToPath(import.meta.url)), "..", "site");
const { buildModel } = createRequire(import.meta.url)(join(site, "model.js"));
const M = buildModel(JSON.parse(readFileSync(join(site, "graph.json"), "utf8")));

const LIMIT = 300;
const SITE = "https://googology.org/";
const short = (decl) => decl.replace(/^Googology\./, "");
const lean = (n) => (n.lit != null ? `(${n.title} : ℕ∞)` : n.natArg != null ? `${short(n.head)} ${n.natArg}` : short(n.head));
const name = (n) => (n.lit != null ? n.title : n.natArg != null ? `${short(n.head)}_${n.natArg}` : short(n.head));
const side = (C) => ({ id: C[0].id, title: C[0].title, lean: lean(C[0]), equalTo: C.slice(1).map((n) => n.title) });
const titles = (Cs) => Cs.slice(0, 5).map((C) => C[0].title);

const claims = M.claimedTasks.map((t) => {
  const e = t.claims[0];
  return {
    theorem: e.decl, statement: `${M.name(t.A)} ${t.rel === "lt" ? "<" : t.rel === "eq" ? "=" : "≤"} ${M.name(t.B)}`,
    source: e.source, file: e.file, line: e.line, code: e.code, page: SITE + t.href,
  };
});

const open = M.topOpen(LIMIT).map((t) => {
  const [a, b] = [t.A[0], t.B[0]];
  return {
    a: side(t.A), b: side(t.B),
    // The direction is not known. Prove this, or the same with the two sides exchanged.
    skeleton: `@[googol_edge]\ntheorem ${name(a)}_lt_${name(b)} : ${lean(a)} < ${lean(b)} := by\n  sorry`,
    known: {
      [a.title]: { biggerThan: titles(M.nearestBelow(t.A)), smallerThan: titles(M.nearestAbove(t.A)) },
      [b.title]: { biggerThan: titles(M.nearestBelow(t.B)), smallerThan: titles(M.nearestAbove(t.B)) },
    },
    page: SITE + t.href,
  };
});

// Functions that no theorem compares, the ones with the most values in the register first, and
// functions that are not proved to be increasing. A comparison of two functions settles a pair of
// numbers at every argument.
const F = M.fnTasks();
const fn = (h) => ({ decl: h.decl, title: h.title, lean: short(h.decl), page: `${SITE}#/n/${encodeURIComponent(short(h.decl))}` });
const functions = {
  counts: { functions: F.functions, pairs: F.pairs, proved: F.compared, claimed: F.claimed, open: F.open },
  // Which one is below, and from which argument on, is not known. Correct the direction and the
  // threshold, or use Fn.LeAffine N a b f g when the comparison needs a shift of the argument.
  open: F.list.map((t) => ({
    f: fn(t.f), g: fn(t.g), state: t.state,
    skeleton: `@[googol_edge]\ntheorem ${short(t.f.decl)}_le_${short(t.g.decl)} : Fn.LeFrom 0 ${short(t.f.decl)} ${short(t.g.decl)} := by\n  sorry`,
  })),
  notProvedIncreasing: F.growth.map((h) => ({ ...fn(h), skeleton: `@[googol_edge]\ntheorem ${short(h.decl)}_strictMono : StrictMono ${short(h.decl)} := by\n  sorry` })),
};

// Numbers that the literature names and the library does not define yet: site/wanted.json, less
// the ones that have a definition by now.
const defined = new Set(M.g.heads.map((h) => short(h.decl)));
const listed = JSON.parse(readFileSync(join(site, "wanted.json"), "utf8")).wanted;
const stale = listed.filter((w) => defined.has(w.name));
if (stale.length) console.log(`site/wanted.json still lists numbers that are defined now: ${stale.map((w) => w.name).join(", ")}. They are not shown any more; a maintainer can remove them.`);
const wanted = listed.filter((w) => !defined.has(w.name));

const out = {
  about: "What is left to do on https://googology.org: comparisons of large numbers and of functions that no Lean proof settles yet, and numbers that have no Lean definition yet. Read https://googology.org/join.txt for how to do one. A proof about numbers that are already in the register is judged by the checker alone. A new number is read by a person, and only the numbers under \"wanted\" are accepted.",
  counts: { numbers: M.classes.length, pairs: M.counts.pairs, proved: M.counts.proved, claimed: M.counts.claimed, open: M.counts.open, wanted: wanted.length },
  claims,
  open,
  openListed: open.length,
  functions,
  wanted,
};
writeFileSync(join(site, "open.json"), JSON.stringify(out, null, 1) + "\n");
console.log(`Wrote site/open.json: ${claims.length} claims, ${open.length} of ${M.counts.open} open pairs, ${F.open + F.claimed} pairs of functions, ${wanted.length} numbers to define.`);
