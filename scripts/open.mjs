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

const out = {
  about: "Comparisons of large numbers that no Lean proof settles yet. Read https://googology.org/join.txt for how to prove one.",
  counts: { numbers: M.classes.length, pairs: M.counts.pairs, proved: M.counts.proved, claimed: M.counts.claimed, open: M.counts.open },
  claims,
  open,
  openListed: open.length,
};
writeFileSync(join(site, "open.json"), JSON.stringify(out, null, 1) + "\n");
console.log(`Wrote site/open.json: ${claims.length} claims, ${open.length} of ${M.counts.open} open pairs.`);
