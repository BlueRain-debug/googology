// Writes site/open.json from site/graph.json: the comparisons that no proof settles yet, as tasks
// that an agent can take without reading the whole graph. Run by scripts/build-site.sh.
//
// The claims come first, each with the Lean statement that is already in the library. Then the
// open pairs, with the comparisons that each possible direction settles. The file holds a
// shortlist of at most a few hundred tasks; "counts" says how many there are in all.
import { readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const site = join(dirname(fileURLToPath(import.meta.url)), "..", "site");
const { buildModel } = createRequire(import.meta.url)(join(site, "model.js"));
const M = buildModel(JSON.parse(readFileSync(join(site, "graph.json"), "utf8")));

const LIMIT = 300;
const SITE = "https://googology.org/";
const { proofBriefs } = createRequire(import.meta.url)(join(site, "briefs.js"));
const briefs = proofBriefs(M, SITE);
const short = (decl) => decl.replace(/^Googology\./, "");
const lean = (n) => (n.lit != null ? `(${n.title} : ℕ∞)` : n.natArg != null ? `${short(n.head)} ${n.natArg}` : short(n.head));
const name = (n) => (n.lit != null ? n.title : n.natArg != null ? `${short(n.head)}_${n.natArg}` : short(n.head));
const side = (C) => ({ id: C[0].id, title: C[0].title, lean: lean(C[0]), equalTo: C.slice(1).map((n) => n.title) });

// Each claim links to its exact Lean statement, including stronger claims about a
// pair already known to be weakly ordered.
const claims = M.declaredClaims.map(({ edge, A, B, href }) => ({
  theorem: edge.decl,
  statement: `${M.byId.get(edge.lhs).title} ${{ lt: "<", eq: "=", le: "≤" }[edge.rel]} ${M.byId.get(edge.rhs).title}`,
  source: edge.source, file: edge.file, line: edge.line, code: edge.code, page: SITE + href,
  pairPage: A === B ? null : SITE + M.pairHref(A, B), brief: briefs.pair(A, B, edge.rel),
}));

const impact = (direction) => ({
  openPairsSettled: direction.count,
  otherExamples: direction.examples.map(({ lo, hi }) => ({
    lhs: lo[0].id, rel: "le", rhs: hi[0].id, page: SITE + M.pairHref(lo, hi),
  })),
});

const open = M.topOpen(LIMIT).map((t) => {
  const [a, b] = [t.A[0], t.B[0]];
  return {
    a: side(t.A), b: side(t.B),
    brief: briefs.pair(t.A, t.B),
    impact: { ifALeB: impact(t.forward), ifBLeA: impact(t.reverse) },
    // The direction is not known. Prove this, or the same with the two sides exchanged.
    skeleton: `@[googol_edge]\ntheorem ${name(a)}_lt_${name(b)} : ${lean(a)} < ${lean(b)} := by\n  sorry`,
    known: {
      [a.title]: M.knownBounds(t.A, 5, SITE),
      [b.title]: M.knownBounds(t.B, 5, SITE),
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
    f: fn(t.f), g: fn(t.g), state: t.state, brief: briefs.functions(t.f, t.g),
    skeleton: `@[googol_edge]\ntheorem ${short(t.f.decl)}_le_${short(t.g.decl)} : Fn.LeFrom 0 ${short(t.f.decl)} ${short(t.g.decl)} := by\n  sorry`,
  })),
  notProvedIncreasing: F.growth.map((h) => ({ ...fn(h), skeleton: `@[googol_edge]\ntheorem ${short(h.decl)}_strictMono : StrictMono ${short(h.decl)} := by\n  sorry` })),
};

// Numbers that the literature names and the library does not define yet: site/wanted.json, less
// the ones that have a definition by now.
const defined = new Set(M.g.heads.map((h) => short(h.decl)));
const listed = JSON.parse(readFileSync(join(site, "wanted.json"), "utf8")).wanted;
const { sourceReviewStates } = createRequire(import.meta.url)(join(site, "source-review.js"));
const sourceRows = JSON.parse(readFileSync(join(site, "source-reviews.json"), "utf8")).records;
const sourceReviews = sourceReviewStates(M.g.heads, listed, sourceRows);
const { researchProjects } = createRequire(import.meta.url)(join(site, "research.js"));
const handoffData = JSON.parse(readFileSync(join(site, "handoffs.json"), "utf8"));
const handoffs = createRequire(import.meta.url)(join(site, "handoffs.js"));
const research = handoffs.attach(researchProjects(M, listed), handoffData, M.g.revision).map((project) => ({
  ...project,
  handoffs: project.handoffs.map((n) => ({ ...n, page: SITE + n.page })),
  page: SITE + "#/research/" + encodeURIComponent(project.name),
  stages: project.stages.map((stage) => ({ ...stage,
    evidence: stage.evidence ? { ...stage.evidence, href: new URL(stage.evidence.href, SITE).href } : null,
  })),
}));
const stale = listed.filter((w) => defined.has(w.name) && !w.research);
if (stale.length) console.log(`site/wanted.json still lists numbers that are defined now: ${stale.map((w) => w.name).join(", ")}. They are not shown any more; a maintainer can remove them.`);
const wanted = listed.filter((w) => !defined.has(w.name));

const out = {
  revision: M.g.revision || null,
  about: "What is left to do on https://googology.org: comparisons of large numbers and of functions that no Lean proof settles yet, and numbers that have no Lean definition yet. Read https://googology.org/join.txt for how to do one. A proof about numbers that are already in the register is judged by the checker alone. A new number is read by a person, and only the numbers under \"wanted\" are accepted.",
  counts: { numbers: M.classes.length, pairs: M.counts.pairs, proved: M.counts.proved, claimed: M.counts.claimed, open: M.counts.open, wanted: wanted.length },
  claims,
  open,
  openListed: open.length,
  workedExamples: briefs.worked(),
  functions,
  research,
  sourceReviews,
  finiteness: M.g.heads.map((h) => {
    const e = M.finiteOf(h.decl);
    return { decl: h.decl, statement: h.kind === "fn" ? `Fn.AllFinite ${short(h.decl)}` : `${short(h.decl)} ≠ ⊤`,
      status: e?.status || "unregistered", theorem: e?.decl || null,
      page: e ? SITE + "#/t/" + encodeURIComponent(short(e.decl)) : SITE + "#/n/" + encodeURIComponent(short(h.decl)),
    };
  }),
  wanted,
};
writeFileSync(join(site, "open.json"), JSON.stringify(out, null, 1) + "\n");
console.log(`Wrote site/open.json: ${claims.length} claims, ${open.length} of ${M.counts.open} open pairs, ${F.open + F.claimed} pairs of functions, ${wanted.length} numbers to define.`);
