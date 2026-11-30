import { buildModel } from "./model.js";
import { proofBriefs } from "./briefs.js";
import { researchProjects } from "./research.js";
import * as researchHandoffs from "./handoffs.js";
import { sourceReviewStates } from "./source-review.js";

import { authorsOf } from "./standings.js";

export const REPO = "https://github.com/yhay81/googology";
function issuesFor(label) {
  const filter = `is:issue is:open label:${label}`;
  return {
    form: `${REPO}/issues/new?template=${label}.yml`,
    list: REPO + "/issues?" + new URLSearchParams({ q: filter }),
    api: "https://api.github.com/search/issues?" + new URLSearchParams({ q: "repo:yhay81/googology " + filter }),
  };
}
export const proposalLinks = { questions: issuesFor("question"), definitions: issuesFor("number") };
export const short = (decl) => String(decl).replace(/^Googology\./, "");
export const leanExpr = (n) => n.lit != null ? `(${n.title} : ℕ∞)` : n.natArg != null ? `${short(n.head)} ${n.natArg}` : short(n.head);
export const leanName = (n) => n.lit != null ? n.title : n.natArg != null ? `${short(n.head)}_${n.natArg}` : short(n.head);

export function refinementGoals(lo, hi) {
  const a = leanExpr(lo), b = leanExpr(hi);
  return { strict: `${a} < ${b}`, equality: `${a} = ${b}` };
}

// A sourced comparison may be one step in a longer chain. Keep the source's direction,
// quantifier and parameters when copying the outstanding theorem.
export function functionSkeleton({ f, g, claim }) {
  if (claim?.code) return claim.code;
  let name = short(f.decl) + "_le_" + short(g.decl);
  let goal = ["Fn.LeFrom", 0, short(f.decl), short(g.decl)];
  if (claim) {
    name = short(claim.decl);
    const relation = { eventuallyLt: "Fn.EventuallyLT", leFrom: "Fn.LeFrom", leAffine: "Fn.LeAffine" };
    goal = [relation[claim.rel], ...(claim.params || []), short(claim.lhs), short(claim.rhs)];
  }
  return `@[googol_edge]\ntheorem ${name} : ${goal.join(" ")} := by\n  sorry`;
}

export function buildRegister(g, credits, wanted, sourceReviews, handoffs, papers) {
  const M = buildModel(g);
  M.briefs = proofBriefs(M);
  M.papers = [...(papers || [])].sort((a, b) => b.year - a.year || a.title.localeCompare(b.title));
  if (credits && credits.revision !== g.revision) credits = null;
  M.credits = { people: credits?.people || [], decls: credits?.decls || {}, proofs: credits?.proofs || {}, editions: credits?.editions || {}, firsts: credits?.firsts, priority: credits?.priority || [], submissions: credits?.submissions || [] };
  M.researchCredits = new Map((credits?.records || []).map((r) => [r.id, r]));
  M.lemmaOf = new Map((g.lemmas || []).map((h) => [h.decl, h]));
  const defined = new Set(g.heads.map((h) => short(h.decl)));
  const listed = wanted?.wanted || [];
  M.sourceReviews = new Map(sourceReviewStates(g.heads, listed, sourceReviews?.records || []).map((r) => [r.decl, r]));
  M.wanted = listed.filter((w) => !defined.has(w.name));
  M.research = researchHandoffs.attach(researchProjects(M, listed), handoffs || [], g.revision);
  M.byPerson = new Map(M.credits.people.map((p) => [p.login.toLowerCase(), { theorems: [], numbers: [], claims: [], lemmas: [], records: [] }]));
  const give = (login, field, x) => { const b = M.byPerson.get(login.toLowerCase()); if (b) b[field].push(x); };
  M.reusedBy = new Map();
  for (const h of g.heads) for (const login of authorsOf(M.credits.decls[h.decl])) give(login, "numbers", h);
  for (const e of g.edges) {
    const c = M.credits.decls[e.decl];
    if (!c) continue;
    for (const login of authorsOf(c)) give(login, c.role === "proved" ? "theorems" : "claims", e);
    for (const login of authorsOf(c.recorded)) give(login, "claims", e);
    if (c.role === "proved") for (const d of c.uses || []) {
      if (!M.reusedBy.has(d)) M.reusedBy.set(d, []);
      M.reusedBy.get(d).push(e.decl);
    }
  }
  for (const h of M.lemmaOf.values()) {
    const c = M.credits.decls[h.decl];
    if (c?.role === "lemma") for (const login of authorsOf(c)) give(login, "lemmas", h);
  }
  for (const r of M.researchCredits.values()) {
    for (const login of new Set(r.contributors.map((x) => x.toLowerCase()))) give(login, "records", r);
  }
  M.latest = g.edges.filter((e) => e.status === "proved" && M.credits.decls[e.decl]).map((e) => ({ e, c: M.credits.decls[e.decl] })).sort((x, y) => (x.c.date < y.c.date ? 1 : x.c.date > y.c.date ? -1 : 0));
  M.headShort = new Map(g.heads.map((h) => [short(h.decl), h]));
  M.edgeShort = new Map(g.edges.map((e) => [short(e.decl), e]));
  M.chainPos = new Map(M.chain.map((C, i) => [C, i]));
  M.spans = new Map();
  // A family is a file of the library. Its title and its text are the heading and the rest of
  // the comment at the head of the file.
  const files = g.families || [...new Set(g.heads.map((h) => h.module))].map((module) => ({ module, file: module.replace(/\./g, "/") + ".lean", doc: null }));
  M.families = files.map((f) => {
    const text = String(f.doc || "").trim(), title = text.match(/^#\s+(.+)$/m);
    return { ...f, key: short(f.module), title: title ? title[1].trim() : short(f.module).split(".").pop(), about: text.replace(/^#\s+.+$/m, "").trim() };
  });
  M.familyOf = new Map(M.families.map((f) => [f.module, f]));
  return M;
}
