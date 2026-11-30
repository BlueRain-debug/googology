import test from "node:test";
import assert from "node:assert/strict";
import { buildModel } from "../site/model.js";
import { proofBriefs } from "../site/briefs.js";

const pent = "Googology.pent3", graham = "Googology.grahamG", tri = "Googology.tridecal";
const twelve = pent + " 12", one = graham + " 1", next = pent + " 13";
const bound = "Googology.pent3_twelve_lt_grahamG_one", upper = "Googology.grahamG_one_lt_tridecal";
const helper = "Googology.arrow3_succ_three";
const rev = "a".repeat(40);
function graph(status = "proved") {
  const ids = [twelve, next, one, tri];
  const nodes = ids.map((id) => ({ id, title: id, kind: "num", head: id.split(" ")[0],
    natArg: id.includes(" ") ? Number(id.split(" ")[1]) : null }));
  return { revision: rev, nodes, heads: [], derived: [], edges: [
    { decl: bound, lhs: twelve, rhs: one, rel: "lt", status, lemmas: [helper] },
    { decl: upper, lhs: one, rhs: tri, rel: "lt", status: "proved", lemmas: [] },
    { decl: "Googology.between", lhs: twelve, rhs: next, rel: "lt", status: "proved", lemmas: [] },
  ], lemmas: [{ decl: helper, type: "a stated Lean type", file: "Googology/Notation/Arrow.lean", line: 80, endLine: 82 }] };
}
test("a worked comparison follows its checked bridge and pins the ordinary lemma it reuses", () => {
  const model = buildModel(graph());
  const briefs = proofBriefs(model);
  const [worked] = briefs.worked();
  assert.equal(worked.brief.routes[0].via, one);
  assert.deepEqual(worked.brief.routes[0].steps.map((s) => [s.status, s.relation, s.theorems]),
    [["proved", "<", [bound]], ["proved", "<", [upper]]]);
  assert.equal(worked.brief.lemmas[0].decl, helper);
  assert.equal(worked.brief.lemmas[0].source, `https://github.com/yhay81/googology/blob/${rev}/Googology/Notation/Arrow.lean#L80-L82`);
  assert.deepEqual(worked.brief.lemmas[0].usedBy, [bound]);

  const open = briefs.pair(model.classOf.get(next), model.classOf.get(tri));
  const throughGraham = open.routes.find((r) => r.via === one);
  assert.deepEqual(throughGraham.steps.map((s) => [s.status, s.relation]),
    [["to-prove", "≤"], ["proved", "<"]]);
  const f = briefs.functions({ decl: pent }, { decl: graham });
  assert.ok(f.examples.some((s) => s.lhs === twelve && s.rhs === one));
  assert.ok(f.lemmas.some((h) => h.decl === helper));
});
test("a claimed edge does not make a worked example or supply proof dependencies", () => {
  const model = buildModel(graph("claimed")), briefs = proofBriefs(model);
  assert.deepEqual(briefs.worked(), []);
  const claim = briefs.pair(model.classOf.get(twelve), model.classOf.get(tri));
  assert.ok(!claim.lemmas.some((h) => h.decl === helper));
  assert.ok(claim.routes.every((r) => r.steps.some((s) => s.status === "to-prove")));
});

test("a weak route promises only ≤; a strict claim needs a strict leg", () => {
  for (const strictClaim of [false, true]) {
    const input = graph();
    input.edges = [{ decl: "Googology.weak", lhs: twelve, rhs: one, rel: "le", status: "proved", lemmas: [] }];
    if (strictClaim) input.edges.push({ decl: "Googology.claim", lhs: twelve, rhs: tri, rel: "lt", status: "claimed" });
    const m = buildModel(input), b = proofBriefs(m).pair(m.classOf.get(twelve), m.classOf.get(tri));
    const route = b.routes.find((r) => r.via === one);
    assert.equal(route.steps[0].relation, "≤");
    assert.equal(route.steps[1].status, "to-prove");
    assert.equal(route.steps[1].relation, strictClaim ? "<" : "≤");
    assert.equal(route.conclusion.status, "conditional");
    assert.equal(route.conclusion.lhs, twelve);
    assert.equal(route.conclusion.rhs, tri);
    assert.equal(route.conclusion.relation, strictClaim ? "<" : "≤");
  }
});

test("equal function values point directly to their checked equality declaration", () => {
  const input = graph();
  input.edges = [{ decl: "Googology.equal_values", lhs: one, rhs: twelve, status: "proved", rel: "eq", lemmas: [helper] }];
  const m = buildModel(input), b = proofBriefs(m, "https://googology.org/").functions({ decl: pent }, { decl: graham });
  assert.deepEqual(b.examples, [{ lhs: twelve, relation: "=", rhs: one, theorems: ["Googology.equal_values"],
    page: "https://googology.org/#/t/equal_values" }]);
  assert.deepEqual(b.lemmas[0].usedBy, ["Googology.equal_values"]);
});

test("a stronger declaration remains a claim after a weak proof settles the pair", () => {
  for (const rel of ["lt", "eq"]) {
    const input = graph(), stronger = "Googology.stronger";
    input.edges = [
      { decl: "Googology.weak_target", lhs: twelve, rhs: tri, rel: "le", status: "proved" },
      { decl: "Googology.lower_leg", lhs: twelve, rhs: one, rel: "le", status: "proved" },
      { decl: stronger, lhs: twelve, rhs: tri, rel, status: "claimed", source: "A source" },
    ];
    const m = buildModel(input), [claim] = m.declaredClaims;
    assert.equal(m.pairInfo(claim.A, claim.B).sym, "≤");
    assert.equal(m.pairState(claim.A, claim.B), "proved");
    assert.equal(m.task(claim.A, claim.B), null);
    assert.equal(claim.edge.decl, stronger);
    assert.equal(claim.href, "#/t/stronger");
    const { routes } = proofBriefs(m).pair(claim.A, claim.B, claim.rel);
    if (rel === "eq") assert.deepEqual(routes, []);
    else {
      assert.ok(routes.length);
      assert.ok(routes.every((r) => r.conclusion.lhs === twelve && r.conclusion.rhs === tri && r.conclusion.relation === "<"));
    }
  }
});
