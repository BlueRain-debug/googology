import test from "node:test";
import assert from "node:assert/strict";
import { buildModel } from "../site/model.js";

const edge = (lhs, rhs, rel = "le", status = "proved") => ({ lhs, rhs, rel, status, decl: `${lhs}_${rel}_${rhs}` });
const edges = [
  edge("p", "a"), edge("p", "alias", "eq"), edge("a", "upper"),
  edge("b", "upper"), edge("lower", "b"), edge("lower", "a"),
  edge("b", "s"), edge("b", "t"), edge("s", "t", "eq", "claimed"),
  edge("p", "s", "le", "claimed"),
  ...Array.from({ length: 9 }, (_, i) => edge("b", `leaf${i}`)),
];
const names = [...new Set(edges.flatMap((e) => [e.lhs, e.rhs]))];
const graph = {
  derived: [], edges, heads: names.map((decl) => ({ decl, kind: "num", title: decl })),
  nodes: names.map((id) => ({ id, kind: "num", head: id, title: id })),
};

test("each conditional group contains exactly the open pairs gained by adding that bound", () => {
  const before = buildModel(graph), tasks = before.topOpen(before.counts.open);
  assert.equal(tasks.length, before.counts.open);
  for (const t of tasks) {
    for (const [A, B, direction] of [[t.A, t.B, t.forward], [t.B, t.A, t.reverse]]) {
      const lhs = A[0].id, rhs = B[0].id;
      const after = buildModel({ ...graph, edges: [...edges, edge(lhs, rhs)] });
      const gained = tasks.filter(({ A, B }) =>
        after.pairState(after.classOf.get(A[0].id), after.classOf.get(B[0].id)) === "proved");
      assert.equal(direction.count, gained.length, `${lhs} ≤ ${rhs}`);
      assert.equal(direction.examples.length, Math.min(6, gained.length - 1));
      const unique = new Set();
      for (const { lo, hi } of direction.examples) {
        assert.notDeepEqual([lo, hi], [A, B]);
        assert.equal(before.pairState(lo, hi), "open");
        assert.ok(after.leq(after.classOf.get(lo[0].id), after.classOf.get(hi[0].id), false));
        unique.add(before.pairHref(lo, hi));
      }
      assert.equal(unique.size, direction.examples.length);
    }
    assert.equal(t.score, Math.min(t.forward.count, t.reverse.count));
  }
  assert.deepEqual(tasks.map((t) => t.score), tasks.map((t) => t.score).sort((a, b) => b - a));
});
