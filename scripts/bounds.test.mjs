import { deepStrictEqual as equal } from "node:assert";
import test from "node:test";
import { buildModel } from "../site/model.js";

const proved = (decl, lhs, rel, rhs) => ({ decl, lhs, rel, rhs, status: "proved" });
const edges = [
  proved("tetr3_le_mega", "3↑↑258", "le", "Mega"),
  proved("mega_lt_tetr3", "Mega", "lt", "3↑↑259"),
  proved("pent3_le_megiston", "3↑↑↑11", "le", "Megiston"),
  proved("megiston_lt_pent3", "Megiston", "lt", "3↑↑↑12"),
];
const nodes = [...new Set(edges.flatMap((e) => [e.lhs, e.rhs]))].map((id) => ({ id, title: id, kind: "num" }));
const m = buildModel({ nodes, heads: [], edges, derived: [] });
const page = "https://googology.org/";

for (const [weak, strict] of [[edges[0], edges[1]], [edges[2], edges[3]]]) {
  test(`${weak.rhs} exposes its weak lower bound and strict upper bound`, () => {
    const subject = m.classOf.get(weak.rhs);
    const known = m.knownBounds(subject, 5, page);
    const record = (id, relation, theorem) => ({
      id, title: id, relation, page: page + m.pairHref(subject, m.classOf.get(id)), theorems: [theorem],
    });
    equal(known.lowerBounds, [record(weak.lhs, "≥", weak.decl)]);
    equal(known.upperBounds, [record(strict.rhs, "<", strict.decl)]);
    equal(known.biggerThan, []);
    equal(known.smallerThan, [strict.rhs]);

    const reversed = m.knownBounds(m.classOf.get(weak.lhs), 5);
    equal(reversed.upperBounds[0].relation, "≤");
    equal(reversed.smallerThan, []);
  });
}

test("a strict derived bound cites every declaration on its proof path", () => {
  const b = m.bound(m.classOf.get("3↑↑259"), m.classOf.get("3↑↑258"));
  equal(b.relation, ">");
  equal(b.theorems, ["tetr3_le_mega", "mega_lt_tetr3"]);
});

test("refinements include transitive weak bounds and disappear after a strict or equality proof", () => {
  const ids = ["a", "b", "alias", "c", "d", "e"];
  const graph = {
    heads: [], nodes: ids.map((id) => ({ id, title: id, kind: "num" })),
    edges: [proved("ab", "a", "le", "b"), proved("alias_b", "alias", "eq", "b"),
      proved("ad", "a", "lt", "d"), proved("dc", "d", "le", "c"), proved("ce", "c", "le", "e"),
      { ...proved("ab_claim", "a", "lt", "b"), status: "claimed" }],
    derived: [{ from: "bc", lhs: "alias", rel: "le", rhs: "c", status: "proved" }],
  };
  const model = buildModel(graph);
  const pairs = (result) => result.tasks.map(({ A, B }) => [A[0].id, B[0].id].join(" ")).sort();
  equal(pairs(model.refinements()), ["a b", "b c", "b e", "c e", "d c", "d e"]);
  equal(pairs(model.refinements(model.classOf.get("alias"))), ["a b", "b c", "b e"]);
  for (const rel of ["lt", "eq"]) {
    const stronger = buildModel({ ...graph, edges: [...graph.edges, proved("answer", "a", rel, "b")] });
    equal(pairs(stronger.refinements()).includes("a b"), false);
  }
});

test("refinement totals remain exact across bitset words and beyond the display limit", () => {
  const nodes = Array.from({ length: 80 }, (_, i) => ({ id: String(i), title: String(i), kind: "num" }));
  const edges = nodes.slice(1).map((n, i) => proved("edge_" + i, nodes[i].id, "le", n.id));
  const model = buildModel({ heads: [], nodes, edges, derived: [] });
  const all = model.refinements();
  equal(all.total, 80 * 79 / 2);
  equal(all.tasks.length, 300);
  equal(new Set(all.tasks.map((t) => t.href)).size, 300);
  for (const node of [0, 31, 32, 63, 79]) {
    const C = model.classOf.get(String(node)), focused = model.refinements(C);
    equal(focused.total, 79);
    equal(focused.tasks.every(({ A, B }) => A === C || B === C), true);
  }
});
