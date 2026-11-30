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
