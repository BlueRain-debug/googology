import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import * as handoffs from "../site/handoffs.js";

const notes = JSON.parse(readFileSync(new URL("../site/handoffs.json", import.meta.url)));
const plans = [{ name: "tree", stages: [{ id: "model" }] }, { name: "sscg", stages: [{ id: "finite" }] }];
const source = notes.find((n) => n.id === "tree-one-colour-model");
const counter = notes.find((n) => n.id === "tree-two-colour-witness");
const revision = "1234567890".repeat(4);

test("every project links to an issue draft and curated handoffs keep their stable ID", () => {
  const [tree, sscg] = handoffs.attach(plans, [source, counter], revision);
  assert.equal(new URL(sscg.handoffIssue).searchParams.get("project"), "sscg");
  assert.equal(new URL(handoffs.issueUrl("tree", "model")).searchParams.get("stage"), "model");
  assert.deepEqual(sscg.handoffs, []);
  const counterexample = tree.handoffs.find((n) => n.id === counter.id);
  assert.equal(counterexample.page, "#/handoff/tree-two-colour-witness");
  assert.ok(counterexample.verification.url.includes("/blob/" + revision + "/"));
  assert.deepEqual(tree.handoffs.find((n) => n.id === source.id).contributors, []);
  assert.equal(tree.stages, plans[0].stages);
});

test("a failed method, a bounded search and a verified counterexample retain distinct evidence", () => {
  const failed = { ...source, outcome: "failed-method" };
  assert.equal(handoffs.attach(plans, [failed])[0].handoffs[0].outcome, "failed-method");
  assert.throws(() => handoffs.attach(plans, [{ ...failed, outcome: "inconclusive-computation" }]), /search scope/);
  const bounded = { ...failed, outcome: "inconclusive-computation", searchScope: "Exhausted chains with 1–3 vertices." };
  assert.equal(handoffs.attach(plans, [bounded])[0].handoffs[0].outcome, "inconclusive-computation");
  assert.throws(() => handoffs.attach(plans, [{ ...bounded, outcome: "counterexample" }]), /witness/);
  assert.throws(() => handoffs.attach(plans, [{ ...counter, verification: null }]), /evidence/);
  assert.throws(() => handoffs.attach(plans, [counter, counter]), /duplicate/);
  assert.throws(() => handoffs.attach(plans, [{ ...source, stage: "unknown" }]), /unknown/);
});

test("the three-tree witness rules out every earlier-to-later embedding", () => {
  const trees = counter.witnessData.rootedChains;
  assert.equal(trees.length, 3);
  assert.ok(trees.flat().every((v) => v === "red" || v === "blue"));
  for (const [i, from] of trees.entries()) {
    assert.ok(from.length >= 1 && from.length <= i + 1);
    for (const to of trees.slice(i + 1)) {
      // Even an injection preserving just the labels is impossible if a colour
      // occurs more often in the source. Any labelled-tree embedding is such an injection.
      assert.ok(from.some((label) =>
        from.filter((v) => v === label).length > to.filter((v) => v === label).length));
    }
  }
});
