import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { sourceReviewStates } from "../site/source-review.js";

const { records } = JSON.parse(readFileSync(new URL("../site/source-reviews.json", import.meta.url)));
const sample = records.find((r) => r.decl === "Googology.decker");
const head = { decl: sample.decl, title: "Decker", meaning: sample.review.meaning };
const state = (heads, review) => sourceReviewStates(heads, [], [{ ...sample, review }])[0];

test("source conventions exist before a definition, and registration alone is pending", () => {
  const tree = records.find((r) => r.decl === "Googology.tree");
  const wanted = [{ name: "tree", title: "TREE(n)" }];
  const planned = sourceReviewStates([], wanted, [tree])[0];
  assert.equal(planned.status, "planned");
  assert.equal(planned.review, null);
  assert.match(planned.source.locator, /TREE\[k\]/);
  assert.ok(planned.conventions.some((s) => s.includes("first index equal to 1")));
  assert.equal(state([head], undefined).status, "pending");
});

test("checked and mismatch describe only the meaning actually read", () => {
  for (const outcome of ["checked", "mismatch"]) {
    const review = { ...sample.review, outcome };
    assert.equal(state([{ ...head, doc: "Edited wording." }], review).status, outcome);
    const changed = state([{ ...head, meaning: "123" }], review);
    assert.equal(changed.status, "stale");
    assert.equal(changed.currentMeaning, "123");
    assert.equal(changed.review.meaning, head.meaning);
    assert.equal(state([], review).status, "missing");
  }
});

test("review evidence names its authors; an agent is credited only as an agent", () => {
  const checked = state([head], sample.review);
  assert.deepEqual(checked.review.contributors, []);
  assert.equal(checked.review.agent, "Codex");
  assert.equal(checked.status, "checked");
  assert.throws(() => state([head], { ...sample.review, agent: undefined }), /Incomplete/);
  assert.throws(() => state([head], { ...sample.review, evidence: "" }), /Incomplete/);
  assert.throws(() => sourceReviewStates([head], [], [sample, sample]), /Duplicate/);
  assert.doesNotThrow(() => state([head], { ...sample.review, agent: undefined, contributors: ["test-reviewer"] }));
});
