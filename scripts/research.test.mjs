import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync, writeFileSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { buildModel } from "../site/model.js";
import { researchProjects } from "../site/research.js";

const tree = "Googology.tree";
const entry = JSON.parse(readFileSync(new URL("../site/wanted.json", import.meta.url))).wanted.find((w) => w.name === "tree");
const head = { decl: tree, kind: "fn", title: "TREE(n)" };
const nodes = [
  { id: tree, head: tree, kind: "fn", title: "TREE(n)" },
  { id: tree + " 1", head: tree, natArg: 1, kind: "num", title: "TREE(1)" },
  { id: "1", lit: 1, kind: "num", title: "1" },
];
const graph = (edges) => ({ heads: [head], nodes, edges, derived: [] });
const finite = (id, status) => ({ decl: "Googology.tree_finite", rel: "finite", params: [], lhs: id, rhs: id, status });

test("a model contribution unblocks the definition; the definition unblocks two independent proofs", () => {
  const empty = buildModel({ heads: [], nodes: [], edges: [], derived: [] });
  const stages = (m, w = entry) => Object.fromEntries(researchProjects(m, [w])[0].stages.map((s) => [s.id, s]));
  const start = stages(empty);
  assert.equal(start.model.status, "ready");
  assert.deepEqual(start.definition.waitingFor, ["model"]);
  assert.deepEqual(start.finite.waitingFor, ["definition"]);
  const reviewed = stages(empty, { ...entry, research: { ...entry.research, model: { ...entry.research.model, reviewed: "https://example.org/model" } } });
  assert.equal(reviewed.model.status, "reviewed");
  assert.equal(reviewed.definition.status, "ready");

  const certificate = finite(tree, "claimed");
  const eq = { decl: "Googology.tree_one", rel: "eq", params: [], lhs: tree + " 1", rhs: "1", status: "proved" };
  const midway = stages(buildModel(graph([certificate, eq])));
  assert.equal(midway.model.status, "implemented");
  assert.equal(midway.definition.status, "defined");
  assert.equal(midway.finite.complete, false);
  assert.equal(midway.finite.status, "claimed");
  assert.deepEqual(midway.finite.waitingFor, []);
  assert.equal(midway.comparison.complete, true);
  assert.equal(midway.comparison.evidence.href, "#/t/tree_one");
});

test("a certificate for one input does not prove finiteness at other inputs", () => {
  const one = finite(tree + " 1", "proved");
  const onlyOne = buildModel(graph([one]));
  assert.equal(onlyOne.finiteOf(tree), null);
  assert.equal(onlyOne.finiteOf(tree + " 1"), one);
  const all = finite(tree, "proved");
  const model = buildModel(graph([{ ...one, status: "claimed" }, all]));
  assert.equal(model.finiteOf(tree + " 1"), all);
  assert.equal(researchProjects(model, [entry])[0].stages.find((s) => s.id === "finite").complete, true);
  assert.deepEqual(model.counts, buildModel(graph([])).counts);
});

test("a first finiteness certificate about a registered function is a proof-only contribution", () => {
  const dir = mkdtempSync(join(tmpdir(), "googology-finite-"));
  try {
    const base = join(dir, "base.json"), after = join(dir, "after.json");
    writeFileSync(base, JSON.stringify(graph([])));
    writeFileSync(after, JSON.stringify(graph([finite(tree, "proved")])));
    const verdict = execFileSync(process.execPath, [fileURLToPath(new URL("./verdict.mjs", import.meta.url)), "--base", base, "--head", after], { encoding: "utf8" });
    assert.match(verdict, /Proof only/);
    assert.match(verdict, /Every value of TREE\(n\) is finite/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
