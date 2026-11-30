import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { creditLedger } from "./credit-ledger.mjs";
import { competingSubmissions, verifyProofPatch } from "./submissions.mjs";
import { priorityEvidence } from "./priority.mjs";
import { buildModel } from "../site/model.js";
import { proofStandings, rankedStandings } from "../site/standings.js";

const initial = ["p", "a", "b", "z"];
const edge = (decl, lhs, rhs, status = "proved") => ({
  decl, lhs, rhs, rel: "lt", status, meaning: "123", source: status === "claimed" ? "Historical source" : null,
});
const lower = edge("Googology.lower", "p", "a"), upper = edge("Googology.upper", "b", "z");
const claim = edge("Googology.bridge", "a", "b", "claimed"), proof = { ...claim, status: "proved", source: null };
const snapshot = (revision, edges, names = initial) => ({ revision, edges, derived: [],
  nodes: names.map(id => ({ id, head: id, kind: "num", title: id })),
  heads: names.map(decl => ({ decl, kind: "num", title: decl, meaning: "1" })),
});
const start = snapshot("one", [lower, upper, claim]);
const bridge = snapshot("two", [lower, upper, proof]);
const identity = commit => ({ commit, checked: commit === "one" ? 1 : 2, by: commit === "one" ? "author" : "builder",
  ...(commit === "two" ? { authors: ["builder", "partner"] } : {}),
  date: commit === "one" ? "2026-01-07T00:00:00Z" : "2026-02-07T00:00:00Z" });

test("a proof earns its actual effect at acceptance, keeps the claimant and credits the team", () => {
  const now = snapshot("three", [...bridge.edges, edge("Googology.large", "z", "huge")], [...initial, "huge"]);
  const ledger = creditLedger([start, bridge, now], now, identity, { [proof.decl]: [lower.decl, upper.decl] });
  const e = ledger.editions.two, c = ledger.decls[proof.decl];
  assert.equal(c.by, "builder");
  assert.equal(c.recorded.by, "author");
  assert.equal(e.pairs, 4);
  assert.equal(e.examples.length, e.pairs);
  assert.equal(ledger.editions.three.pairs, 0);
  assert.ok(e.bounds.some(b => b.target === "a" && b.side === "upper"));
  const before = buildModel(start), after = buildModel(bridge);
  assert.equal(before.confirmedByBound(before.classOf.get("a"), before.classOf.get("b")), e.pairs);
  assert.equal(after.confirmedByBound(after.classOf.get("a"), after.classOf.get("b")), 0);
  const february = proofStandings(ledger, "2026-02");
  assert.deepEqual(rankedStandings(february, "pairs").map(r => [r.rank, r.login, r.pairs]), [[1,"builder",2],[1,"partner",2]]);
  assert.equal(february.find(r => r.login === "author").reuse, 1);
  assert.equal(february.find(r => r.login === "partner").firsts, 1);
  assert.deepEqual(proofStandings(ledger, "2026-03"), []);
});

test("renaming and removing an accepted result preserve its first receipt, and a changed definition starts a new result", () => {
  const alias = { ...proof, decl: "Googology.renamed" };
  const rename = snapshot("three", [lower, upper, alias]);
  const changed = snapshot("four", rename.edges);
  changed.heads.find(h => h.decl === "a").meaning = "2";
  const before = creditLedger([start, bridge, rename], rename, identity, {});
  assert.equal(before.decls[alias.decl].commit, "two");
  assert.equal(before.decls[alias.decl].filed.commit, "three");
  assert.equal(before.editions.three.proofs.length, 0);
  const next = creditLedger([start, bridge, rename, changed], changed, identity, {});
  assert.equal(next.decls[alias.decl].commit, "four");
  assert.notEqual(next.decls[alias.decl].result, before.decls[alias.decl].result);
  assert.ok(next.firsts.some(r => r.id === before.decls[alias.decl].result));
});

test("an earlier independently checked submission keeps priority even if the accepted proof differs", () => {
  const receipt = { decl: proof.decl, meaning: proof.meaning, head: "a".repeat(40), checked: 12,
    base: "b".repeat(40), tree: "c".repeat(40), patchSha256: "d".repeat(64),
    pr: 4, by: "earlier", accountId: 24, date: "2026-02-06T00:00:00Z", review: "https://github.com/yhay81/googology/pull/5" };
  const get = r => creditLedger([start, bridge], bridge, identity, {}, undefined, competingSubmissions([r]));
  const first = get(receipt), c = first.decls[proof.decl];
  assert.equal(c.by, "earlier");
  assert.equal(c.filed.by, "builder");
  assert.equal(first.people.find(p => p.login === "builder").theorems, 0);
  assert.equal(proofStandings(first, "2026-02").find(r => r.login === "earlier").firsts, 1);
  const tie = get({ ...receipt, date: identity("two").date });
  assert.equal(tie.decls[proof.decl].simultaneous[0].by, "earlier");
  assert.deepEqual(rankedStandings(proofStandings(tie, "2026-02"), "firsts").map(r => r.rank), [1,1,1]);
  assert.throws(() => competingSubmissions([{ ...receipt, checked: 0 }]), /Invalid/);
  assert.equal(get({ ...receipt, meaning: "456" }).decls[proof.decl].by, "builder");
});

test("an independently submitted source tree can be recovered after its branch disappears", t => {
  const cwd = mkdtempSync(join(tmpdir(), "archived-proof-"));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const git = (...args) => execFileSync("git", args, { cwd, encoding: "utf8" });
  git("init", "-q");
  writeFileSync(join(cwd, "Proof.lean"), "example : True := trivial\n");
  git("add", "Proof.lean");
  git("-c", "user.name=Proof", "-c", "user.email=proof@example.org", "-c", "commit.gpgsign=false", "commit", "-qm", "Base");
  const base = git("rev-parse", "HEAD").trim(), head = "a".repeat(40);
  writeFileSync(join(cwd, "Proof.lean"), "example : 1 = 1 := rfl\n");
  git("add", "Proof.lean");
  const tree = git("write-tree").trim(), patch = git("diff", "--cached", "--binary", "--full-index", base);
  git("restore", "--source", base, "--staged", "--worktree", "--", "Proof.lean");
  mkdirSync(join(cwd, "credit", "submissions"), { recursive: true });
  writeFileSync(join(cwd, "credit", "submissions", head + ".patch"), patch);
  const receipt = { base, head, tree, patchSha256: createHash("sha256").update(patch).digest("hex") };
  verifyProofPatch(receipt, cwd);
  assert.throws(() => verifyProofPatch({ ...receipt, tree: "b".repeat(40) }, cwd), /tree mismatch/);
  assert.throws(() => verifyProofPatch({ ...receipt, patchSha256: "c".repeat(64) }, cwd), /digest mismatch/);
});

test("merging an interval counts each formerly incomparable pair once in the forecast", () => {
  const diamond = [["p","a"],["p","b"],["a","z"],["b","z"]].map(([a,b]) => ({ ...edge(a+b,a,b), rel:"le" }));
  const before = snapshot("one", diamond), after = snapshot("two", [...diamond, { ...edge("close","z","p"), rel:"le" }]);
  const m = buildModel(before);
  assert.equal(m.confirmedByBound(m.classOf.get("z"), m.classOf.get("p")), 1);
  assert.equal(creditLedger([before, after], after, identity, {}).editions.two.pairs, 1);
});

test("superseded bibliographic evidence remains traceable and unrelated corrections are rejected", () => {
  const r = { id: "old", decl: proof.decl, meaning: "123", kind: "statement", authors: ["A"],
    published: "1980", reviewed: "2026-02-07", reviewer: "B", locator: "Lemma 2", title: "Earlier account", url: "https://example.org/work" };
  const fixed = { ...r, id: "corrected", supersedes: "old", kind: "proof outline" };
  assert.equal(priorityEvidence([r, fixed]).length, 2);
  assert.throws(() => priorityEvidence([r, { ...fixed, meaning: "other" }]), /preceding evidence/);
});

test("distinct enormous function arguments also survive older JSON exports with rounded numbers", () => {
  const args = ["9007199254740993", "9".repeat(160), "9007199254740992"];
  const nodes = args.map(s => ({ id: "Big.F " + s, kind: "num", head: "Big.F", title: "F(" + s + ")", natArg: s }));
  nodes[0].natArg = Number(args[0]);
  const m = buildModel({ nodes, heads: [{ decl: "Big.F", kind: "fn", title: "F" }], edges: [], derived: [] });
  assert.deepEqual(m.valuesOfHead("Big.F").map(n => n.natArg), [args[2], args[0], args[1]]);
  assert.equal(m.classes.length, 3);
});
