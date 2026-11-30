import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { declarationsInHistory, researchCredits } from "./provenance.mjs";

test("history resolves colliding Lean names only when their declaration is identifiable", () => {
  const declarations = ["A", "B", "C"].map((module) => ({ decl: `Googology.${module}.bound`, file: module === "A" ? "a" : "bc" }));
  const resolve = declarationsInHistory(declarations);
  assert.equal(resolve("bound", "a"), "Googology.A.bound");
  assert.equal(resolve("C.bound", "bc"), "Googology.C.bound");
  assert.equal(resolve("bound", "bc"), null);
});

test("a proof keeps separate credits for its author, supporting lemma, review and acknowledged handoff", (t) => {
  const root = mkdtempSync(join(tmpdir(), "googology-credits-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const save = (path, data) => writeFileSync(join(root, path), typeof data === "string" ? data : JSON.stringify(data));
  for (const dir of ["scripts", "site", "Googology", "credit", ".lake/credit-history/graphs"]) mkdirSync(join(root, dir), { recursive: true });
  for (const script of ["credits.mjs", "provenance.mjs", "credit-ledger.mjs", "credit-identity.mjs", "priority.mjs", "submissions.mjs", "credit-graphs.sh"]) cpSync(new URL(script, import.meta.url), join(root, "scripts", script));
  cpSync(new URL("../site/model.js", import.meta.url), join(root, "site/model.js"));
  cpSync(new URL("../site/notation.js", import.meta.url), join(root, "site/notation.js"));
  cpSync(new URL("../site/source-review.js", import.meta.url), join(root, "site/source-review.js"));
  const git = (...args) => execFileSync("git", args, { cwd: root, stdio: "pipe" });
  git("init", "-q");
  const commitAs = (who) => {
    git("add", "Googology");
    git("-c", "user.name=" + who, "-c", "user.email=" + who + "@users.noreply.github.com", "-c", "commit.gpgsign=false", "commit", "-m", who);
    return git("rev-parse","HEAD").toString().trim();
  };
  const file = "Googology/A.lean";
  save(file, "def target := 3\ntheorem supporting : True := trivial\n");
  const initial = commitAs("lemma-author");
  save(file, readFileSync(join(root, file), "utf8") + "theorem result : True := supporting\n");
  const accepted = commitAs("proof-author");
  const target = "Googology.target", result = "Googology.result", helper = "Googology.supporting";
  const graph = { derived: [], nodes: [{ id: "t", head: target, kind: "num", title: "t" }], heads: [{ decl: target, file, meaning: "123" }],
    edges: [{ decl: result, file, rel: "finite", params: [], status: "proved", lhs: "t", rhs: "t", lemmas: [helper] }],
    lemmas: [{ decl: helper, file }, { decl: result, file }] };
  const reviews = [{ decl: target, source: { title: "Source" }, review: { evidence: "https://example.org/source",
    meaning: "123", outcome: "checked", contributors: ["reader"], date: "2026-11-29" } }];
  const notes = [{ id: "tree-start", title: "First lemma", contributors: ["note-author"], date: "2026-11-29",
    origin: { url: "https://example.org/note" }, usedBy: [result] }];
  save("site/graph.json", graph);
  save(".lake/credit-history/graphs/" + initial + ".json", { ...graph, revision: initial, edges: [] });
  save(".lake/credit-history/graphs/" + accepted + ".json", { ...graph, revision: accepted });
  save("credit/priority.json", []);
  save("credit/submissions.json", []);
  save("credit/receipts.json", Object.fromEntries([[initial,"lemma-author"],[accepted,"proof-author"]]
    .map(([commit,by]) => [commit,{commit,by,date:"2026-11-29T00:00:00Z",basis:"git"}])));
  save("site/source-reviews.json", { records: reviews });
  save("site/handoffs.json", notes);
  execFileSync(process.execPath, ["scripts/credits.mjs"], { cwd: root });
  const data = JSON.parse(readFileSync(join(root, "site/credits.json")));
  assert.equal(data.decls[result].by, "proof-author");
  assert.equal(data.decls[helper].by, "lemma-author");
  assert.deepEqual(data.proofs[result], { lemmas: [helper], sourceReviews: ["source:" + target], handoffs: ["handoff:tree-start"] });
  const people = new Map(data.people.map((p) => [p.login, p]));
  assert.equal(people.get("reader").reviews, 1);
  assert.equal(people.get("reader").theorems, 0);
  assert.equal(people.get("note-author").handoffs, 1);
  assert.equal(people.get("lemma-author").lemmas, 1);
  assert.equal(people.get("proof-author").lemmas, 0);
  assert.equal(data.records[0].status, "checked");
  graph.heads[0].meaning = "456";
  assert.equal(researchCredits(graph, reviews, notes).records[0].status, "stale");
  assert.throws(() => researchCredits(graph, reviews, [{ ...notes[0], usedBy: ["Googology.missing"] }]), /unknown or unproved/);
});
