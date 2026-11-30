import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

// A maintainer can recognise an earlier independently checked PR even when just
// one proof was merged. The review identifies the equivalent formal statement.
export function competingSubmissions(records) {
  const seen = new Set();
  return records.map(r => {
    const key = r.head + "/" + r.decl;
    if (seen.has(key) || ![r.head, r.base, r.tree].every(id => /^[a-f\d]{40}$/.test(id)) ||
        !/^[a-f\d]{64}$/.test(r.patchSha256) || !r.decl?.startsWith("Googology.") || !/^\d+$/.test(r.meaning) ||
        !Number.isSafeInteger(r.pr) || r.pr < 1 || !Number.isSafeInteger(r.checked) || r.checked < 1 ||
        !Number.isSafeInteger(r.accountId) || !/^[\w-]+$/.test(r.by) || !Number.isFinite(Date.parse(r.date)) ||
        !/^https:\/\/github\.com\/yhay81\/googology\/pull\/[1-9]\d*(?:#[\w-]+)?$/.test(r.review))
      throw new Error("Invalid competing proof receipt: " + key);
    seen.add(key);
    const { head, base, tree, patchSha256, decl, meaning, pr, checked, accountId, by, date, review } = r;
    return { head, base, tree, patchSha256, decl, meaning, pr, checked, accountId, by, date, review,
      commit: head, role: "proved", basis: "reviewed competing submission" };
  });
}

// Rebuild the submitted source from an accepted base using a temporary index.
// The signed release carries the patch even if the contributor's fork disappears.
export function verifyProofPatch(r, cwd = process.cwd()) {
  const patch = readFileSync(join(cwd, "credit", "submissions", r.head + ".patch"));
  if (createHash("sha256").update(patch).digest("hex") !== r.patchSha256) throw new Error("Proof patch digest mismatch");
  const tmp = mkdtempSync(join(tmpdir(), "independent-proof-"));
  const options = { cwd, env: { ...process.env, GIT_INDEX_FILE: join(tmp, "index") }, encoding: "utf8" };
  try {
    execFileSync("git", ["merge-base", "--is-ancestor", r.base, "HEAD"], options);
    execFileSync("git", ["read-tree", r.base], options);
    execFileSync("git", ["apply", "--cached", "--whitespace=nowarn", "-"], { ...options, input: patch });
    if (execFileSync("git", ["write-tree"], options).trim() !== r.tree) throw new Error("Submitted Git tree mismatch");
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const api = path => JSON.parse(execFileSync("gh", ["api", "repos/yhay81/googology/" + path], { encoding: "utf8" }));
  const records = competingSubmissions(JSON.parse(readFileSync("credit/submissions.json", "utf8")));
  const previous = process.argv[2] ? JSON.parse(readFileSync(process.argv[2], "utf8")) : [];
  for (const r of records) {
    verifyProofPatch(r);
    if (previous.some(p => p.head === r.head && p.decl === r.decl && p.meaning === r.meaning &&
      p.pr === r.pr && p.checked === r.checked && p.by === r.by && p.accountId === r.accountId && p.date === r.date &&
      p.review === r.review && p.base === r.base && p.tree === r.tree && p.patchSha256 === r.patchSha256)) continue;
    const pr = api("pulls/" + r.pr), run = api("actions/runs/" + r.checked);
    if (pr.user.id !== r.accountId || pr.user.login.toLowerCase() !== r.by.toLowerCase() ||
        run.event !== "pull_request" || run.conclusion !== "success" || run.path !== ".github/workflows/check.yml" ||
        run.head_sha !== r.head || run.head_branch !== pr.head.ref || !pr.head.repo || run.head_repository?.id !== pr.head.repo.id ||
        Date.parse(run.created_at) < Date.parse(pr.created_at) || Date.parse(run.created_at) !== Date.parse(r.date) ||
        (run.pull_requests.length && !run.pull_requests.some(p => p.number === r.pr)))
      throw new Error("GitHub did not confirm the receipt for " + r.decl);
    const source = JSON.parse(execFileSync("gh", ["api", "repos/" + pr.head.repo.full_name + "/git/commits/" + r.head], { encoding: "utf8" }));
    if (source.tree.sha !== r.tree) throw new Error("GitHub did not confirm the submitted source tree");
  }
}
