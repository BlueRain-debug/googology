import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

// A maintainer can recognise an earlier independently checked PR even when just
// one proof was merged. The review identifies the equivalent formal statement.
export function competingSubmissions(records) {
  const seen = new Set();
  return records.map(r => {
    const key = r.head + "/" + r.decl;
    if (seen.has(key) || !/^[a-f\d]{40}$/.test(r.head) || !r.decl?.startsWith("Googology.") || !/^\d+$/.test(r.meaning) ||
        !Number.isSafeInteger(r.pr) || r.pr < 1 || !Number.isSafeInteger(r.checked) || r.checked < 1 ||
        !Number.isSafeInteger(r.accountId) || !/^[\w-]+$/.test(r.by) || !Number.isFinite(Date.parse(r.date)) ||
        !/^https:\/\/github\.com\/yhay81\/googology\/pull\/[1-9]\d*(?:#[\w-]+)?$/.test(r.review))
      throw new Error("Invalid competing proof receipt: " + key);
    seen.add(key);
    const { head, decl, meaning, pr, checked, accountId, by, date, review } = r;
    return { head, decl, meaning, pr, checked, accountId, by, date, review,
      commit: head, role: "proved", basis: "reviewed competing submission" };
  });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const api = path => JSON.parse(execFileSync("gh", ["api", "repos/yhay81/googology/" + path], { encoding: "utf8" }));
  const records = competingSubmissions(JSON.parse(readFileSync("credit/submissions.json", "utf8")));
  const previous = process.argv[2] ? JSON.parse(readFileSync(process.argv[2], "utf8")) : [];
  for (const r of records) {
    if (previous.some(p => p.head === r.head && p.decl === r.decl && p.meaning === r.meaning &&
      p.pr === r.pr && p.checked === r.checked && p.by === r.by && p.accountId === r.accountId && p.date === r.date && p.review === r.review)) continue;
    const pr = api("pulls/" + r.pr), run = api("actions/runs/" + r.checked);
    if (pr.user.id !== r.accountId || pr.user.login.toLowerCase() !== r.by.toLowerCase() ||
        run.event !== "pull_request" || run.conclusion !== "success" || run.path !== ".github/workflows/check.yml" ||
        run.head_sha !== r.head || run.head_branch !== pr.head.ref || !pr.head.repo || run.head_repository?.id !== pr.head.repo.id ||
        Date.parse(run.created_at) < Date.parse(pr.created_at) || Date.parse(run.created_at) !== Date.parse(r.date) ||
        (run.pull_requests.length && !run.pull_requests.some(p => p.number === r.pr)))
      throw new Error("GitHub did not confirm the receipt for " + r.decl);
  }
}
