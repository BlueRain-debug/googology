import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, renameSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const repo = "yhay81/googology";
const run = (cmd, args) => execFileSync(cmd, args, { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], maxBuffer: 16 << 20 }).trim();
const api = path => JSON.parse(run("gh", ["api", "repos/" + repo + "/" + path]));
const line = (body, label) => body.match(new RegExp("^" + label + ":[ \\t]*(.+)$", "im"))?.[1].trim().slice(0, 100) || null;

export function commitIdentity(commit) {
  const dir = ".lake/credit-history/receipts";
  const file = join(dir, commit + ".json");
  if (existsSync(file)) return JSON.parse(readFileSync(file, "utf8"));
  const message = run("git", ["show", "-s", "--format=%B", commit]);
  const fallback = { commit, date: run("git", ["show", "-s", "--format=%cI", commit]), by: null, basis: "git",
    agent: line(message, "Agent"), model: line(message, "Model") };
  fallback.date = new Date(fallback.date).toISOString();
  let result;
  try {
    const associated = api("commits/" + commit + "/pulls");
    const pr = associated.find(p => p.merged_at && p.merge_commit_sha === commit && p.base.ref === "main" && p.base.repo.full_name === repo);
    if (pr) {
      const pulls = "pulls/" + pr.number;
      const detail = api(pulls);
      const body = detail.body || "";
      const authors = [detail.user.login];
      const declared = new Set([...body.matchAll(/^Co-author:[ \t]*@([\w-]+)[ \t]*\r?$/gim)].map(m => m[1].toLowerCase()));
      if (declared.size) {
        const reviews = JSON.parse(run("gh", ["api", "--paginate", "--slurp", `repos/${repo}/${pulls}/reviews?per_page=100`])).flat();
        for (const review of reviews) {
          if (review.state === "APPROVED" && review.commit_id === detail.head.sha && declared.has(review.user.login.toLowerCase())
              && !authors.includes(review.user.login)) authors.push(review.user.login);
        }
      }
      const head = detail.head.sha;
      const runs = api("actions/workflows/check.yml/runs?per_page=100&event=pull_request&status=success&head_sha=" + head);
      const check = runs.workflow_runs.filter(r => r.head_sha === head && r.head_branch === detail.head.ref
        && detail.head.repo && r.head_repository?.id === detail.head.repo.id && r.created_at >= detail.created_at && r.created_at <= detail.merged_at
        && (!r.pull_requests.length || r.pull_requests.some(p => p.number === detail.number)))
        .sort((a, b) => a.created_at.localeCompare(b.created_at))[0];
      result = { ...fallback, by: authors[0], authors, accountId: detail.user.id, pr: detail.number, head,
        agent: line(body, "Agent") || fallback.agent, model: line(body, "Model") || fallback.model,
        date: check?.created_at || detail.merged_at, accepted: detail.merged_at,
        basis: check ? "checked submission" : "merged submission", ...(check ? { checked: check.id } : {}) };
    } else {
      const data = api("commits/" + commit);
      result = { ...fallback, by: data.author?.login || null, accountId: data.author?.id || null };
      const models = [...message.matchAll(/^Co-authored-by:[ \t]*(.+?)\s*<[^>]+@(?:anthropic|openai)\.com>/gim)];
      if (!result.model && models.length) result.model = models[0][1].trim();
    }
  } catch (error) {
    // A deployed leaderboard must never silently lose someone's authenticated credit.
    if (process.env.GITHUB_ACTIONS && process.env.GH_TOKEN) throw error;
    console.warn("GitHub receipt unavailable for " + commit + ". Showing local Git evidence.");
    const email = run("git", ["show", "-s", "--format=%ae", commit]);
    fallback.by = email.match(/^(?:\d+\+)?([a-z\d-]+)@users\.noreply\.github\.com$/i)?.[1] || null;
    return fallback;
  }
  mkdirSync(dir, { recursive: true });
  const tmp = file + "." + process.pid;
  writeFileSync(tmp, JSON.stringify(result));
  renameSync(tmp, file);
  return result;
}
