// Writes site/credits.json: who added each definition and each theorem, read from the git history.
// Run by scripts/build-site.sh after site/graph.json is written.
//
// A declaration is credited to the author of the commit in which its name first appears. A claim
// that was proved later has two: whoever recorded it under Googology/Claims, and whoever proved it,
// which is the first commit that has the theorem outside Googology/Claims.
//
// A person is named by GitHub login and by nothing else. Names and addresses from the commits are
// never written to the file. A commit whose author has no GitHub login is left without credit.
import { execFileSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const root = join(dirname(fileURLToPath(import.meta.url)), "..");
const site = join(root, "site");
const REPO = "yhay81/googology";
const out = join(site, "credits.json");
const run = (cmd, args) => execFileSync(cmd, args, { cwd: root, encoding: "utf8", maxBuffer: 1 << 30, stdio: ["ignore", "pipe", "ignore"] });
const quiet = (cmd, args) => { try { return run(cmd, args); } catch { return null; } };

const g = JSON.parse(readFileSync(join(site, "graph.json"), "utf8"));
const write = (data) => writeFileSync(out, JSON.stringify({ revision: g.revision || null, ...data }));
const none = (why) => { write({ about: why, people: [], decls: {} }); console.log(`Wrote site/credits.json with no credits: ${why}`); };

if (quiet("git", ["rev-parse", "--is-inside-work-tree"]) == null) { none("Not a git checkout."); process.exit(0); }
if ((quiet("git", ["rev-parse", "--is-shallow-repository"]) || "").trim() === "true") { none("The checkout has no history."); process.exit(0); }

// One pass over the history, oldest commit first. For each name, the first commit that adds a
// line declaring it, anywhere and outside Googology/Claims.
const MARK = "\u0001";
const log = run("git", ["log", "--reverse", "--no-renames", "-p", "-U0", `--format=${MARK}%H%x00%aI%x00%ae%x00%s%x00%b%x00`, "--", "Googology"]);
const DECL = /^\+\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|unsafe)\s+)*(?:theorem|lemma|def|abbrev|instance)\s+([^\s:({\[]+)/;
const commits = new Map(), firstAny = new Map(), firstProved = new Map();
for (const chunk of log.split(MARK).slice(1)) {
  const [sha, date, email, subject, body, diff = ""] = chunk.split("\0");
  commits.set(sha, { sha, date: new Date(date).toISOString(), email, subject, body });
  let file = "";
  for (const line of diff.split("\n")) {
    if (line.startsWith("+++ ")) { file = line.slice(6); continue; }
    const m = DECL.exec(line);
    if (!m) continue;
    const name = m[1].split(".").pop();
    if (!firstAny.has(name)) firstAny.set(name, sha);
    if (!file.startsWith("Googology/Claims/") && !firstProved.has(name)) firstProved.set(name, sha);
  }
}

// The GitHub login of an author: from a GitHub address, or asked of GitHub for one commit of theirs.
const logins = new Map();
const loginOf = (c) => {
  if (logins.has(c.email)) return logins.get(c.email);
  const own = /^(?:\d+\+)?([A-Za-z0-9-]+)@users\.noreply\.github\.com$/.exec(c.email);
  let login = own ? own[1] : null;
  if (!login) login = (quiet("gh", ["api", `repos/${REPO}/commits/${c.sha}`, "--jq", ".author.login // empty"]) || "").trim() || null;
  logins.set(c.email, login);
  return login;
};

// What the commit says about the tool: "Agent:" and "Model:" lines, and co-authors that are models.
const TOOLS = /@(?:anthropic\.com|openai\.com|google\.com|cursor\.com|x\.ai)>$/i;
const toolsOf = (c) => {
  const line = (key) => { const m = new RegExp(`^${key}:\\s*(.+)$`, "im").exec(c.body); return m ? m[1].trim().slice(0, 60) : null; };
  const models = [...c.body.matchAll(/^Co-Authored-By:\s*(.+?)\s*<[^>]*>\s*$/gim)].filter((m) => TOOLS.test(m[0].trim())).map((m) => m[1].trim().slice(0, 60));
  return { agent: line("Agent"), model: line("Model") || models[0] || null };
};
const credit = (sha) => {
  const c = sha && commits.get(sha);
  if (!c) return null;
  const by = loginOf(c);
  if (!by) return null;
  const pr = /\(#(\d+)\)\s*$/.exec(c.subject);
  return { by, date: c.date, commit: c.sha.slice(0, 10), ...toolsOf(c), ...(pr ? { pr: Number(pr[1]) } : {}) };
};

const last = (decl) => decl.split(".").pop();
const decls = {}, people = new Map();
const person = (login) => { if (!people.has(login)) people.set(login, { login, theorems: 0, numbers: 0, claims: 0, first: null, last: null }); return people.get(login); };
const count = (c, field) => {
  if (!c) return;
  const p = person(c.by);
  p[field]++;
  if (!p.first || c.date < p.first) p.first = c.date;
  if (!p.last || c.date > p.last) p.last = c.date;
};
for (const h of g.heads) {
  const c = credit(firstAny.get(last(h.decl)));
  if (c) decls[h.decl] = { ...c, role: "defined" };
  count(c, "numbers");
}
for (const e of g.edges) {
  const name = last(e.decl), stated = firstAny.get(name);
  if (e.status === "proved") {
    const proved = firstProved.get(name) || stated;
    const c = credit(proved);
    if (c) decls[e.decl] = { ...c, role: "proved" };
    count(c, "theorems");
    if (stated && stated !== proved) { const r = credit(stated); if (r && decls[e.decl]) decls[e.decl].recorded = { by: r.by, date: r.date }; count(r, "claims"); }
  } else {
    const c = credit(stated);
    if (c) decls[e.decl] = { ...c, role: "recorded" };
    count(c, "claims");
  }
}

const list = [...people.values()].sort((a, b) => b.theorems - a.theorems || b.numbers - a.numbers || a.login.localeCompare(b.login));
write({
  about: "Who added each definition and theorem of https://github.com/" + REPO + ", read from its git history. People are named by GitHub login. \"role\" is defined, proved or recorded (a claim with its source, not proved yet).",
  repo: REPO, people: list, decls,
});
console.log(`Wrote site/credits.json: ${Object.keys(decls).length} of ${g.heads.length + g.edges.length} declarations credited, to ${list.length} people.`);
