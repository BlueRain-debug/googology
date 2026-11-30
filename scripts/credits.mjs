import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, writeFileSync, renameSync } from "node:fs";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";
import { creditLedger } from "./credit-ledger.mjs";
import { commitIdentity } from "./credit-identity.mjs";
import { priorityEvidence } from "./priority.mjs";
import { competingSubmissions } from "./submissions.mjs";
import { declarationsInHistory, researchCredits } from "./provenance.mjs";

process.chdir(fileURLToPath(new URL("../", import.meta.url)));
const read = file => JSON.parse(readFileSync(file, "utf8"));
const run = (cmd, args) => execFileSync(cmd, args, { encoding: "utf8", maxBuffer: 64 << 20, stdio: ["ignore", "pipe", "inherit"] }).trim();
const graph = read("site/graph.json");
const priority = priorityEvidence(read("credit/priority.json"));
const research = researchCredits(graph, read("site/source-reviews.json").records, read("site/handoffs.json"));
let completeHistory = false;
try { completeHistory = run("git", ["rev-parse", "--is-shallow-repository"]) === "false"; } catch { /* Source archive. */ }
const out = { revision: graph.revision || null, repo: "yhay81/googology", completeHistory, priority, people: [], decls: {}, editions: {}, ...research };
if (completeHistory) {
  const commits = run("sh", ["scripts/credit-graphs.sh"]).split("\n").filter(Boolean);
  function* snapshots() {
    for (const sha of commits) yield read(".lake/credit-history/graphs/" + sha + ".json");
  }
  const receipts = read("credit/receipts.json");
  const archived = ".lake/credit-history/published.json";
  if (existsSync(archived)) {
    for (const [sha, event] of Object.entries(read(archived).editions || {})) {
      const { proofs, numbers, claims, bounds, pairs, examples, base, ...receipt } = event;
      if (sha === receipt.commit && receipt.by) receipts[sha] = receipt;
    }
  }
  const uses = Object.fromEntries(graph.edges.map(e => [e.decl, e.uses || []]));
  const identity = sha => receipts[sha] || (receipts[sha] = commitIdentity(sha));
  const algorithm = createHash("sha256").update(readFileSync("site/model.js")).update(readFileSync("scripts/credit-ledger.mjs")).digest("hex").slice(0, 16);
  const cache = ".lake/credit-history/gains/" + algorithm;
  mkdirSync(cache, { recursive: true });
  function measure(sha, calculate) {
    const file = cache + "/" + sha + ".json";
    if (existsSync(file)) return read(file);
    const gains = calculate(), tmp = file + "." + process.pid;
    writeFileSync(tmp, JSON.stringify(gains));
    renameSync(tmp, file);
    return gains;
  }
  Object.assign(out, creditLedger(snapshots(), graph, identity, uses, measure, competingSubmissions(read("credit/submissions.json"))));
  const lemmas = (graph.lemmas || []).filter(h => !out.decls[h.decl]);
  const resolve = declarationsInHistory([...graph.heads, ...graph.edges, ...lemmas]);
  const pending = new Set(lemmas.map(h => h.decl));
  if (pending.size) {
    const history = run("git", ["log", "--first-parent", "--reverse", "--no-renames", "-p", "-U0", "--format=%x01%H", "--", "Googology"]);
    for (const chunk of history.split("\x01").slice(1)) {
      const [sha, ...lines] = chunk.split("\n");
      let file;
      for (const line of lines) {
        if (line.startsWith("+++ b/")) file = line.slice(6);
        const match = /^\+\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:lemma|theorem)\s+([^\s:({\[]+)/.exec(line);
        if (!match || file?.startsWith("Googology/Claims/")) continue;
        const decl = resolve(match[1], file);
        if (pending.delete(decl)) out.decls[decl] = { ...identity(sha), role: "lemma" };
      }
    }
  }
} else {
  out.about = "Credit history is unavailable in a shallow checkout.";
}
const people = new Map(out.people.map(p => [p.login.toLowerCase(),p]));
function researchCount(login, field, date) {
  if (!login) return;
  const key = login.toLowerCase();
  if (!people.has(key)) people.set(key, { login, numbers: 0, claims: 0, theorems: 0, first: date, last: date });
  const p = people.get(key);
  p[field] = (p[field] || 0) + 1;
  if (date < p.first) p.first = date;
  if (date > p.last) p.last = date;
}
for (const c of Object.values(out.decls)) if (c.role === "lemma") researchCount(c.by, "lemmas", c.date);
for (const r of research.records) {
  for (const login of new Map(r.contributors.map(l => [l.toLowerCase(),l])).values())
    researchCount(login, r.role === "review" ? "reviews" : "handoffs", r.date);
}
out.people = [...people.values()].map(p => ({lemmas: 0, reviews: 0, handoffs: 0, ...p}))
  .sort((a,b) => b.theorems-a.theorems || a.login.localeCompare(b.login));
const file = "site/credits.json", tmp = file + "." + process.pid;
writeFileSync(tmp, JSON.stringify(out));
renameSync(tmp, file);
console.log(`Wrote ${file}: ${Object.keys(out.editions).length} contributions, ${out.people.length} contributors.`);
