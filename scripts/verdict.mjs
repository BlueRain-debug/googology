// Says what a pull request is, from the graph before it and the graph after it.
//
//   node scripts/verdict.mjs --base base.json --head head.json --files changed.txt --wanted wanted.json
//
// There are three answers.
//
//   proof     The pull request only adds proofs about numbers that are already in the register,
//             and at least one comparison is known after it that was not known before. The
//             checker is the whole review.
//   person    Something in it is a matter of judgement: a new number, a changed definition or
//             statement, a claim with a source, a file outside the library. A person reads it.
//   blocked   It defines a number that is not on the list of wanted numbers. Numbers are proposed
//             first. The script ends with status 1.
//
// A comparison is judged by the machine because a proof is either correct or not. Whether a number
// is worth a place in the register is not that kind of question, so a person answers it.
//
// The two graphs are written by scripts/Graph.lean. "meaning" in them is a fingerprint of what a
// definition or a statement means, so a definition that was replaced under an unchanged statement
// is found here.
import { appendFileSync, readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const root = join(dirname(fileURLToPath(import.meta.url)), "..");
const { buildModel } = createRequire(import.meta.url)(join(root, "site", "model.js"));

const arg = (name) => { const i = process.argv.indexOf(`--${name}`); return i === -1 ? null : process.argv[i + 1]; };
const json = (path) => JSON.parse(readFileSync(path, "utf8"));
if (!arg("base") || !arg("head")) { console.error("usage: node scripts/verdict.mjs --base base.json --head head.json [--files changed.txt] [--wanted wanted.json] [--json verdict.json]"); process.exit(2); }

const base = json(arg("base")), head = json(arg("head"));
const files = arg("files") ? readFileSync(arg("files"), "utf8").split("\n").map((s) => s.trim()).filter(Boolean) : [];
const wanted = arg("wanted") ? json(arg("wanted")).wanted : [];
const Mb = buildModel(base), Mh = buildModel(head);

const short = (decl) => decl.replace(/^Googology\./, "");
const code = (s) => "`" + s + "`";
const some = (list, n = 8) => list.slice(0, n).join(", ") + (list.length > n ? ` and ${list.length - n} more` : "");
const plural = (n, one, many) => `${n} ${n === 1 ? one : many}`;

const person = [], blocked = [], gains = [], notes = [];

// The files. Proofs live in the library; everything else decides what counts or what the site says.
const LIBRARY = /^(Googology\/(Catalog|Notation|Claims)\/.+\.lean|Googology\.lean)$/;
const CHECKER = /^(credit\/|scripts\/|\.github\/|Googology\/Graph\/|lakefile\.toml$|lake-manifest\.json$|lean-toolchain$)/;
const WANTED = "site/wanted.json";
const checker = files.filter((f) => CHECKER.test(f)), other = files.filter((f) => !LIBRARY.test(f) && !CHECKER.test(f) && f !== WANTED);
if (checker.length) person.push(`It changes files that decide what counts: ${some(checker.map(code))}.`);
if (other.length) person.push(`It changes files outside the library: ${some(other.map(code))}.`);

// The definitions.
const same = (x, y) => (x.meaning != null && y.meaning != null ? x.meaning === y.meaning : x.code === y.code);
const headsB = new Map(base.heads.map((h) => [h.decl, h])), headsH = new Map(head.heads.map((h) => [h.decl, h]));
const newHeads = head.heads.filter((h) => !headsB.has(h.decl));
const onList = new Map(wanted.map((w) => [w.name, w]));
for (const h of newHeads) {
  const w = onList.get(short(h.decl));
  if (!w) blocked.push(`It defines ${code(short(h.decl))} (${h.title}), which is not on the list of wanted numbers. Propose the number first; a person decides whether it gets a place.`);
  else person.push(`It defines ${code(short(h.decl))} (${h.title}), which is on the list of wanted numbers. A person reads the definition against its source${w.source ? `: ${w.source}` : ""}.`);
  if (w && w.kind && w.kind !== h.kind) notes.push(`The list expects ${code(w.name)} to be a ${w.kind === "fn" ? "function" : "number"}, and the definition is a ${h.kind === "fn" ? "function" : "number"}.`);
}
// The list is not edited by a pull request that defines a number: the site drops an entry once
// its number is defined. A change to the list is a proposal.
if (files.includes(WANTED)) person.push("It changes the list of wanted numbers. A person decides which numbers get a place.");
for (const h of base.heads) {
  const now = headsH.get(h.decl);
  if (!now) person.push(`It removes the definition ${code(short(h.decl))}.`);
  else if (!same(h, now)) person.push(`It changes what ${code(short(h.decl))} means: the definition, or something it is built from.`);
  else if (now.title !== h.title || now.kind !== h.kind) person.push(`It changes the title or the kind of ${code(short(h.decl))}.`);
}

// The numbers in the register. A theorem that mentions a value of a function, or a numeral, that
// was not there puts a new number in.
const newHeadSet = new Set(newHeads.map((h) => h.decl));
const nodesB = new Set([...base.nodes.map((n) => n.id), ...headsB.keys()]);
const newNodes = head.nodes.filter((n) => n.kind === "num" && !nodesB.has(n.id) && !newHeadSet.has(n.head));
if (newNodes.length) person.push(`It puts ${plural(newNodes.length, "number", "numbers")} into the register that ${newNodes.length === 1 ? "was" : "were"} not there: ${some(newNodes.map((n) => n.title))}. A person decides whether ${newNodes.length === 1 ? "it belongs" : "they belong"}.`);

// The theorems.
const edgesB = new Map(base.edges.map((e) => [e.decl, e])), edgesH = new Map(head.edges.map((e) => [e.decl, e]));
const sameStatement = (x, y) => (x.meaning != null && y.meaning != null ? x.meaning === y.meaning : x.rel === y.rel && x.lhs === y.lhs && x.rhs === y.rhs && String(x.params) === String(y.params));
const newProved = [], provedClaims = [];
for (const e of base.edges) {
  const now = edgesH.get(e.decl);
  if (!now) { person.push(`It removes the theorem ${code(short(e.decl))}.`); continue; }
  if (!sameStatement(e, now)) person.push(`It changes what ${code(short(e.decl))} says: the statement, or a definition under it.`);
  else if (e.status === "proved" && now.status !== "proved") person.push(`${code(short(e.decl))} was proved and is not any more.`);
  else if (e.status !== "proved" && now.status === "proved") provedClaims.push(now);
  if ((e.source || null) !== (now.source || null) && now.status !== "proved") person.push(`It changes the source of the claim ${code(short(e.decl))}.`);
}
for (const e of head.edges) {
  if (edgesB.has(e.decl)) continue;
  if (e.status === "proved") newProved.push(e);
  else person.push(`It records the claim ${code(short(e.decl))} without a proof. A person checks the source: ${e.source || "none given"}.`);
}

// The comparisons of numbers. For every pair of numbers of the base: what was known, what is known.
const reps = Mb.classes.map((C) => C[0]);
const inHead = reps.map((n) => Mh.classOf.get(n.id) || null);
const allLit = Mb.classes.map((C) => C.every(Mb.isLit));
const RANK = { open: 0, claimed: 1, proved: 2, same: 2 };
const settled = [];
let settledCount = 0, lost = 0;
for (let i = 0; i < reps.length; i++) {
  if (!inHead[i]) continue;
  for (let j = i + 1; j < reps.length; j++) {
    if (!inHead[j] || (allLit[i] && allLit[j])) continue;
    const was = RANK[Mb.pairState(Mb.classes[i], Mb.classes[j])], is = RANK[Mh.pairState(inHead[i], inHead[j])];
    if (was === 2 && is < 2) lost++;
    if (is === 2 && was < 2) {
      settledCount++;
      if (settled.length < 12) {
        const info = Mh.pairInfo(inHead[i], inHead[j]);
        const line = info.state === "same" ? `${reps[i].title} = ${reps[j].title}` : `${Mh.name(info.lo)} ${info.sym === ">" ? "<" : info.sym === "≥" ? "≤" : info.sym} ${Mh.name(info.hi)}`;
        settled.push(`${line}${was === 1 ? " (was a claim)" : ""}`);
      }
    }
  }
}
if (lost) person.push(`${plural(lost, "comparison that was proved is", "comparisons that were proved are")} not proved after it.`);
if (settledCount) gains.push({ text: `It settles ${plural(settledCount, "comparison", "comparisons")} that no proof settled`, list: settled, more: settledCount - settled.length });

// A proof of < or = between two numbers that were only known to be ≤.
const sharper = [];
for (const e of [...newProved, ...provedClaims]) {
  if (e.rel !== "lt" && e.rel !== "eq") continue;
  const a = Mb.classOf.get(e.lhs), b = Mb.classOf.get(e.rhs);
  if (!a || !b || a === b) continue;
  const was = Mb.pairInfo(a, b);
  if (was.state === "proved" && (was.sym === "≤" || was.sym === "≥")) sharper.push(`${Mb.name(a)} ${e.rel === "lt" ? "<" : "="} ${Mb.name(b)} (was ≤)`);
}
if (sharper.length) gains.push({ text: `It sharpens ${plural(sharper.length, "comparison", "comparisons")}`, list: sharper.slice(0, 12), more: Math.max(0, sharper.length - 12) });

// A new certificate can cover one number or every value of a registered function.
const finite = new Set();
for (const e of [...newProved, ...provedClaims]) {
  if (e.rel === "finite" && Mb.finiteOf(e.lhs)?.status !== "proved") finite.add(e.lhs);
}
if (finite.size) gains.push({ text: "It proves finiteness", list: [...finite].map((id) => {
  const n = Mh.byId.get(id);
  return n.kind === "fn" ? `Every value of ${n.title} is finite` : `${n.title} is finite`;
}), more: 0 });

// The comparisons of functions, and what is known about their growth.
const fnTitle = (h) => h.title;
const fnSettled = [], growth = [];
for (let i = 0; i < Mb.fns.length; i++) {
  const f = Mb.fns[i];
  if (!headsH.has(f.decl)) continue;
  const was = Mb.monoOf.get(f.decl), is = Mh.monoOf.get(f.decl);
  if (is && is !== was && !(was === "strictMono")) growth.push(`${fnTitle(f)} is ${is === "strictMono" ? "strictly increasing" : "never decreasing"}`);
  for (let j = i + 1; j < Mb.fns.length; j++) {
    const g = Mb.fns[j];
    if (!headsH.has(g.decl)) continue;
    const before = Mb.fnPair(f.decl, g.decl), after = Mh.fnPair(f.decl, g.decl);
    if (before.state !== "proved" && after.state === "proved") fnSettled.push(`${headsH.get(after.lo).title} stays below ${headsH.get(after.hi).title}${before.state === "claimed" ? " (was a claim)" : ""}`);
    if (before.state === "proved" && after.state !== "proved") person.push(`The comparison of the functions ${fnTitle(f)} and ${fnTitle(g)} was proved and is not any more.`);
  }
}
if (fnSettled.length) gains.push({ text: `It compares ${plural(fnSettled.length, "pair", "pairs")} of functions that no proof compared`, list: fnSettled.slice(0, 12), more: Math.max(0, fnSettled.length - 12) });
if (growth.length) gains.push({ text: `It proves how ${plural(growth.length, "function grows", "functions grow")}`, list: growth.slice(0, 12), more: Math.max(0, growth.length - 12) });

// The answer.
const added = newProved.length + provedClaims.length;
if (!blocked.length && !person.length && !gains.length) {
  person.push(added
    ? `It adds ${plural(added, "theorem", "theorems")}, and every comparison that follows from ${added === 1 ? "it" : "them"} was already proved. A person decides whether ${added === 1 ? "it is" : "they are"} worth keeping.`
    : "It adds no theorem to the graph. A person decides whether what it changes is worth having.");
}
const verdict = blocked.length ? "blocked" : person.length ? "person" : "proof";
const TITLE = { proof: "Proof only: the checker is the whole review", person: "Needs a person", blocked: "Not accepted as it is" };
const lines = [`## ${TITLE[verdict]}`, ""];
if (verdict === "proof") lines.push("This pull request adds proofs about numbers that are already in the register and changes nothing else. Nothing in it is a matter of judgement.", "");
if (verdict === "blocked") lines.push(...blocked.map((r) => `- ${r}`), "");
if (person.length) {
  if (verdict === "blocked") lines.push("A person would also read this:", "");
  lines.push(...person.map((r) => `- ${r}`), "");
}
for (const g of gains) lines.push(`${g.text}:`, "", ...g.list.map((x) => `- ${x}`), ...(g.more > 0 ? [`- and ${g.more} more`] : []), "");
const theorems = [...newProved, ...provedClaims].map((e) => code(short(e.decl)));
if (theorems.length) lines.push(`Theorems that count after it: ${some(theorems, 20)}.`, "");
if (notes.length) lines.push(...notes.map((n) => `Note: ${n}`), "");
lines.push(`Before: ${Mb.classes.length} numbers, ${Mb.counts.proved} of ${Mb.counts.pairs} pairs proved. After: ${Mh.classes.length} numbers, ${Mh.counts.proved} of ${Mh.counts.pairs} pairs proved.`);
const text = lines.join("\n") + "\n";

console.log(text);
if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, text);
if (process.env.GITHUB_ACTIONS) {
  const oneLine = (s) => s.replace(/%/g, "%25").replace(/\r?\n/g, " ");
  const what = verdict === "proof" ? gains.map((g) => g.text).join(". ") + "." : [...blocked, ...person].join(" ");
  console.log(`::${verdict === "proof" ? "notice" : verdict === "person" ? "warning" : "error"} title=${TITLE[verdict]}::${oneLine(what)}`);
}
if (arg("json")) writeFileSync(arg("json"), JSON.stringify({ verdict, blocked, person, gains, theorems: [...newProved, ...provedClaims].map((e) => e.decl) }, null, 1) + "\n");
process.exit(verdict === "blocked" ? 1 : 0);
