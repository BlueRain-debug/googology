// Writes a synthetic graph.json to standard output: n named numbers and a few functions, with a
// hidden true order, and proved edges, claims and equalities that all respect it. It is for seeing
// how the site holds up with many more numbers than the library has today.
//
//   node scripts/stress-graph.mjs 2000 > site/stress.json
//   python3 -m http.server 8765 --directory site      # then open /?graph=stress.json
//
// The file name must match stress*.json: those are ignored by git and are not deployed.
const n = Number(process.argv[2] || 2000), seed = Number(process.argv[3] || 1);
let s = seed >>> 0;
const rnd = () => { s = (s + 0x6d2b79f5) >>> 0; let t = s; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const int = (k) => Math.floor(rnd() * k);
const A = ["Mega", "Giga", "Tera", "Hyper", "Ultra", "Omni", "Grand", "Tri", "Tetra", "Penta", "Hexa", "Meta", "Xeno", "Kilo", "Super", "Arch"];
const Bn = ["gol", "plex", "tri", "dex", "gong", "thrum", "peta", "ol", "ion", "zoid", "tope", "gar", "bolt", "minex", "crat", "duke"];
const heads = [], nodes = [], edges = [], derived = [];
const doc = (t) => `${t} is a number made for a test. It stands in for a real definition, with a description of about this length, so that the size of the file is realistic. The name was drawn at random.`;
// Every item has a hidden value; a bigger value is a bigger number.
const items = [];
const FAMILIES = Math.max(3, Math.round(n / 40));
const used = new Set();
for (let i = 0; i < n; i++) {
  let title;
  do { title = A[int(A.length)] + Bn[int(Bn.length)] + (rnd() < 0.5 ? Bn[int(Bn.length)] : "") + (rnd() < 0.7 ? "-" + (1 + int(999)) : ""); } while (used.has(title));
  used.add(title);
  const decl = `Googology.Stress.x${i}`;
  heads.push({ decl, title, kind: "num", doc: doc(title), module: `Googology.Stress.Family${i % FAMILIES}`, file: "Googology/Stress.lean", line: 10 + 4 * i, endLine: 12 + 4 * i, code: `/-- ${doc(title)} -/\n@[googol_node "${title}"]\nnoncomputable def x${i} : Num := ((${i} : ℕ) : ℕ∞)` });
  nodes.push({ id: decl, title, kind: "num", head: decl, natArg: null, lit: null });
  items.push({ id: decl, v: (i + 1) * 1000 });
}
const F = Math.max(2, Math.round(n / 250));
for (let k = 0; k < F; k++) {
  const decl = `Googology.Stress.f${k}`, title = `F_${k}`;
  heads.push({ decl, title: `${title}(n)`, kind: "fn", doc: doc(title), module: "Googology.Stress", file: "Googology/Stress.lean", line: 1, endLine: 3, code: `@[googol_node "${title}({})"]\nnoncomputable def f${k} : Fn := fun n => ((n : ℕ) : ℕ∞)` });
  nodes.push({ id: decl, title: `${title}(n)`, kind: "fn", head: decl, natArg: null, lit: null });
  const mono = `Googology.Stress.f${k}_strictMono`;
  edges.push({ decl: mono, rel: "strictMono", params: [], lhs: decl, rhs: decl, status: "proved", source: null, axioms: ["propext"], doc: null, module: "Googology.Stress", file: "Googology/Stress.lean", line: 4, endLine: 6, code: `@[googol_edge]\ntheorem f${k}_strictMono : StrictMono f${k} := fun _ _ h => Nat.cast_lt.mpr h` });
  const vals = 4 + int(20);
  let prev = null;
  for (let a = 1; a <= vals; a++) {
    const id = `${decl} ${a}`;
    nodes.push({ id, title: `${title}(${a})`, kind: "num", head: decl, natArg: a, lit: null });
    items.push({ id, v: Math.floor(((a - 0.5 + k / F) / (vals + 1)) * n * 1000) + 1 + k });
    if (prev) derived.push({ lhs: prev, rhs: id, rel: "lt", from: mono, status: "proved" });
    prev = id;
  }
}
for (const v of [4, 27, 256, 65536, 7625597484987]) { nodes.push({ id: String(v), title: String(v), kind: "num", head: null, natArg: null, lit: v }); items.push({ id: String(v), v: v > 1000 ? 500 + (v % 400) : v, lit: true }); }
items.filter((x) => x.lit).sort((a, b) => Number(a.id) - Number(b.id)).forEach((x, i) => (x.v = i + 1));
let ec = 0;
const edge = (lo, hi, rel, status) => {
  const name = `Googology.Stress.t${ec++}`;
  edges.push({ decl: name, rel, params: [], lhs: lo.id, rhs: hi.id, status, source: status === "claimed" ? "A test source, 2026" : null, axioms: status === "claimed" ? ["sorryAx"] : ["propext", "Classical.choice", "Quot.sound"], doc: `A comparison made for a test.`, module: "Googology.Stress", file: "Googology/Stress.lean", line: 100 + 3 * ec, endLine: 102 + 3 * ec, code: `/-- A comparison made for a test. -/\n@[googol_edge]\ntheorem t${ec} : a ${rel === "lt" ? "<" : rel === "eq" ? "=" : "≤"} b := ${status === "claimed" ? "sorry" : "Nat.cast_lt.mpr (by decide)"}` });
};
const sorted = [...items].sort((a, b) => a.v - b.v);
const m = sorted.length;
// Equalities first, so that no later edge can contradict them. Then a backbone through a third
// of the items, local links, a few long ones, and claims.
for (let i = 0; i < m / 60; i++) {
  const a = int(m - 1);
  if (sorted[a].lit || sorted[a + 1].lit) continue;
  sorted[a + 1].v = sorted[a].v;
  edge(sorted[a], sorted[a + 1], "eq", rnd() < 0.2 ? "claimed" : "proved");
}
const rel = (x, y, p) => (x.v === y.v ? "le" : rnd() < p ? "lt" : "le");
let last = null;
for (const x of sorted) if (!x.lit && rnd() < 0.34) { if (last) edge(last, x, rel(last, x, 0.8), "proved"); last = x; }
for (let i = 0; i < m * 0.9; i++) {
  const a = int(m), b = Math.min(m - 1, a + 1 + int(rnd() < 0.85 ? 12 : m / 4));
  if (a === b || (sorted[a].lit && sorted[b].lit)) continue;
  edge(sorted[a], sorted[b], rel(sorted[a], sorted[b], 0.7), rnd() < 0.06 ? "claimed" : "proved");
}
const families = Array.from({ length: FAMILIES }, (_, k) => ({ module: `Googology.Stress.Family${k}`, file: `Googology/Stress/Family${k}.lean`, doc: `# The ${A[k % A.length].toLowerCase()} numbers, part ${k + 1}\n\nA family made for a test. It stands in for one file of the library.` }));
families.push({ module: "Googology.Stress", file: "Googology/Stress.lean", doc: "# Test functions" });
const g = { lean: "Lean (version 4.36.0, synthetic)", families, heads, nodes, edges, derived, contradictions: [] };
process.stdout.write(JSON.stringify(g));
