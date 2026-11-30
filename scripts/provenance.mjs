import { sourceReviewStatus } from "../site/source-review.js";

// The proof term supplies the lemma references. Review and handoff records supply their
// participants explicitly, including work performed solely by an agent.
export function researchCredits(graph, reviews, notes) {
  const proved = new Set(graph.edges.filter((e) => e.status === "proved").map((e) => e.decl));
  const heads = new Map(graph.heads.map((h) => [h.decl, h]));
  const nodes = new Map(graph.nodes.map((n) => [n.id, n.head]));
  const records = [];
  const checked = new Map();
  const acknowledged = new Map();
  for (const { decl, source, review } of reviews) {
    if (!review) continue;
    const id = "source:" + decl;
    records.push({ id, role: "review", label: source.title, evidence: review.evidence,
      page: heads.has(decl) ? "#/n/" + encodeURIComponent(decl.slice("Googology.".length)) : review.evidence,
      date: review.date, contributors: review.contributors, agent: review.agent || null,
      status: sourceReviewStatus(heads.get(decl), review) });
    checked.set(decl, id);
  }
  for (const note of notes) {
    const id = "handoff:" + note.id;
    records.push({ id, role: "handoff", label: note.title, page: "#/handoff/" + encodeURIComponent(note.id),
      date: note.date, contributors: note.contributors, authoredBy: note.authoredBy, evidence: note.origin.url });
    for (const decl of new Set(note.usedBy || [])) {
      if (!proved.has(decl)) throw new Error(`Handoff ${note.id} credits an unknown or unproved theorem: ${decl}`);
      if (!acknowledged.has(decl)) acknowledged.set(decl, []);
      acknowledged.get(decl).push(id);
    }
  }
  const proofs = {};
  for (const e of graph.edges.filter((e) => proved.has(e.decl))) {
    const sources = [nodes.get(e.lhs), nodes.get(e.rhs)].map((h) => checked.get(h)).filter(Boolean);
    proofs[e.decl] = { lemmas: e.lemmas || [], sourceReviews: [...new Set(sources)], handoffs: acknowledged.get(e.decl) || [] };
  }
  return { records, proofs };
}

// The same short name can be declared in several namespaces. When it is ambiguous,
// only credit an introduction whose fully qualified name or source file identifies it.
export function declarationsInHistory(declarations) {
  const byName = new Map();
  for (const d of new Map(declarations.map((d) => [d.decl, d])).values()) {
    const short = d.decl.split(".").at(-1);
    if (!byName.has(short)) byName.set(short, []);
    byName.get(short).push(d);
  }
  return (name, file) => {
    const options = byName.get(name.split(".").at(-1)) || [];
    if (options.length === 1) return options[0].decl;
    const normalized = name.replace(/^_root_\./, "");
    const qualified = options.filter((d) => normalized.includes(".") && (d.decl === normalized || d.decl === "Googology." + normalized));
    if (qualified.length === 1) return qualified[0].decl;
    const local = options.filter((d) => d.file === file);
    return local.length === 1 ? local[0].decl : null;
  };
}
