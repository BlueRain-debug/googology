import { buildModel } from "../site/model.js";
import { createHash } from "node:crypto";

const allowed = new Set(["propext", "Classical.choice", "Quot.sound"]);
const proved = e => e.status === "proved" && (e.axioms || []).every(a => allowed.has(a));
const comparable = new Set(["lt", "le", "eq"]);
const meaningChanged = (a, b) => a?.meaning && b?.meaning && a.meaning !== b.meaning;

// Use the equivalence classes that existed before acceptance. A new definition or
// function argument cannot earn points merely by introducing new pairs to compare.
export function settlement(before, after, stable) {
  const overlap = [];
  for (const old of before.classes) {
    const n = old.find(v => stable(v) && after.classOf.has(v.id));
    if (n) overlap.push({ old, now: after.classOf.get(n.id), lit: old.every(before.isLit) });
  }
  let total = 0;
  const examples = [];
  for (let i = 0; i < overlap.length; i++) {
    const a = overlap[i];
    for (let j = 0; j < i; j++) {
      const b = overlap[j];
      if (a.lit && b.lit || before.leq(a.old, b.old, false) || before.leq(b.old, a.old, false)) continue;
      if (after.leq(a.now, b.now, false) || after.leq(b.now, a.now, false)) {
        total++;
        if (examples.length < 5) examples.push([a.old[0].id, b.old[0].id]);
      }
    }
  }
  return { total, examples };
}

// A registered direct theorem sets a record if its endpoint reaches the frontier
// and improves an existing comparable bound, or gives a number its first bound.
function boundRecords(before, after, edge, stable) {
  if (!comparable.has(edge.rel)) return [];
  const records = [];
  function check(target, limit, side) {
    const a = before.classOf.get(target), b = before.classOf.get(limit);
    const x = after.classOf.get(target), y = after.classOf.get(limit);
    if (!a || !x || !y || !stable(before.byId.get(target)) || after.byId.get(target)?.lit != null) return;
    const upper = side === "upper";
    const neighbours = (m, c) => upper ? m.nearestAbove(c) : m.nearestBelow(c);
    if (x !== y && !neighbours(after, x).includes(y)) return;
    const prior = neighbours(before, a);
    if (b && a === b) return;
    const already = b && (upper ? before.leq(a, b) : before.leq(b, a));
    if (already) {
      const previous = before.pairInfo(a, b);
      if (edge.rel !== "eq" && (edge.rel !== "lt" || previous.strict)) return;
      records.push({ target, limit, side, kind: edge.rel === "eq" ? "exact" : "strict", previous: [limit], decl: edge.decl });
      return;
    }
    const improved = prior.filter(c => {
      const old = after.classOf.get(c[0].id);
      return old && old !== y && (upper ? after.below(y, old, false) : after.below(old, y, false));
    });
    if (!prior.length || improved.length) records.push({ target, limit, side,
      kind: prior.length ? "tighter" : "first", previous: improved.map(c => c[0].id), decl: edge.decl });
  }
  check(edge.lhs, edge.rhs, "upper");
  check(edge.rhs, edge.lhs, "lower");
  if (edge.rel === "eq") { check(edge.lhs, edge.rhs, "lower"); check(edge.rhs, edge.lhs, "upper"); }
  return records;
}

export function creditLedger(snapshots, current, identity, uses, measure = (_rev, calculate) => calculate(), competing = []) {
  const editions = {}, results = new Map(), definitions = new Map(), versions = new Map();
  const introduced = new Map();
  let previous, priorEdges = new Map(), priorHeads = new Map(), lastKeys = new Map();
  let keys = new Map();
  function first(a, b) {
    if (!a || (b.checked && Date.parse(b.date) < Date.parse(a.date))) return b;
    if (a.checked && b.checked && Date.parse(a.date) === Date.parse(b.date) && a.commit !== b.commit &&
        !(a.simultaneous || []).some(s => s.commit === b.commit)) {
      return { ...a, simultaneous: [...(a.simultaneous || []), b] };
    }
    return a;
  }
  const candidates = new Map();
  for (const c of competing) {
    const key = c.decl + "/" + c.meaning;
    if (!candidates.has(key)) candidates.set(key, []);
    candidates.get(key).push(c);
  }
  for (const graph of snapshots) {
    const rev = graph.revision, nextHeads = new Map(graph.heads.map(h => [h.decl, h]));
    const changedHeads = new Set();
    for (const h of graph.heads) {
      const old = priorHeads.get(h.decl);
      if (!old || meaningChanged(old, h)) {
        versions.set(h.decl, rev);
        changedHeads.add(h.decl);
      }
    }
    const event = { commit: rev, base: previous?.revision || null, proofs: [], numbers: [], claims: [], bounds: [], pairs: 0, examples: [] };
    let person;
    const who = () => person || (person = identity(rev));
    for (const h of graph.heads) {
      if (changedHeads.has(h.decl)) {
        definitions.set(h.decl, { ...who(), role: "defined" });
        event.numbers.push(h.decl);
      }
    }
    const nodeHeads = new Map(graph.nodes.map(n => [n.id, n.head]));
    const endpoint = id => [id, versions.get(nodeHeads.get(id)) || null];
    const newEdges = [];
    keys = new Map();
    for (const e of graph.edges) {
      const ends = [endpoint(e.lhs), endpoint(e.rhs)];
      if (e.rel === "eq" && e.lhs > e.rhs) ends.reverse();
      const shape = JSON.stringify([e.rel, (e.params || []).map(String), ...ends]);
      let key = shape;
      const old = priorEdges.get(e.decl), last = lastKeys.get(e.decl);
      if (last && last.shape === key) {
        if (meaningChanged(old, e)) key += ":" + rev;
        else key = last.key;
      }
      keys.set(e.decl, { key, shape });
      if (!results.has(key)) results.set(key, { id: createHash("sha256").update(key).digest("hex") });
      const result = results.get(key);
      if (proved(e)) {
        if (!old || !proved(old) || last?.key !== key) introduced.set(e.decl, { ...who(), decl: e.decl });
        if (!result.proof) {
          result.proof = { ...who(), role: "proved", decl: e.decl };
          event.proofs.push(e.decl);
          newEdges.push(e);
        } else if (!old || !proved(old) || last?.key !== key) {
          result.proof = first(result.proof, { ...who(), role: "proved", decl: e.decl });
        }
        for (const alternative of candidates.get(e.decl + "/" + e.meaning) || []) result.proof = first(result.proof, alternative);
      } else if (!result.claim && e.source) {
        result.claim = { ...who(), role: "recorded", source: e.source, decl: e.decl };
        event.claims.push(e.decl);
      }
    }
    if (previous && newEdges.length) Object.assign(event, measure(rev, () => {
      const before = buildModel(previous), after = buildModel(graph);
      const stable = n => !changedHeads.has(n.head);
      const gains = settlement(before, after, stable);
      return { pairs: gains.total, examples: gains.examples, bounds: newEdges.flatMap(e => boundRecords(before, after, e, stable)) };
    }));
    if (person) editions[rev] = { ...person, ...event };
    previous = graph;
    priorEdges = new Map(graph.edges.map(e => [e.decl, e]));
    priorHeads = nextHeads;
    lastKeys = keys;
  }

  const decls = {}, people = new Map(), firsts = [], recorded = new Set();
  function count(c, field) {
    if (!c?.by) return;
    const team = [c, ...(c.simultaneous || [])].flatMap(s => s.authors || [s.by]);
    for (const [key, login] of new Map(team.map(l => [l.toLowerCase(), l]))) {
      if (!people.has(key)) people.set(key, { login, theorems: 0, numbers: 0, claims: 0, first: c.date, last: c.date });
      const p = people.get(key);
      if (field) p[field]++;
      if (c.date < p.first) p.first = c.date;
      if (c.date > p.last) p.last = c.date;
    }
  }
  for (const h of current.heads) {
    const c = definitions.get(h.decl);
    if (c && priorHeads.has(h.decl) && !meaningChanged(priorHeads.get(h.decl), h)) { decls[h.decl] = c; count(c, "numbers"); }
  }
  for (const e of current.edges) {
    const old = priorEdges.get(e.decl), result = results.get(keys.get(e.decl)?.key);
    if (!old || !result || meaningChanged(old, e) || old.status !== e.status) continue;
    const credit = proved(e) ? result.proof : result.claim;
    if (!credit) continue;
    decls[e.decl] = { ...credit, result: result.id, uses: (uses[e.decl] || []).filter(name => name !== e.decl) };
    const filed = introduced.get(e.decl);
    if (proved(e) && filed && (filed.commit !== credit.commit || filed.decl !== credit.decl)) decls[e.decl].filed = filed;
    if (result.claim && !recorded.has(result)) { recorded.add(result); count(result.claim, "claims"); }
    if (proved(e) && result.claim) decls[e.decl].recorded = result.claim;
  }
  for (const result of results.values()) {
    if (!result.proof) continue;
    const c = result.proof;
    firsts.push({ id: result.id, decl: c.decl, commit: c.commit,
      ...(c.simultaneous ? { simultaneous: c.simultaneous.map(s => ({ commit: s.commit, decl: s.decl })) } : {}) });
    count(result.proof, "theorems");
  }
  for (const c of [...Object.values(editions), ...competing]) count(c);
  return { editions, decls, firsts, submissions: competing, people: [...people.values()].sort((a,b) => b.theorems-a.theorems || a.login.localeCompare(b.login)) };
}
