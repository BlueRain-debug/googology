// A reading list for a comparison, drawn from the proved edges and their Lean proof terms.
(function (root) {
  "use strict";

  function proofBriefs(model, base = "") {
    const helpers = new Map((model.g.lemmas || []).map((h) => [h.decl, h]));
    const pairPage = (a, b) => base + model.pairHref(a, b);
    const numeric = (e) => e.status === "proved" && ["lt", "le", "eq"].includes(e.rel);
    const heads = (C) => new Set(C.map((n) => n.head).filter(Boolean));
    const representative = (C) => C[0].id;

    // Only recommend an internal lemma if Lean found it in the proof of a relevant theorem.
    function readingList(edges) {
      const proved = [...new Set(edges)].filter((e) => e?.status === "proved");
      const lemmas = new Map();
      for (const e of proved) for (const decl of e.lemmas || []) {
        const h = helpers.get(decl);
        if (!h?.file || !h.line) continue;
        if (!lemmas.has(decl)) {
          const source = model.g.revision
            ? `https://github.com/yhay81/googology/blob/${model.g.revision}/${h.file}#L${h.line}-L${h.endLine || h.line}` : null;
          lemmas.set(decl, { decl, type: h.type, file: h.file, line: h.line, source, usedBy: [] });
        }
        lemmas.get(decl).usedBy.push(e.decl);
      }
      return [...lemmas.values()].slice(0, 8);
    }

    function leg(a, b) {
      const info = model.pairInfo(a, b);
      if (info.lo && info.lo !== a && info.sym !== "=") return null;
      const proved = info.state === "proved";
      return { lhs: representative(a), rhs: representative(b), status: proved ? "proved" : "to-prove",
        relation: proved ? info.sym : "≤", page: pairPage(a, b),
        theorems: proved ? [...new Set(model.stepsOf(info).map((s) => s.decl).filter(Boolean))] : [] };
    }

    function pair(A, B, claimRelation) {
      // A declaration can be stronger than the best proved comparison on the pair.
      // A claim brief must target its exact direction and relation.
      const info = claimRelation
        ? { state: "claimed", lo: A, hi: B, sym: { lt: "<", eq: "=", le: "≤" }[claimRelation], strict: claimRelation === "lt" }
        : model.pairInfo(A, B);
      const routes = [], seen = new Set(), supporting = [];
      const addRoute = (a, bridge, b) => {
        if (!bridge || bridge === a || bridge === b || seen.has(bridge)) return;
        const steps = [leg(a, bridge), leg(bridge, b)];
        if (steps.some((s) => !s) || !steps.some((s) => s.status === "proved")) return;
        if (info.state === "claimed" && info.strict && !steps.some((s) => s.relation === "<")) {
          for (const step of steps) if (step.status === "to-prove") step.relation = "<";
        }
        const relation = steps.some((s) => s.relation === "<") ? "<" : "≤";
        if (claimRelation === "lt" && relation !== "<") return;
        seen.add(bridge);
        routes.push({ via: representative(bridge), steps,
          conclusion: { lhs: representative(a), relation, rhs: representative(b),
            status: steps.every((s) => s.status === "proved") ? "proved" : "conditional", page: pairPage(a, b) } });
        for (const step of steps) for (const d of step.theorems) supporting.push(model.edgeOf.get(d));
      };
      if (info.state === "proved") {
        const path = model.stepsOf(info);
        supporting.push(...path.map((s) => model.edgeOf.get(s.decl)));
        for (const step of path) {
          if (routes.length >= 1) break;
          addRoute(info.lo, model.classOf.get(step.to), info.hi);
        }
        return { routes, relatedTheorems: [], lemmas: readingList(supporting) };
      } else if (info.state === "open" || (info.state === "claimed" && info.sym !== "=")) {
        // Either orientation can be useful for an open pair. A missing leg is a sufficient
        // target to explore; no preferred direction or claim of truth is inferred from it.
        const directions = info.state === "claimed" ? [[info.lo, info.hi]] : [[A, B], [B, A]];
        for (const [a, b] of directions) {
          const above = model.nearestAbove(a), below = model.nearestBelow(b);
          const before = routes.length;
          for (const c of [...above.slice(0, 3), ...below.slice(0, 3)]) {
            addRoute(a, c, b);
            if (routes.length - before >= 2) break;
          }
        }
      }

      // A proof about the same two functions or named numbers at another argument
      // can still help when there is no intermediate value in the current register.
      const left = heads(A), right = heads(B);
      const analogous = new Set();
      for (const h of left) for (const e of model.edgesOfHead(h)) {
        if (!numeric(e)) continue;
        const x = model.byId.get(e.lhs)?.head, y = model.byId.get(e.rhs)?.head;
        if ((left.has(x) && right.has(y)) || (left.has(y) && right.has(x))) analogous.add(e);
      }
      const nearby = [...analogous].slice(0, 3);
      for (const C of [A, B]) {
        for (const d of [model.nearestBelow(C)[0], model.nearestAbove(C)[0]].filter(Boolean)) {
          const step = model.stepsOf(model.pairInfo(C, d)).find((s) => s.decl);
          if (step) nearby.push(model.edgeOf.get(step.decl));
        }
      }
      const related = [...new Set(nearby)].filter((e) => e?.status === "proved");
      return { routes, relatedTheorems: related.map((e) => e.decl), lemmas: readingList([...supporting, ...related]) };
    }

    function functions(f, g) {
      const left = model.valuesOfHead(f.decl), right = model.valuesOfHead(g.decl);
      const at = new Map(right.map((v) => [String(v.natArg), v]));
      const examples = [], related = [], seen = new Set();
      function sample(v, w) {
        if (!v || !w || examples.length === 3) return;
        const A = model.classOf.get(v.id), B = model.classOf.get(w.id);
        if (A === B) {
          // Equal values share one class; the pair page accepts only distinct classes.
          // The exact declaration is a usable evidence link in either orientation.
          const eq = model.edgesOfHead(v.head).find((e) => e.rel === "eq" && e.status === "proved"
            && ((e.lhs === v.id && e.rhs === w.id) || (e.rhs === v.id && e.lhs === w.id)));
          if (!eq || seen.has(eq.decl)) return;
          seen.add(eq.decl);
          examples.push({ lhs: v.id, relation: "=", rhs: w.id,
            page: base + "#/t/" + encodeURIComponent(eq.decl.replace(/^Googology\./, "")), theorems: [eq.decl] });
          related.push(eq);
          return;
        }
        const page = pairPage(A, B), info = model.pairInfo(A, B);
        if (seen.has(page) || info.state !== "proved") return;
        seen.add(page);
        examples.push({ lhs: v.id, relation: info.sym, rhs: w.id, page });
        related.push(...model.stepsOf(info).map((s) => model.edgeOf.get(s.decl)));
      }
      for (const v of left) sample(v, at.get(String(v.natArg)));
      for (const e of model.edgesOfHead(f.decl).filter(numeric)) {
        const x = model.byId.get(e.lhs), y = model.byId.get(e.rhs);
        if (x?.head === f.decl && y?.head === g.decl) sample(x, y);
        if (y?.head === f.decl && x?.head === g.decl) sample(y, x);
      }
      for (const x of left.slice(0, 3)) for (const y of right.slice(0, 3)) sample(x, y);
      for (const h of [f, g]) related.push(...model.edgesOfHead(h.decl)
        .filter((e) => ["strictMono", "mono", "leFrom", "leAffine"].includes(e.rel)));
      return { examples, lemmas: readingList(related) };
    }

    // Curators can pick worked examples by endpoint. Their statements, intermediate
    // values and sources are always regenerated; a missing proof drops the example.
    function worked() {
      const pairs = [["Googology.pent3 12", "Googology.tridecal"]];
      return pairs.flatMap(([lhs, rhs]) => {
        const a = model.classOf.get(lhs), b = model.classOf.get(rhs);
        if (!a || !b || model.pairState(a, b) !== "proved") return [];
        return [{ lhs, rhs, page: pairPage(a, b), brief: pair(a, b) }];
      });
    }
    return { pair, functions, worked };
  }
  root.proofBriefs = proofBriefs;
  if (typeof module !== "undefined" && module.exports) module.exports = { proofBriefs };
})(typeof self !== "undefined" ? self : globalThis);
