// One research plan for readers and agents. Literature describes the goal;
// progress comes from the current graph or a maintainer-reviewed model.
(function (root) {
  "use strict";

  function researchProjects(model, wanted) {
    return wanted.filter((w) => w.research).map((w) => {
      const plan = w.research;
      const decl = "Googology." + w.name;
      const head = model.headOf.get(decl);
      const definition = head?.kind === w.kind ? { status: "defined", href: "#/n/" + encodeURIComponent(w.name), label: head.decl } : null;
      const finite = definition && model.finiteOf(decl);
      const finiteness = finite ? {
        status: finite.status, href: "#/t/" + encodeURIComponent(finite.decl.replace(/^Googology\./, "")), label: finite.decl,
      } : null;
      const { lhs, rel, rhs } = plan.comparison;
      const a = model.classOf.get(lhs), b = model.classOf.get(rhs);
      let comparison = null;
      if (definition && a && b) {
        const info = model.pairInfo(a, b);
        const matches = info.sym === rel || (rel === "≤" && ["<", "="].includes(info.sym));
        if (matches) {
          let href = model.pairHref(a, b);
          if (a === b) {
            const equality = model.g.edges.find((e) => e.rel === "eq" && e.status === "proved"
              && ((e.lhs === lhs && e.rhs === rhs) || (e.lhs === rhs && e.rhs === lhs)));
            href = equality ? "#/t/" + encodeURIComponent(equality.decl.replace(/^Googology\./, "")) : definition.href;
          }
          comparison = { status: info.state === "same" ? "proved" : info.state, href, label: "Comparison" };
        }
      }

      const stages = [];
      function add(id, title, contribution, after, evidence) {
        const waitingFor = after.filter((required) => !stages.find((s) => s.id === required).complete);
        const complete = !!evidence && ["defined", "proved", "reviewed", "implemented"].includes(evidence.status);
        stages.push({ id, title, contribution, after, waitingFor, complete,
          status: evidence?.status || (waitingFor.length ? "waiting" : "ready"), evidence });
      }
      const formalModel = plan.model.reviewed
        ? { status: "reviewed", href: plan.model.reviewed, label: "Reviewed model" }
        : definition && { status: "implemented", href: definition.href, label: "Registered definition" };
      add("model", "Formal model", plan.model.work, [], formalModel);
      add("definition", "Register the definition", plan.definition, ["model"], definition);
      add("finite", "Prove finiteness", plan.finite, ["definition"], finiteness);
      add("comparison", "Prove a first comparison", plan.comparison.work, ["definition"], comparison);

      return { name: w.name, title: w.title, source: w.source, url: w.url, stages };
    });
  }
  root.researchProjects = researchProjects;
  if (typeof module !== "undefined" && module.exports) module.exports = { researchProjects };
})(typeof self !== "undefined" ? self : globalThis);
