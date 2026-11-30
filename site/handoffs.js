// Curated research notes are evidence for the next contributor. They do not add graph edges.
(function (root) {
  "use strict";
  const labels = {
    "source-review": "Source review",
    "failed-method": "Method did not establish the target",
    "inconclusive-computation": "Inconclusive computation",
    counterexample: "Counterexample to the stated claim",
  };
  const issueBase = "https://github.com/yhay81/googology/issues/new";
  const repoCode = "https://github.com/yhay81/googology/blob/main/";
  const page = (id) => "#/handoff/" + encodeURIComponent(id);

  function issueUrl(project, stage) {
    const url = new URL(issueBase);
    url.searchParams.set("template", "research-handoff.yml");
    url.searchParams.set("title", `Research handoff: ${project} — `);
    url.searchParams.set("project", project);
    if (stage) url.searchParams.set("stage", stage);
    return url.href;
  }

  function attach(projects, notes, revision) {
    const byName = new Map(projects.map((p) => [p.name, { ...p, handoffs: [], handoffIssue: issueUrl(p.name) }]));
    const ids = new Set();
    for (const note of notes) {
      const reject = (why) => { throw new Error(`Handoff ${note.id || "(unnamed)"}: ${why}`); };
      const project = byName.get(note.project);
      if (!project || !project.stages.some((s) => s.id === note.stage)) reject("unknown research project or stage");
      if (!note.id?.startsWith(project.name + "-") || !/^[A-Za-z0-9]+(?:-[a-z0-9]+)+$/.test(note.id) || ids.has(note.id)) reject("invalid or duplicate ID");
      if (!Object.hasOwn(labels, note.outcome)) reject("unknown outcome");
      for (const field of ["title", "date", "scope", "method", "finding", "nextLemma", "authoredBy"]) {
        if (typeof note[field] !== "string" || !note[field].trim()) reject(`missing ${field}`);
      }
      if (!/^\d{4}-\d{2}-\d{2}$/.test(note.date)) reject("expected an ISO date");
      if (!Array.isArray(note.contributors) || note.contributors.some((c) => typeof c !== "string" || !/^[a-z\d]+(?:-[a-z\d]+)*$/i.test(c))) reject("invalid GitHub contributors");
      if (note.usedBy != null && (!Array.isArray(note.usedBy) || note.usedBy.some((d) => typeof d !== "string" || !d.startsWith("Googology.")))) reject("invalid usedBy theorem names");
      if (!Array.isArray(note.evidence) || !note.evidence.length) reject("missing evidence");
      const link = (ref) => {
        if (!ref?.label?.trim() || !/^https?:\/\//i.test(ref.url || "") || !URL.canParse(ref.url)) reject("expected an evidence label and HTTP(S) URL");
        const url = /^[a-f0-9]{40}$/.test(revision || "") && ref.url.startsWith(repoCode) ? ref.url.replace("/blob/main/", `/blob/${revision}/`) : ref.url;
        return { ...ref, url };
      };
      const item = { ...note, origin: link(note.origin), evidence: note.evidence.map(link), page: page(note.id) };
      if (note.outcome === "counterexample") {
        if (!note.witness?.trim()) reject("a counterexample needs a concrete witness");
        item.verification = link(note.verification);
      }
      if (note.outcome === "inconclusive-computation" && !note.searchScope?.trim()) reject("a computation needs its search scope and stopping condition");
      ids.add(note.id);
      project.handoffs.push(item);
    }
    return [...byName.values()];
  }

  const api = { labels, page, issueUrl, attach };
  root.researchHandoffs = api;
  if (typeof module !== "undefined" && module.exports) module.exports = api;
})(typeof self !== "undefined" ? self : globalThis);
