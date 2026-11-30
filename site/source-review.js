// Compare an editorial reading of the source with the definition that Lean exports today.
(function (root) {
  "use strict";

  const hasText = (value) => typeof value === "string" && value.trim().length > 0;
  const webLink = (value) => {
    try { return ["https:", "http:"].includes(new URL(value).protocol); }
    catch { return false; }
  };

  function validateRecord(record) {
    const { decl, source, conventions, review } = record;
    if (!hasText(decl) || !decl.startsWith("Googology.") || decl.length === "Googology.".length || !hasText(source?.title) || !webLink(source.url) ||
        !hasText(source.locator) || !Array.isArray(conventions) || !conventions.length || !conventions.every(hasText)) {
      throw new Error(`Incomplete source or conventions for ${decl}`);
    }
    if (!review) return;
    const { outcome, meaning, date, contributors, agent, evidence, note } = review;
    if (!["checked", "mismatch"].includes(outcome) || !hasText(meaning) || !/^\d+$/.test(meaning) ||
        !/^\d{4}-\d\d-\d\d$/.test(date) || !webLink(evidence) || !hasText(note) ||
        !Array.isArray(contributors) || !contributors.every((c) => typeof c === "string" && /^[a-z\d]+(?:-[a-z\d]+)*$/i.test(c)) ||
        (agent !== undefined && !hasText(agent)) || (!contributors.length && !agent)) {
      throw new Error(`Incomplete source comparison for ${decl}`);
    }
  }

  function sourceReviewStatus(head, review) {
    if (!head) return review ? "missing" : "planned";
    if (!review) return "pending";
    return review.meaning === head.meaning ? review.outcome : "stale";
  }

  function sourceReviewStates(heads, wanted, records) {
    const definitions = new Map(heads.map((h) => [h.decl, h]));
    const candidates = new Map(wanted.map((w) => ["Googology." + w.name, w]));
    const recorded = new Map();
    for (const record of records) {
      validateRecord(record);
      if (recorded.has(record.decl)) throw new Error(`Duplicate source record for ${record.decl}`);
      recorded.set(record.decl, record);
    }

    const targets = new Set([...definitions.keys(), ...candidates.keys(), ...recorded.keys()]);
    return [...targets].map((decl) => {
      const head = definitions.get(decl), candidate = candidates.get(decl), record = recorded.get(decl);
      const review = record?.review || null;
      const status = sourceReviewStatus(head, review);
      const source = record?.source || (candidate?.source ? { title: candidate.source, url: candidate.url || null, locator: null } : null);
      return { decl, title: head?.title || candidate?.title || decl, status, currentMeaning: head?.meaning || null,
        source, conventions: record?.conventions || [], review };
    });
  }

  root.sourceReviewStates = sourceReviewStates;
  if (typeof module !== "undefined" && module.exports) module.exports = { sourceReviewStates, sourceReviewStatus };
})(typeof self !== "undefined" ? self : globalThis);
