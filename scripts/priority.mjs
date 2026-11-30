// Each correction appends an evidence record. Its predecessor remains in the archive.
export function priorityEvidence(records) {
  const seen = new Map(), kinds = new Set(["statement", "proof outline", "proof", "independent proof"]);
  for (const record of records) {
    const { id, decl, meaning, kind, authors, published, reviewed, reviewer, locator, title, url, supersedes } = record;
    if (!id || seen.has(id) || !decl || !meaning || !kinds.has(kind) || !Array.isArray(authors) || !authors.length ||
        !authors.every(s => typeof s === "string" && s.trim()) || !/^\d{4}(-\d{2}(-\d{2})?)?$/.test(published) ||
        !/^\d{4}-\d{2}-\d{2}$/.test(reviewed) || !reviewer || !locator || !title || !/^https?:$/.test(new URL(url).protocol))
      throw new Error("Invalid priority evidence: " + id);
    if (supersedes && (seen.get(supersedes)?.decl !== decl || seen.get(supersedes)?.meaning !== meaning))
      throw new Error("Unknown preceding evidence for " + id);
    seen.set(id, record);
  }
  return records;
}
