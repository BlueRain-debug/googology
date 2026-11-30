// The public credit index is sufficient to reproduce every number in the standings.
(function (root) {
  "use strict";
  const authorsOf = c => !c?.by ? [] : [...new Map([c, ...(c.simultaneous || [])]
    .flatMap(s => s.authors || [s.by]).map(login => [login.toLowerCase(), login])).values()];
  const inMonth = (c, month) => !month || (c.accepted || c.date || "").startsWith(month);
  const resultId = (c, decl) => c.result || c.commit + "/" + (c.decl || decl);

  function proofStandings(credits, month) {
    const rows = new Map();
    function row(login) {
      const key = login.toLowerCase();
      if (!rows.has(key)) rows.set(key, { login, pairs: 0, firsts: 0, reuse: 0, bounds: 0 });
      return rows.get(key);
    }
    for (const event of Object.values(credits.editions || {})) {
      if (!inMonth(event, month)) continue;
      const authors = authorsOf(event);
      for (const login of authors) {
        row(login).pairs += event.pairs / authors.length;
        row(login).bounds += event.bounds.length;
      }
    }
    const firsts = new Map(), reuse = new Map();
    const submissions = new Map((credits.submissions || []).map(s => [s.head + "/" + s.decl,s]));
    for (const first of credits.firsts || []) {
      const seen = new Set();
      for (const receipt of [first, ...(first.simultaneous || [])]) {
        const event = credits.editions[receipt.commit] || submissions.get(receipt.commit + "/" + receipt.decl);
        if (!event || !inMonth(event, month)) continue;
        for (const login of authorsOf(event)) {
          const key = login.toLowerCase();
          if (!seen.has(key)) row(login).firsts++;
          seen.add(key);
        }
      }
    }
    for (const [decl, c] of Object.entries(credits.decls || {})) {
      if (c.role !== "proved") continue;
      const id = resultId(c, decl);
      if (!credits.firsts && inMonth(c, month)) for (const login of authorsOf(c)) {
        const key = row(login).login;
        if (!firsts.has(key)) firsts.set(key, new Set());
        firsts.get(key).add(id);
      }
      const author = c.filed || c;
      if (!inMonth(author, month)) continue;
      const authors = (author.authors || (author.by ? [author.by] : [])).map(l => l.toLowerCase());
      for (const use of c.uses || []) {
        const original = credits.decls[use];
        if (original?.role !== "proved" || !authors.length) continue;
        const filed = original.filed || original;
        const team = filed.authors || (filed.by ? [filed.by] : []);
        if (team.some(login => authors.includes(login.toLowerCase()))) continue;
        for (const login of team) {
          const key = row(login).login;
          if (!reuse.has(key)) reuse.set(key, new Set());
          reuse.get(key).add(id);
        }
      }
    }
    for (const [login, set] of firsts) row(login).firsts = set.size;
    for (const [login, set] of reuse) row(login).reuse = set.size;
    return [...rows.values()].filter(r => r.firsts || r.pairs || r.bounds || r.reuse);
  }

  function rankedStandings(rows, key) {
    const sorted = [...rows].sort((a, b) => b[key] - a[key] || a.login.localeCompare(b.login));
    let rank = 0;
    return sorted.filter(r => r[key] > 0).map((r, i) => {
      if (!i || r[key] !== sorted[i-1][key]) rank = i + 1;
      return { ...r, rank };
    });
  }
  root.proofStandings = proofStandings;
  root.rankedStandings = rankedStandings;
  root.authorsOf = authorsOf;
  if (typeof module !== "undefined" && module.exports) module.exports = { proofStandings, rankedStandings, authorsOf };
})(typeof self !== "undefined" ? self : globalThis);
