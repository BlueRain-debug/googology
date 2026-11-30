export const fold = (text) => String(text).normalize("NFKC").toLowerCase().replace(/↑/g, "^")
  .replace(/_\{([^}]+)\}/g, "_$1")
  .replace(/\bbb_?(omega|ω|\d+)/g, (_, level) => "bb" + (level === "omega" ? "ω" : level));

// The same notation is used in printed pages, the explorer and search results.
export function formatNotation(document, text, subs = true) {
  const source = String(text), out = [];
  const pattern = subs ? /([\u2190-\u21ff]+)|_(\{[^}]*\}|[A-Za-z0-9]+)|(\d{5,})/g : /((?:[\u2190-\u21ff] ?)*[\u2190-\u21ff])|(\t)|(\d{5,})/g;
  let last = 0;
  for (const match of source.matchAll(pattern)) {
    if (match.index > last) out.push(source.slice(last, match.index));
    const span = document.createElement(match[2] ? "sub" : "span");
    if (match[1]) {
      span.className = "arr";
      for (const ch of match[1].replace(/ /g, "")) span.append(ch === "↑" ? document.createElement("i") : ch);
    } else if (match[2]) {
      span.textContent = match[2].replace(/[{}]/g, "");
    } else {
      const digits = match[3];
      span.className = digits.length > 18 ? "dg long" : "dg";
      let start = 0, end = digits.length % 3 || 3;
      while (start < digits.length) {
        const group = document.createElement("span");
        group.textContent = digits.slice(start, end);
        span.append(group);
        start = end;
        end += 3;
      }
    }
    out.push(span);
    last = match.index + match[0].length;
  }
  if (last < source.length) out.push(source.slice(last));
  return out;
}
