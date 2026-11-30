import { REPO, short } from "./register.js";

// Only linear-sized collections receive HTML files. Arbitrary pairs and scale
// intervals stay in the interactive explorer, including their old share links.
export function documentPaths(model) {
  const paths = new Set(["/", "/numbers/", "/theorems/", "/papers/", "/scale/", "/open/", "/people/", "/contribute/"]);
  const encoder = new TextEncoder();
  const add = (section, ...parts) => {
    // Large decimal arguments can outgrow a filename. Their hash URLs still work.
    if (parts.some(p => !p || p === "." || p === ".." || /[/\\\0]/.test(p) || encoder.encode(p).length > 255)) return;
    paths.add(`/${section}/${parts.map(encodeURIComponent).join("/")}/`);
  };
  for (const paper of model.papers) add("papers", paper.id);
  for (const h of model.g.heads) add("n", short(h.decl));
  for (const n of model.nums) {
    if (n.head && n.natArg != null) add("n", short(n.head), n.id.slice(n.head.length + 1));
  }
  for (const e of model.g.edges) add("t", short(e.decl));
  for (const family of model.families) add("numbers", family.key);
  for (const sha of Object.keys(model.credits.editions)) add("credit", sha);
  for (const person of model.credits.people) add("a", person.login);
  for (const project of model.research) {
    add("research", project.name);
    for (const note of project.handoffs) add("handoff", note.id);
  }
  return paths;
}

export function publicHref(href, paths, graphQuery = "") {
  if (!href.startsWith("#/")) return href;
  const path = href.slice(1).replace(/\/?$/, "/");
  return !graphQuery && paths.has(path) ? path : "/" + graphQuery + href;
}

export function displayRevision(document, revision) {
  document.querySelector('meta[name="googology-revision"]').setAttribute("content", revision || "");
  const source = document.getElementById("source-version");
  source.replaceChildren();
  if (!revision) return;
  const link = document.createElement("a");
  link.href = REPO + "/commit/" + revision;
  link.textContent = revision.slice(0, 10);
  source.append(" Source revision ", link, ".");
}

export function displayPage(document, view) {
  document.title = view.title;
  document.querySelector('meta[property="og:title"]').setAttribute("content", view.title);
  for (const link of document.querySelectorAll("[data-nav]")) {
    if (link.dataset.nav === view.nav) link.setAttribute("aria-current", "page");
    else link.removeAttribute("aria-current");
  }
  document.getElementById("app").replaceChildren(...view.nodes.flat(Infinity).filter(Boolean));
}
