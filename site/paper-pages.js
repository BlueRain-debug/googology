// A passage can cite the definition of a function or a particular value of it.
export function createPaperPages({ M, el, nm, pageHead, sheet, notFound }) {
  const paperHref = (paper) => "#/papers/" + paper.id;
  const paperLink = (paper) => el("a", { href: paperHref(paper) }, paper.title);
  const metadata = (paper) => el("p", { class: "fine" }, paper.authors, " · ", paper.venue, " · ", paper.year);
  const textLink = (paper, passage) => paper.pdf
    ? el("a", { href: paper.pdf + (passage?.page ? "#page=" + passage.page : "") }, passage?.page ? "Open PDF at passage" : "Read PDF")
    : el("a", { href: paper.url }, "Read original note");

  function entryLink(entry) {
    const [name, arg] = entry.split("/");
    const head = M.headShort.get(name);
    const node = head && (arg === undefined ? head : M.byId.get(head.decl + " " + arg));
    return node && el("a", { href: "#/n/" + entry }, nm(node.title));
  }

  function passageRow(paper, passage, showEntries) {
    const links = showEntries ? passage.entries.map(entryLink).filter(Boolean) : [];
    return el("li", {},
      el("strong", {}, passage.at), el("p", {}, passage.note),
      el("div", { class: "paper-links" }, textLink(paper, passage), links));
  }

  function numberPapers(name, argument) {
    const target = argument === undefined ? name : name + "/" + argument;
    const entries = [];
    for (const paper of M.papers) {
      const passages = paper.passages.filter(({ entries }) => argument === undefined
        ? entries.some((entry) => entry.split("/")[0] === name)
        : entries.includes(target) || entries.includes(name));
      if (passages.length) entries.push(el("div", { class: "paper-citation" },
        el("h3", {}, paperLink(paper)), metadata(paper),
        el("ul", { class: "passages" }, passages.map((p) => passageRow(paper, p, false)))));
    }
    return entries.length ? sheet("Papers and sources", entries) : null;
  }

  function papersPage(id) {
    if (id) {
      const paper = M.papers.find((p) => p.id === id);
      if (!paper) return notFound("This reference is not in the bibliography.");
      return { title: paper.title + " · Googology", nav: "papers", nodes: [
        pageHead([el("a", { href: "#/papers" }, "Papers")], paper.title, paper.authors + " · " + paper.venue + " · " + paper.year),
        sheet("Publication", el("div", { class: "paper-links" }, textLink(paper),
          paper.pdf ? el("a", { href: paper.url }, "Publication record") : null)),
        sheet("Passages and numbers", el("ul", { class: "passages" },
          paper.passages.map((p) => passageRow(paper, p, true)))),
      ] };
    }
    return { title: "Papers · Googology", nav: "papers", nodes: [
      pageHead(null, "Papers and sources", "Read the original definitions and bounds, then follow them to the numbers they describe."),
      el("div", { class: "paper-index" }, M.papers.map((paper) => el("article", { class: "sheet" },
        el("h2", {}, paperLink(paper)), metadata(paper),
        el("div", { class: "paper-links" }, textLink(paper),
          el("a", { href: paperHref(paper) }, "Passages and numbers"))))),
    ] };
  }

  return { numberPapers, papersPage };
}
