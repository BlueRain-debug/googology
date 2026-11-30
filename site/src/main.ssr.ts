import { defineRender } from "void";
import { parseHTML } from "linkedom/worker";
import { createViews } from "../app.js";
import { buildRegister } from "../register.js";
import { displayPage, displayRevision, documentPaths, publicHref } from "../routes.js";
import graph from "../graph.json";
import credits from "../credits.json";
import wanted from "../wanted.json";
import reviews from "../source-reviews.json";
import handoffs from "../handoffs.json";
import papers from "../papers.json";
import template from "./document.html?raw";

const model = buildRegister(graph, credits, wanted, reviews, handoffs, papers);
const paths = documentPaths(model);

export function getPrerenderPaths() {
  return [...paths];
}

export default defineRender((c, assets) => {
  const url = new URL(c.req.url);
  const { document } = parseHTML(template);
  const { pageView } = createViews({
    document, model, origin: "https://googology.org",
    href: (value: string) => publicHref(value, paths),
  });
  const view = pageView(url.pathname);
  displayPage(document, view);
  displayRevision(document, graph.revision);
  const html = document.toString()
    .replace("<!--void-head-->", () => assets.css + assets.preloads)
    .replace("<!--void-client-->", () => assets.body);
  return c.html(html, view.status === 404 ? 404 : 200);
});
