import "../style.css";
import { createViews } from "../app.js";
import { buildRegister } from "../register.js";
import { displayPage, displayRevision, documentPaths, publicHref } from "../routes.js";

const theme = document.getElementById("theme")!;
theme.addEventListener("click", () => {
  const root = document.documentElement;
  const current = root.dataset.theme || (matchMedia("(prefers-color-scheme: dark)").matches ? "dark" : "light");
  root.dataset.theme = current === "dark" ? "light" : "dark";
  try { localStorage.setItem("theme", root.dataset.theme); } catch {}
});

async function start() {
  const asked = new URLSearchParams(location.search).get("graph");
  const graph = asked && /^[\w-]+\.json$/.test(asked) ? asked : "graph.json";
  const graphQuery = graph === "graph.json" ? "" : location.search;
  const read = async (file: string) => {
    const response = await fetch("/" + file);
    if (!response.ok) throw new Error(`${file} could not be read (${response.status})`);
    return response.json();
  };
  const extra = (file: string) => graphQuery ? null : read(file).catch(() => null);
  const [g, credits, wanted, reviews, handoffs, papers] = await Promise.all([
    read(graph), extra("credits.json"), extra("wanted.json"), extra("source-reviews.json"), extra("handoffs.json"), extra("papers.json"),
  ]);
  const model = buildRegister(g, credits, wanted, reviews, handoffs, papers);
  const paths = documentPaths(model);
  const href = (value: string) => publicHref(value, paths, graphQuery);
  const navigate = (to: string) => {
    if (new URL(to, location.href).href !== location.href) history.pushState(null, "", to);
    render(true);
  };
  const { pageView, setupSearch } = createViews({ document, model, origin: location.origin, href, navigate });
  let lastURL: string;
  function render(scrolling: boolean) {
    lastURL = location.href;
    const view = pageView(location.hash.startsWith("#/") ? location.hash : location.pathname);
    const apply = () => {
      displayPage(document, view);
      const anchor = view.anchor && document.getElementById(view.anchor);
      if (anchor) anchor.scrollIntoView();
      else if (scrolling) window.scrollTo(0, 0);
    };
    if (scrolling && document.startViewTransition && !matchMedia("(prefers-reduced-motion: reduce)").matches) {
      document.startViewTransition(apply).ready.catch(() => {});
    } else apply();
  }

  setupSearch();
  displayRevision(document, g.revision);
  // Header and footer are static HTML. Carry a local test graph through their links too.
  for (const link of document.querySelectorAll<HTMLAnchorElement>("header.bar a, footer a")) {
    if (graphQuery && paths.has(link.pathname) && link.origin === location.origin) {
      link.href = href("#" + link.pathname);
    }
  }
  document.addEventListener("click", (event) => {
    const link = event.target instanceof Element && event.target.closest<HTMLAnchorElement>("a[href]");
    if (!link || event.defaultPrevented || event.button !== 0 || event.metaKey || event.ctrlKey ||
        event.shiftKey || event.altKey || link.target || link.hasAttribute("download")) return;
    if (link.origin !== location.origin || link.search !== graphQuery) return;
    if (!(link.pathname === "/" && link.hash.startsWith("#/")) && (link.hash || !paths.has(link.pathname))) return;
    event.preventDefault();
    navigate(link.href);
  });
  const restore = () => { if (location.href !== lastURL) render(true); };
  window.addEventListener("popstate", restore);
  window.addEventListener("hashchange", restore);
  render(false);
}

start().catch((error) => {
  const message = document.createElement("p");
  message.id = "error";
  message.setAttribute("role", "alert");
  message.textContent = `Interactive comparisons could not be loaded. ${error.message}`;
  document.getElementById("app")!.prepend(message);
});
