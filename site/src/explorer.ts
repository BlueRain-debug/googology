import { createViews } from "../app.js";
import { buildRegister } from "../register.js";
import { displayPage, displayRevision, documentPaths, publicHref } from "../routes.js";

export type RegisterData = Parameters<typeof buildRegister>;

export function startExplorer(graphQuery: string, data: RegisterData) {
  const [g] = data;
  const model = buildRegister(...data);
  const paths = documentPaths(model);
  const href = (value: string) => publicHref(value, paths, graphQuery);
  const navigate = (to: string) => {
    if (new URL(to, location.href).href !== location.href) history.pushState(null, "", to);
    render(true);
  };
  const { pageView, searchEntries } = createViews({ document, model, origin: location.origin, href, navigate });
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
  return { searchEntries };
}
