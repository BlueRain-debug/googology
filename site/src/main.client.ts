import "@fontsource-variable/ibm-plex-sans";
import "@fontsource-variable/jetbrains-mono";
import "@fontsource-variable/newsreader/standard.css";
import "@fontsource-variable/newsreader/standard-italic.css";
import "../style.css";
import { setupSearch, type SearchEntry } from "./search";
import type { RegisterData } from "./explorer";

document.getElementById("theme")!.addEventListener("click", () => {
  const root = document.documentElement;
  const current = root.dataset.theme || (matchMedia("(prefers-color-scheme: dark)").matches ? "dark" : "light");
  root.dataset.theme = current === "dark" ? "light" : "dark";
  try { localStorage.setItem("theme", root.dataset.theme); } catch {}
});

document.addEventListener("click", async event => {
  const button = event.target instanceof Element && event.target.closest<HTMLButtonElement>("button[data-copy]");
  if (!button || button.dataset.copying) return;
  const text = button.dataset.copy || button.closest(".cmd, .code")?.querySelector("code")?.textContent;
  if (!text) return;
  const label = button.textContent;
  button.dataset.copying = "true";
  try { await navigator.clipboard.writeText(text); button.textContent = "Copied"; }
  catch { button.textContent = "Select it"; }
  setTimeout(() => { button.textContent = label; delete button.dataset.copying; }, 1500);
});

const requested = new URLSearchParams(location.search).get("graph");
const graph = requested && /^[\w-]+\.json$/.test(requested) ? requested : "graph.json";
const graphQuery = graph === "graph.json" ? "" : location.search;
let explorer: Promise<{ searchEntries(): SearchEntry[] }> | undefined;
let currentCatalog: (() => SearchEntry[]) | undefined;
function readGraph(): Promise<RegisterData> {
  const read = async (file: string) => {
    const response = await fetch("/" + file);
    if (!response.ok) throw new Error(`${file} could not be read (${response.status})`);
    return response.json();
  };
  const extra = (file: string) => graphQuery ? null : read(file).catch(() => null);
  return Promise.all([read(graph), extra("credits.json"), extra("wanted.json"),
    extra("source-reviews.json"), extra("handoffs.json"), extra("papers.json")]);
}
function connectExplorer() {
  return explorer ??= Promise.all([import("./explorer"), readGraph()]).then(([module, data]) => {
    const ready = module.startExplorer(graphQuery, data);
    currentCatalog = ready.searchEntries;
    return ready;
  }).catch(error => { explorer = undefined; throw error; });
}

setupSearch(async () => {
  if (currentCatalog) return currentCatalog();
  if (!graphQuery && !import.meta.env.DEV) {
    try {
      const response = await fetch("/search-catalog.json");
      if (response.ok) {
        const { revision, entries } = await response.json();
        if ((revision || "") === document.querySelector<HTMLMetaElement>('[name="googology-revision"]')?.content) return entries;
      }
    } catch { /* The explorer can reconstruct the catalog from the public graph. */ }
  }
  return (await connectExplorer()).searchEntries();
}, !graphQuery);

function enableControls() {
  connectExplorer().catch(error => {
    if (document.getElementById("error")) return;
    const message = document.createElement("p");
    message.id = "error";
    message.setAttribute("role", "alert");
    message.textContent = "Interactive comparisons could not be loaded. " + error.message;
    document.getElementById("app")!.prepend(message);
  });
}

// Reading, native navigation and copy buttons work directly on the prerendered HTML.
if (graphQuery || location.hash.startsWith("#/") ||
    document.querySelector("#app :is(input, select, textarea, button:not([data-copy]), .matrix)")) enableControls();
window.addEventListener("hashchange", () => {
  if (!explorer && location.hash.startsWith("#/")) enableControls();
});
