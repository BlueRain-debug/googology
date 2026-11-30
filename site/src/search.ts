import { fold, formatNotation } from "../notation.js";

export type SearchEntry = { href: string; type: string; title: string; sub: string; hay: string };
type Result = Omit<SearchEntry, "hay"> & { matches?: string[] };
type Fragment = { url: string; meta: { title?: string }; plain_excerpt: string; excerpt: string };
type Pagefind = {
  options(settings: { baseUrl: string; excerptLength: number; metaCacheTag?: string }): Promise<void>;
  search(query: string): Promise<{ results: { data(): Promise<Fragment> }[] }>;
};

let engine: Promise<Pagefind> | undefined;
async function searchPassages(query: string): Promise<Result[]> {
  const entry = import.meta.env.DEV ? "/dist/client/pagefind/pagefind.js" : "/pagefind/pagefind.js";
  engine ??= import(/* @vite-ignore */ entry).then(async (module: Pagefind) => {
    const revision = document.querySelector<HTMLMetaElement>('[name="googology-revision"]')?.content;
    await module.options({ baseUrl: "/", excerptLength: 18, metaCacheTag: revision || undefined });
    return module;
  }).catch(error => { engine = undefined; throw error; });
  const { results } = await (await engine).search(query);
  const pages = await Promise.all(results.slice(0, 10).map(result => result.data()));
  return pages.map(page => ({
    type: "Passage", href: page.url, title: (page.meta.title ?? page.url).replace(/ · Googology$/, ""),
    sub: page.plain_excerpt, matches: Array.from(page.excerpt.matchAll(/<mark>(.*?)<\/mark>/gs), match => match[1]),
  }));
}

function excerpt(text: string, matches: string[]) {
  const fragment = document.createDocumentFragment();
  let start = 0;
  for (const match of matches) {
    const at = text.indexOf(match, start);
    if (at < 0) continue;
    const mark = document.createElement("mark");
    mark.textContent = match;
    fragment.append(text.slice(start, at), mark);
    start = at + match.length;
  }
  fragment.append(text.slice(start));
  return fragment;
}

export function setupSearch(loadCatalog: () => Promise<SearchEntry[]>, withPassages: boolean) {
  const dialog = document.querySelector<HTMLDialogElement>("#search")!;
  const input = dialog.querySelector("input")!;
  const list = dialog.querySelector("ul")!;
  let catalog: SearchEntry[] | undefined, loading: Promise<void> | undefined;
  const exactNames = new Map<string, SearchEntry>();
  let names: Result[] = [], passages: Result[] = [], shown: Result[] = [];
  let version = 0, active = 0, moved = false, enter = false;
  let namesPending = false, passagesPending = false, passageFailed = false;
  let timer: ReturnType<typeof setTimeout>;

  function visit() {
    list.querySelector<HTMLAnchorElement>('[aria-selected="true"] a')?.click();
  }

  function show() {
    const selected = moved ? shown[active]?.href : undefined;
    const urls = new Set<string>();
    shown = [];
    for (const item of [...names.slice(0, 6), ...passages, ...names.slice(6)]) {
      if (urls.has(item.href)) continue;
      urls.add(item.href);
      shown.push(item);
      if (shown.length === 12) break;
    }
    active = Math.max(0, shown.findIndex(item => item.href === selected));
    list.replaceChildren(...shown.map((item, i) => {
      const row = document.createElement("li");
      row.id = "search-result-" + i;
      row.setAttribute("role", "option");
      row.setAttribute("aria-selected", String(i === active));
      const link = document.createElement("a");
      link.href = item.href;
      link.tabIndex = -1;
      const type = document.createElement("span");
      type.className = "tag";
      type.textContent = item.type;
      const title = document.createElement("span");
      title.className = "t";
      title.append(...formatNotation(document, item.title));
      const detail = document.createElement(item.matches ? "small" : "code");
      if (item.matches) {
        detail.className = "excerpt";
        detail.append(excerpt(item.sub, item.matches));
      } else detail.textContent = item.sub;
      link.append(type, title, detail);
      row.append(link);
      return row;
    }));
    if (shown.length) input.setAttribute("aria-activedescendant", "search-result-" + active);
    else {
      input.removeAttribute("aria-activedescendant");
      const message = document.createElement("li");
      message.className = "none muted";
      message.setAttribute("role", "status");
      message.textContent = namesPending || passagesPending ? "Searching…"
        : passageFailed ? "No name matches. Full-text search is unavailable."
        : "No matching names or passages.";
      list.append(message);
    }
    if (enter && !namesPending && (shown.length || !passagesPending)) {
      enter = false;
      if (shown.length) visit();
    }
  }

  function update() {
    const current = ++version, query = input.value.trim(), term = fold(query);
    const tokens = term.split(/\s+/).filter(Boolean);
    clearTimeout(timer);
    active = 0; moved = false; enter = false;
    namesPending = !catalog;
    passagesPending = withPassages && !!query;
    names = []; passages = []; passageFailed = false;
    function matchNames() {
      if (current !== version || !dialog.open) return;
      namesPending = false;
      const rows = catalog ?? [];
      const exact = exactNames.get(term);
      if (exact) names.push(exact);
      for (const row of rows) {
        if (row !== exact && tokens.every(token => row.hay.includes(token))) names.push(row);
        if (names.length === 12) break;
      }
      show();
    }
    if (catalog) matchNames();
    else {
      show();
      loading ??= loadCatalog().then(rows => {
        catalog = rows;
        for (const row of rows) {
          if (row.type === "Number" || row.type === "Function") exactNames.set(fold(row.title), row);
        }
      }).finally(() => { loading = undefined; });
      void loading.then(matchNames, matchNames);
    }
    if (passagesPending) timer = setTimeout(async () => {
      try {
        const matches = await searchPassages(query);
        if (current === version) passages = matches;
      } catch { if (current === version) passageFailed = true; }
      if (current === version && dialog.open) { passagesPending = false; show(); }
    }, 100);
  }

  function open() {
    if (dialog.open) return;
    dialog.showModal();
    input.value = "";
    input.focus();
    update();
  }
  input.addEventListener("input", update);
  input.addEventListener("keydown", event => {
    if (event.isComposing) return;
    if (event.key === "Enter") {
      event.preventDefault();
      if (!namesPending && shown.length) visit();
      else enter = true;
    } else if (shown.length && (event.key === "ArrowUp" || event.key === "ArrowDown")) {
      event.preventDefault();
      moved = true;
      list.children[active].setAttribute("aria-selected", "false");
      active = (active + (event.key === "ArrowUp" ? -1 : 1) + shown.length) % shown.length;
      list.children[active].setAttribute("aria-selected", "true");
      input.setAttribute("aria-activedescendant", "search-result-" + active);
      list.children[active].scrollIntoView({ block: "nearest" });
    }
  });
  list.addEventListener("click", event => { if (event.target instanceof Element && event.target.closest("a")) dialog.close(); });
  dialog.addEventListener("click", event => { if (event.target === dialog) dialog.close(); });
  dialog.addEventListener("close", () => { if (!dialog.open) { ++version; clearTimeout(timer); } });
  document.getElementById("search-open")!.addEventListener("click", open);
  document.addEventListener("keydown", event => {
    const typing = event.target instanceof HTMLElement && (event.target.isContentEditable || event.target.matches("input, textarea, select"));
    if ((!typing && event.key === "/" && !event.metaKey && !event.ctrlKey) ||
        ((event.ctrlKey || event.metaKey) && event.key.toLowerCase() === "k")) { event.preventDefault(); open(); }
  });
}
