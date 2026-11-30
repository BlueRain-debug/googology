import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createIndex, close } from "pagefind";
import { createViews } from "./app.js";
import { buildRegister } from "./register.js";
import { documentPaths, publicHref } from "./routes.js";

const output = join(import.meta.dirname, "dist/client");
const read = name => JSON.parse(readFileSync(join(output, name), "utf8"));
const graph = read("graph.json");
const model = buildRegister(graph, read("credits.json"), read("wanted.json"), read("source-reviews.json"), read("handoffs.json"), read("papers.json"));
const paths = documentPaths(model);
const { searchEntries } = createViews({ model, origin: "https://googology.org", href: link => publicHref(link, paths) });
writeFileSync(join(output, "search-catalog.json"), JSON.stringify({ revision: graph.revision, entries: searchEntries() }));

const licenses = ["ibm-plex-sans", "jetbrains-mono", "newsreader"].map(name =>
  readFileSync(join(import.meta.dirname, "node_modules/@fontsource-variable", name, "LICENSE"), "utf8"));
writeFileSync(join(output, "font-licenses.txt"), licenses.join("\n\n"));

function checked(response) {
  if (response.errors.length) throw new Error(response.errors.join("\n"));
  return response;
}
try {
  const { index } = checked(await createIndex({ excludeSelectors: ["button", ".crumbs", ".cap", ".paper-links"] }));
  const { page_count } = checked(await index.addDirectory({ path: output, glob: "**/index.html" }));
  if (page_count !== paths.size) throw new Error(`Expected ${paths.size} search pages, indexed ${page_count}.`);
  checked(await index.writeFiles({ outputPath: join(output, "pagefind") }));
  console.log(`Pagefind indexed ${page_count} register pages.`);
} finally {
  await close();
}
