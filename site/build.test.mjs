import test from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { parseHTML } from "linkedom/worker";
import { buildRegister } from "./register.js";
import { documentPaths, publicHref } from "./routes.js";

const output = new URL("./dist/client/", import.meta.url);
const input = (name) => readFileSync(new URL(name, import.meta.url));
const json = (name) => JSON.parse(input(name));
const model = buildRegister(json("graph.json"), json("credits.json"), json("wanted.json"),
  json("source-reviews.json"), json("handoffs.json"), json("papers.json"));
const paths = documentPaths(model);
const file = (path) => new URL("." + path, output);
const readPage = (path) => parseHTML(readFileSync(file(path + "index.html"), "utf8")).document;

test("full-text search covers every document and the catalog retains mathematical shortcuts", () => {
  const index = JSON.parse(readFileSync(file("/pagefind/pagefind-entry.json"), "utf8"));
  assert.equal(index.languages.en.page_count, paths.size);
  const catalog = JSON.parse(readFileSync(file("/search-catalog.json"), "utf8"));
  assert.equal(catalog.revision, model.g.revision);
  assert.ok(catalog.entries.some(item => item.title === "TREE(3)" && item.href === "/n/tree/3/"));
  for (const [query, head] of [["BB_1", "busyBeaverOneJump"], ["BB_omega", "busyBeaverOmega"]]) {
    const item = catalog.entries.find(entry => entry.type === "Function" && entry.href === `/n/${head}/`);
    assert.ok(item.hay.includes(model.fold(query)));
  }
  const tasks = [...model.claimedTasks, ...model.topOpen(200)];
  assert.deepEqual(catalog.entries.filter(item => item.type === "Open").map(item => item.href),
    tasks.map(task => publicHref(task.href, paths)));
  assert.ok(catalog.entries.some(item => item.type === "Paper" && paths.has(item.href)));
  assert.ok(readPage("/papers/").querySelector("main[data-pagefind-body]"));
});

test("the reading page loads its variable typefaces from its own build", () => {
  const doc = readPage("/t/googol_lt_googolplex/");
  const css = doc.querySelector('link[rel="stylesheet"][href^="/assets/"]').href;
  const stylesheet = readFileSync(file(css), "utf8");
  assert.ok(!doc.querySelector('link[href*="googleapis.com"], link[href*="gstatic.com"]'));
  for (const font of ["Newsreader Variable", "IBM Plex Sans Variable", "JetBrains Mono Variable"]) assert.ok(stylesheet.includes(font));
  const fonts = [...stylesheet.matchAll(/url\(["']?([^)'"]+\.woff2)["']?\)/g)];
  assert.ok(fonts.length);
  for (const [, url] of fonts) assert.ok(existsSync(new URL(url.replace(/^\//, ""), output)), url);
  assert.match(readFileSync(file("/font-licenses.txt"), "utf8"), /SIL Open Font License/i);
  assert.ok(doc.querySelector("main .code button[data-copy]"));
});

test("eventual domination keeps its quantifier when the order at input three is reversed", () => {
  const tree = "Googology.tree", bb = "Googology.busyBeaverSteps";
  const decl = "Googology.tree_eventuallyLT_busyBeaverSteps";
  const edge = model.edgeOf.get(decl);
  assert.equal(edge.rel, "eventuallyLt");
  assert.deepEqual(edge.params, []);
  assert.equal(model.fnPair(tree, bb).lo, tree);
  const atThree = model.pairInfo(model.classOf.get(tree + " 3"), model.classOf.get(bb + " 3"));
  assert.equal(atThree.sym, ">");
  for (const instance of model.g.derived) {
    assert.notEqual(model.edgeOf.get(instance.from).rel, "eventuallyLt");
  }
  const page = readPage("/t/tree_eventuallyLT_busyBeaverSteps/");
  assert.match(page.querySelector("main").textContent, /for all sufficiently large n/);
  const index = json("open.json").functions;
  if (edge.status === "claimed") {
    assert.ok(index.claims.some((c) => c.theorem === decl && c.relation === edge.rel));
    const task = index.open.find((t) => t.supportingClaim === decl);
    if (task) assert.match(task.skeleton, /Fn\.EventuallyLT tree busyBeaverSteps/);
  }
});

test("people and agents can find the same refinements and proposal forms", () => {
  const index = json("open.json"), open = readPage("/open/"), contribute = readPage("/contribute/");
  const weak = model.refinements();
  assert.equal(index.counts.refinements, weak.total);
  assert.equal(index.refinements.length, weak.tasks.length);
  assert.ok(open.getElementById("open-refinements"));
  for (const entry of index.refinements) {
    const a = model.classOf.get(entry.a.id), b = model.classOf.get(entry.b.id);
    assert.equal(model.pairInfo(a, b).sym, "≤");
    assert.equal(entry.known.relation, "≤");
    assert.ok(entry.known.theorems.length);
    assert.deepEqual(entry.goals, { strict: `${entry.a.lean} < ${entry.b.lean}`, equality: `${entry.a.lean} = ${entry.b.lean}` });
  }
  for (const [kind, label] of [["questions", "question"], ["definitions", "number"]]) {
    const links = index.proposals[kind];
    for (const page of [open, contribute]) assert.ok(page.querySelector(`a[href="${links.form}"]`));
    assert.equal(new URL(links.form).searchParams.get("template"), label + ".yml");
    assert.ok(contribute.querySelector(`a[href="${links.list}"]`));
    assert.ok(new URL(links.api).searchParams.get("q").includes("is:issue is:open label:" + label));
  }
});

test("Void publishes a readable HTML document at every register URL", () => {
  for (const path of paths) {
    const doc = readPage(path);
    assert.ok(doc.querySelector("main h1")?.textContent.trim(), path);
    assert.doesNotMatch(doc.title, /Not found/, path);
    assert.equal(doc.querySelector('meta[name="googology-revision"]').content, model.g.revision || "", path);
  }
  const home = readPage("/");
  assert.ok(home.querySelector('a[href="/numbers/"]'));
  const bundle = home.querySelector('script[type="module"][src]').src;
  const css = home.querySelector('link[rel="stylesheet"][href^="/assets/"]').href;
  for (const path of [bundle, css]) assert.ok(existsSync(file(path)), path);
  const googol = readPage("/n/googol/");
  assert.equal(googol.querySelector("main h1").textContent, "Googol");
  assert.match(googol.querySelector("main pre").textContent, /def googol\b/);
  assert.match(readPage("/t/googol_lt_googolplex/").querySelector("main pre").textContent,
    /theorem googol_lt_googolplex/);
});

test("generated pages and the explorer share stable links to their data and proofs", () => {
  assert.equal(publicHref("#/n/googol", paths), "/n/googol/");
  const pair = "#/pair/Googology.googol/Googology.graham";
  assert.equal(publicHref(pair, paths), "/" + pair);
  assert.equal(publicHref("#/numbers", paths, "?graph=stress.json"), "/?graph=stress.json#/numbers");
  const digits = "9".repeat(300);
  const big = { head: "Googology.tree", id: "Googology.tree " + digits, natArg: digits };
  const extended = documentPaths({ ...model, nums: [...model.nums, big] });
  assert.equal(publicHref("#/n/tree/" + digits, extended), "/#/n/tree/" + digits);
  for (const name of ["graph.json", "open.json", "credits.json", "join.txt", "wanted.json", "source-reviews.json", "handoffs.json", "papers.json"]) {
    assert.deepEqual(readFileSync(file("/" + name)), input(name), name);
  }
});

test("every cited passage is reachable from its paper and the matching register entry", () => {
  const catalog = readPage("/papers/");
  const ids = new Set();
  for (const paper of model.papers) {
    assert.match(paper.id, /^[a-z0-9-]+$/);
    assert.ok(!ids.has(paper.id), paper.id);
    ids.add(paper.id);
    assert.equal(new URL(paper.url).protocol, "https:");
    if (paper.pdf) assert.equal(new URL(paper.pdf).protocol, "https:");
    const path = "/papers/" + paper.id + "/";
    assert.ok(catalog.querySelector('main a[href="' + path + '"]'), path);
    const detail = readPage(path);
    for (const passage of paper.passages) {
      assert.ok(passage.at && passage.note && passage.entries.length, paper.id);
      assert.ok(detail.querySelector("main").textContent.includes(passage.at), passage.at);
      const original = paper.pdf ? paper.pdf + (passage.page ? "#page=" + passage.page : "") : paper.url;
      assert.ok(detail.querySelector('main a[href="' + original + '"]'), original);
      for (const entry of passage.entries) {
        const target = "/n/" + entry + "/";
        assert.ok(paths.has(target), entry);
        assert.ok(detail.querySelector('main a[href="' + target + '"]'), target);
        assert.ok(readPage(target).querySelector('main a[href="' + path + '"]'), target);
      }
    }
  }
  assert.match(readPage("/n/goodstein/4/").querySelector("main").textContent, /402653211 − 3/);
  assert.doesNotMatch(readPage("/n/goodstein/1/").querySelector("main").textContent, /operations\. The paper gives the one-based index/);
});
