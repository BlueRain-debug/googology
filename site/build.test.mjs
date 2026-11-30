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
  json("source-reviews.json"), json("handoffs.json"));
const paths = documentPaths(model);
const file = (path) => new URL("." + path, output);
const readPage = (path) => parseHTML(readFileSync(file(path + "index.html"), "utf8")).document;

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
  for (const name of ["graph.json", "open.json", "credits.json", "join.txt", "wanted.json", "source-reviews.json", "handoffs.json"]) {
    assert.deepEqual(readFileSync(file("/" + name)), input(name), name);
  }
});
