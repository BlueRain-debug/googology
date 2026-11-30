import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { checkPublication } from "./verify-site.mjs";

const revision = "a".repeat(40);
const origin = "https://example.org/";

test("publication requires the expected revision in every generated index", async () => {
  const seen = [];
  await checkPublication(origin, revision, async (url) => {
    seen.push(url.pathname);
    assert.equal(url.search, "");
    return Response.json({ revision });
  });
  assert.deepEqual(seen.sort(), ["/credits.json", "/graph.json", "/open.json"]);
  await assert.rejects(checkPublication(origin, revision, async (url) =>
    Response.json({ revision: url.pathname === "/open.json" ? "b".repeat(40) : revision })), /open.json/);
});

test("a legacy export or an HTTP error cannot confirm publication", async () => {
  await assert.rejects(checkPublication(origin, revision, async () => Response.json({})), /no revision/);
  await assert.rejects(checkPublication(origin, revision, async () => new Response(null, { status: 503 })), /503/);
});

test("staging uses committed assets and rejects indexes from a different revision", (t) => {
  const root = mkdtempSync(join(tmpdir(), "googology-stage-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const git = (...args) => execFileSync("git", args, { cwd: root, stdio: "pipe" }).toString().trim();
  const site = join(root, "site");
  const stage = join(root, "scripts/stage-site.sh");
  mkdirSync(site);
  mkdirSync(join(root, "scripts"));
  copyFileSync(new URL("./stage-site.sh", import.meta.url), stage);
  writeFileSync(join(site, "app.js"), "committed");
  writeFileSync(join(root, "wrangler.jsonc"), "{}");
  git("init", "-q");
  git("add", ".");
  git("-c", "user.name=Test", "-c", "user.email=test@example.org", "-c", "commit.gpgsign=false", "commit", "-qm", "release");
  const sha = git("rev-parse", "HEAD");
  writeFileSync(join(site, "app.js"), "preview");
  writeFileSync(join(site, "experiment.json"), "{}");
  for (const name of ["graph", "open", "credits"]) {
    writeFileSync(join(site, name + ".json"), JSON.stringify({ revision: sha }));
  }
  const staging = join(root, "release");
  execFileSync("sh", [stage, sha, staging]);
  assert.equal(readFileSync(join(staging, "site/app.js"), "utf8"), "committed");
  assert.equal(existsSync(join(staging, "site/experiment.json")), false);
  writeFileSync(join(site, "credits.json"), JSON.stringify({ revision: null }));
  assert.throws(() => execFileSync("sh", [stage, sha, join(root, "incomplete")], { stdio: "pipe" }), /credits.json/);
});
