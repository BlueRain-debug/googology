// Publish and read back an independently timestamped edition of an already checked register.
import { execFileSync } from "node:child_process";
import { closeSync, copyFileSync, existsSync, mkdirSync, openSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";

const [revision, staging] = process.argv.slice(2);
const repo = "yhay81/googology", tag = "timestamp-" + revision;
const archive = "proof-register.tar.gz", stamp = "proof-register.tsr";
const indexes = ["graph.json", "open.json", "credits.json"];
const run = (command, args, options = {}) => execFileSync(command, args, { encoding: "utf8", stdio: ["ignore","pipe","pipe"], ...options });
const git = (...args) => run("git", args).trim();
const gh = (...args) => run("gh", ["release", ...args, "--repo", repo]).trim();
if (!staging || !/^[0-9a-f]{40}$/.test(revision) || git("rev-parse", "HEAD") !== revision)
  throw new Error("Expected the checked-out commit and a temporary directory.");
const local = resolve(staging, "timestamp-source"), remote = resolve(staging, "timestamp-receipt");
mkdirSync(local); mkdirSync(remote);
const roots = [process.env.SSL_CERT_FILE, "/etc/ssl/certs/ca-certificates.crt", "/etc/ssl/cert.pem"].find(f => f && existsSync(f));
if (!roots) throw new Error("Set SSL_CERT_FILE to a trusted CA bundle.");

function release() {
  try { return JSON.parse(gh("view", tag, "--json", "isDraft,assets")); }
  catch (e) { if (/release not found|HTTP 404/i.test(String(e.stderr))) return null; throw e; }
}
const has = name => release()?.assets.some(a => a.name === name);
function upload(name) {
  try { gh("upload", tag, join(local, name)); }
  catch (e) { if (!has(name)) throw e; }
}
function extract(name) {
  const output = join(remote, name), fd = openSync(output, "w");
  try { run("tar", ["-xOzf", join(remote, archive), name], {stdio: ["ignore", fd, "pipe"]}); }
  finally { closeSync(fd); }
  return output;
}
for (const file of indexes) {
  const source = "site/" + file;
  if (JSON.parse(readFileSync(source, "utf8")).revision !== revision) throw new Error("Unverified " + file);
  copyFileSync(source, join(local, file));
}
if (!release()) {
  try {
    gh("create", tag, "--draft", "--target", revision, "--title", "Timestamped proof register · " + revision.slice(0,12),
      "--notes", "Checked Lean sources and Git history, with the graph, open problems and contributor ledger. The separate RFC 3161 receipt dates the exact archive. Verification instructions are in README.md at " + revision + ".");
  } catch (e) { if (!release()) throw e; }
}
if (!has(archive)) {
  git("bundle", "create", join(local, "source.bundle"), "HEAD");
  run("tar", ["-czf", join(local, archive), "-C", local, "source.bundle", ...indexes]);
  upload(archive);
}
gh("download", tag, "--pattern", archive, "--dir", remote);
for (const name of indexes)
  if (!readFileSync(extract(name)).equals(readFileSync(join(local, name)))) throw new Error("Archived " + name + " differs from the checked build.");
const bundle = extract("source.bundle"), bare = join(remote, "verified.git");
git("init", "--quiet", "--bare", bare);
git("--git-dir", bare, "fetch", "--quiet", "--no-tags", bundle, "HEAD");
if (git("--git-dir", bare, "rev-parse", "FETCH_HEAD") !== revision) throw new Error("Archived Git history has a different head.");
git("--git-dir", bare, "fsck", "--full", "--strict", revision);
if (!has(stamp)) {
  const query = join(local, "timestamp.tsq");
  run("openssl", ["ts", "-query", "-sha256", "-cert", "-data", join(remote, archive), "-out", query]);
  run("curl", ["--fail", "--silent", "--show-error", "--retry", "2", "--max-time", "30", "-H", "Content-Type: application/timestamp-query",
    "--data-binary", "@" + query, "http://timestamp.digicert.com", "-o", join(local, stamp)]);
  run("openssl", ["ts", "-verify", "-queryfile", query, "-in", join(local, stamp), "-CAfile", roots]);
  upload(stamp);
}
gh("download", tag, "--pattern", stamp, "--dir", remote);
run("openssl", ["ts", "-verify", "-data", join(remote, archive), "-in", join(remote, stamp), "-CAfile", roots]);
if (release().isDraft) gh("edit", tag, "--draft=false", "--latest=false");
console.log("Verified timestamp, Git history and all three indexes at https://github.com/" + repo + "/releases/tag/" + tag);
