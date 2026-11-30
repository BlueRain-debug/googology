// Read the public data back after Wrangler succeeds. An earlier deployment can still be cached.
import { setTimeout as delay } from "node:timers/promises";
import { pathToFileURL } from "node:url";

const files = ["graph.json", "open.json", "credits.json"];

export async function checkPublication(base, revision, read = fetch) {
  if (!/^[0-9a-f]{40}$/.test(revision)) throw new Error("Expected a full Git commit SHA.");
  await Promise.all([...files, "/", "/n/googol/"].map(async (name) => {
    const url = new URL(name, base);
    const res = await read(url, { cache: "no-store", signal: AbortSignal.timeout(12_000) });
    if (!res.ok) throw new Error(`${name}: HTTP ${res.status}`);
    const actual = name.endsWith(".json")
      ? (await res.json()).revision
      : (await res.text()).match(/<meta name="googology-revision" content="([a-f0-9]{40})">/)?.[1];
    if (actual !== revision) throw new Error(`${name}: expected ${revision}, found ${actual || "no revision"}`);
  }));
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const revision = process.argv[2];
  for (let attempt = 1; ; attempt++) {
    try {
      await checkPublication("https://googology.org/", revision);
      console.log(`Verified on https://googology.org/: ${revision} (HTML, graph, tasks and credits).`);
      break;
    } catch (error) {
      console.error(error.message);
      if (attempt === 8) { process.exitCode = 1; break; }
      await delay(5_000);
    }
  }
}
