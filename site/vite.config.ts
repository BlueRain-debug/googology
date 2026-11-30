import { readFileSync } from "node:fs";
import { join } from "node:path";
import { defineConfig, type Plugin } from "vite";
import { voidPlugin } from "void";

const publicFiles = [
  "graph.json", "open.json", "credits.json", "wanted.json",
  "source-reviews.json", "handoffs.json", "papers.json", "join.txt",
];
const root = import.meta.dirname;

// Keep the public data URLs while allowing the Lean tools to write in site/.
function registerData(): Plugin {
  return {
    name: "register-data",
    configureServer(server) {
      server.middlewares.use((req, res, next) => {
        const name = new URL(req.url || "/", "http://localhost").pathname.slice(1);
        if (!publicFiles.includes(name) && !/^stress[\w-]*\.json$/.test(name)) return next();
        try {
          const body = readFileSync(join(root, name));
          res.setHeader("Content-Type", name.endsWith(".json") ? "application/json" : "text/plain; charset=utf-8");
          res.end(body);
        } catch {
          res.statusCode = 404;
          res.end();
        }
      });
    },
    generateBundle() {
      if (this.environment.name !== "client") return;
      for (const fileName of publicFiles) {
        this.emitFile({ type: "asset", fileName, source: readFileSync(join(root, fileName)) });
      }
    },
  };
}

export default defineConfig({
  publicDir: false,
  plugins: [registerData(), voidPlugin()],
});
