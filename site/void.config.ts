import { defineConfig } from "void/config";

export default defineConfig({
  output: "static",
  routing: { trailingSlash: true },
  worker: { compatibility_date: "2026-11-01" },
});
