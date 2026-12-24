import { defineConfig } from "vite";
import vinext from "vinext";
import { cloudflare } from "@cloudflare/vite-plugin";
import fs from "node:fs";
import path from "node:path";
import { stableCompatId } from "./scripts/stable_compat_id.mjs";

// content/open_review.json (9 MB, lib/outcome.ts, lib/auditors.ts, lib/writeups.ts) loaded as a Workers Text module and
// parsed once, instead of a 9 MB JavaScript object literal compiled by every fresh isolate: about 35 ms less CPU per
// cold load (bench: 84 ms literal, 50 ms JSON.parse). Server builds only; Node tests import the JSON as before.
const OPEN_REVIEW = "\0oma-open-review";
function openReviewAsText() {
  const src = path.resolve(__dirname, "content/open_review.json");
  const txt = path.resolve(__dirname, "data/gen/open_review.txt");
  return {
    name: "oma-open-review-text",
    enforce: "pre" as const,
    applyToEnvironment: (env: { name: string }) => env.name !== "client",
    buildStart() {
      fs.mkdirSync(path.dirname(txt), { recursive: true });
      fs.copyFileSync(src, txt);
    },
    // The import as written, or as resolved by the "@/" alias before this hook (vinext resolves it first).
    resolveId(id: string) {
      return id === "@/content/open_review.json" || id === src ? OPEN_REVIEW : null;
    },
    load(id: string) {
      return id === OPEN_REVIEW ? `import text from ${JSON.stringify(txt)};\nexport default JSON.parse(text);\n` : null;
    },
  };
}

export default defineConfig({
  // Fonts stay separate files, loaded only by pages whose text needs them: inlined, the small ones (under 4 KB, such
  // as app/fonts/*-hu.woff2) would add their base64 to the stylesheet every page waits for.
  build: { assetsInlineLimit: (file: string) => (file.endsWith(".woff2") ? false : undefined) },
  plugins: [
    // No Workers Cache adapter: with Workers Cache on, every request (static files and the internal render call included)
    // is billed. Pages are cached by worker/entry.ts in the Cache API instead, which is not billed.
    openReviewAsText(),
    // On the built files, with NEXT_PUBLIC_FAST_CLICKS=1: a click on a page stored before a deploy is not rendered twice.
    ...(process.env.NEXT_PUBLIC_FAST_CLICKS === "1" ? [stableCompatId()] : []),
    vinext(),
    cloudflare({
      viteEnvironment: {
        name: "rsc",
        childEnvironments: ["ssr"],
      },
    }),
  ],
});
