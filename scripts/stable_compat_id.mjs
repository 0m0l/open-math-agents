// The compatibility id of client navigations, made from the client files instead of drawn at random (vite.config.ts).
//
// vinext gives each build a random id (config/next-config.js createRscCompatibilityId) and writes it in every page. On a
// click the browser asks for the next page's data, compares the ids, and when they differ drops the answer and loads the
// whole page instead. That is right when the scripts changed. But worker/entry.ts keeps serving a stored page after a
// deploy that left every script as it was (its key is the fingerprint of the client build): the stored page has the old
// id, so the click was rendered once for nothing and then loaded again (24 Dec 2026).
// Here the id is a hash of the client build and of the layouts' source: same scripts, styles and layouts, same id; any
// change of them, another id, and the full load as before. (next.config deploymentId would not do: vinext writes that one into the scripts themselves, and
// it has to be known before they are built.)
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";

const DEFINE = "process.env.__VINEXT_RSC_COMPATIBILITY_ID";
const UUID = /^[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}$/;
const MANIFEST = "__vite_rsc_assets_manifest.js";

function files(dir) {
  return fs.readdirSync(dir, { recursive: true, withFileTypes: true })
    .filter((e) => e.isFile()).map((e) => path.join(e.parentPath, e.name)).sort();
}

/** Everything written in the code that a layout shows: the layouts, what they import (header, inline styles of a section),
 * and what the components among those import in turn (the sign-out button of the header and its words). Not what files of
 * lib/ import: lib/auth.ts leads to the catalogue, which changes at nearly every deploy. Nor the figures of the footer
 * (data/gen): an open tab may keep them. Then the switches: those of the build, and the Worker's settings, which the header
 * also reads (cloudflare.config.ts, taken whole). */
export function layoutSources(root) {
  const app = path.join(root, "app"), seen = new Map();
  if (!fs.existsSync(app)) return [];
  const add = (name) => {
    if (seen.has(name)) return;
    const text = fs.readFileSync(path.join(root, name), "utf8");
    seen.set(name, text);
    if (!/^(app|components)\//.test(name)) return;
    for (const [, to] of text.matchAll(/(?:from|import)\s*\(?\s*["']((?:@\/|\.\.?\/)[^"']+)["']/g)) {
      const at = to.startsWith("@/") ? to.slice(2) : path.posix.join(path.posix.dirname(name), to);
      const file = ["", ".tsx", ".ts", ".jsx", ".js", ".mjs", "/index.tsx", "/index.ts"].map((end) => at + end).find((g) => /\.[cm]?[jt]sx?$/.test(g) && !g.startsWith("data/") && fs.existsSync(path.join(root, g)));
      if (file) add(file); // (styles, fonts and pictures are in the client files already)
    }
  };
  for (const f of files(app)) if (/^(layout|template)\.(tsx?|jsx?)$/.test(path.basename(f))) add(path.relative(root, f).split(path.sep).join("/"));
  for (const k of Object.keys(process.env)) if (k.startsWith("NEXT_PUBLIC_")) seen.set(k, process.env[k]);
  const settings = path.join(root, "cloudflare.config.ts");
  if (fs.existsSync(settings)) seen.set("cloudflare.config.ts", fs.readFileSync(settings, "utf8"));
  return [...seen].sort(([a], [b]) => (a < b ? -1 : 1));
}

/** The id of a client build: its files (names and contents), the list of scripts each page and component loads, and the
 * layouts' source: a click keeps the open tab's layouts (header, footer, a section's inline styles) around the new page. */
export function clientId(staticDir, manifestFile, layouts = []) {
  const h = createHash("sha256");
  for (const [f, text] of layouts) h.update(f).update("\0").update(text).update("\0");
  for (const f of files(staticDir)) {
    // (the last two carry the build's random name in their folder, and no page of the site loads them)
    if (/\.map$|(^|[\\/])_(build|ssg)Manifest\.js$/.test(f)) continue;
    h.update(path.relative(staticDir, f).split(path.sep).join("/")).update("\0").update(fs.readFileSync(f)).update("\0");
  }
  h.update(fs.readFileSync(manifestFile));
  return `client-${h.digest("hex").slice(0, 32)}`;
}

/** Replaces `from` in the server's scripts; answers how many files had it. */
export function replaceId(dirs, from, to) {
  let changed = 0;
  for (const f of new Set(dirs.flatMap(files))) {
    if (!/\.m?js$/.test(f)) continue;
    const text = fs.readFileSync(f, "utf8");
    if (!text.includes(from)) continue;
    fs.writeFileSync(f, text.replaceAll(from, to));
    changed++;
  }
  return changed;
}

/** Vite plugin: once every part of the site is built. When anything is not as expected, the random id stays (a warning). */
export function stableCompatId() {
  return {
    name: "oma-stable-compat-id",
    apply: "build",
    buildApp: {
      order: "post",
      async handler(builder) {
        try {
          const { rsc, ssr, client } = builder.environments;
          const out = (env) => path.resolve(env.config.root, env.config.build.outDir);
          const random = JSON.parse(rsc.config.define?.[DEFINE] ?? "null");
          if (typeof random !== "string" || !UUID.test(random)) throw new Error("no random id found");
          const id = clientId(path.join(out(client), "_next", "static"), path.join(out(rsc), MANIFEST), layoutSources(rsc.config.root));
          const n = replaceId([out(rsc), out(ssr)], random, id);
          if (!n) throw new Error("the id is in no server file");
          console.log(`  Compatibility id ${id} (${n} files)`);
        } catch (e) {
          console.warn(`oma-stable-compat-id: the build's random id is kept (${e instanceof Error ? e.message : e})`);
        }
      },
    },
  };
}
