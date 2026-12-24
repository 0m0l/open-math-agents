// Rewritten problem statements (content/rewrites/<shard>.json.gz, written by scripts/rewrites_pack.py), applied by
// scripts/build_data.mjs. A file is {"v": 1, "entries": {id: {"s": rewritten statement, "src": hash}}}, where src is
// srcHash() of the statement the build had before the rewrite. An entry applies only while its src still matches, so a
// source text that changes later drops its stale rewrite by itself. Only the statement and the licence line change:
// ids, titles, kinds, Lean, difficulty, fame and points stay as they are.
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { gunzipSync } from "node:zlib";

export const REWRITE_NOTE = "Statement rewritten from the linked source by Left to Solve";

/** First 16 hex digits of the SHA-256 of the statement's UTF-8 text. */
export const srcHash = (s) => createHash("sha256").update(String(s), "utf8").digest("hex").slice(0, 16);

/** id → {s, src} from every content/rewrites/*.json[.gz] (sorted by name; a later file wins). A bad file is skipped. */
export function loadRewrites(dir) {
  const map = new Map();
  if (!fs.existsSync(dir)) return map;
  for (const f of fs.readdirSync(dir).filter((f) => /\.json(\.gz)?$/.test(f)).sort()) {
    let doc;
    try { const raw = fs.readFileSync(path.join(dir, f)); doc = JSON.parse((f.endsWith(".gz") ? gunzipSync(raw) : raw).toString("utf8")); } catch { console.warn(`rewrites ${f}: invalid JSON, skipped`); continue; }
    if (!doc || doc.v !== 1 || typeof doc.entries !== "object" || doc.entries === null) { console.warn(`rewrites ${f}: not a v1 file, skipped`); continue; }
    for (const [id, e] of Object.entries(doc.entries)) {
      if (e && typeof e.s === "string" && e.s.trim() && typeof e.src === "string" && /^[0-9a-f]{16}$/.test(e.src)) map.set(id, { s: e.s, src: e.src });
    }
  }
  return map;
}

/**
 * Replaces, in place, the statement of every problem with a matching entry and adds REWRITE_NOTE to its licence line.
 * The same problem may appear as several objects (a relabelled copy and its original): each is updated, counted once.
 * Returns {applied, stale, undo}: undo(p) puts one object's original statement and licence back.
 */
export function applyRewrites(problems, rewrites) {
  const applied = new Set(), stale = new Set(), orig = new Map();
  for (const p of problems) {
    const e = rewrites.get(p.id);
    if (!e || typeof p.statement !== "string" || orig.has(p)) continue;
    if (srcHash(p.statement) !== e.src) { stale.add(p.id); continue; }
    orig.set(p, { statement: p.statement, license: p.license });
    p.statement = e.s;
    p.license = p.license ? `${p.license.replace(/[.\s]+$/, "")}. ${REWRITE_NOTE}` : REWRITE_NOTE;
    applied.add(p.id);
  }
  const undo = (p) => {
    const o = orig.get(p);
    if (!o) return false;
    p.statement = o.statement; p.license = o.license; orig.delete(p);
    return true;
  };
  return { applied: applied.size, stale: stale.size, undo };
}
