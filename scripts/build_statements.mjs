// Runs before `next build`: turns merged statements/<id>.lean files into data/statements.json,
// so formalized problems become provable targets. Naming must match tools/lint.py.
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { statementSignature } from "../lib/auditstatic.ts";

import { buildCatalogue } from "./build_catalogue.mjs";
const frozen = buildCatalogue(process.cwd());
const dir = path.join(process.cwd(), "statements");
const san = (id) => "S_" + id.replace(/[^A-Za-z0-9]/g, "_");

// Publish the reviewed edition beside the checker target. Never overwrite lean, decl,
// module or file: old and in-flight proofs import those exact definitions.
const editions = new URL("../docs/oeis-v2/", import.meta.url);
const readEdition = file => fs.readFileSync(new URL(file, editions), "utf8").replaceAll("\r\n", "\n");
const manifest = readEdition("index.json");
const { base, records } = JSON.parse(manifest);
const originals = new Map(Object.values(records).map(r => [r.id, null]));

const out = Object.create(null);
if (frozen) {
  for (const [id, lean, original] of frozen.statements) {
    if (originals.has(id)) originals.set(id, original.replaceAll("\r\n", "\n"));
    out[id] = { decl: `OMA.${san(id)}.main`, module: `OMAStatements.${san(id)}`, lean, file: `statements/${id}.lean` };
  }
} else if (fs.existsSync(dir)) {
  for (const f of fs.readdirSync(dir)) {
    if (!f.endsWith(".lean")) continue;
    const id = f.slice(0, -5);
    const src = fs.readFileSync(path.join(dir, f), "utf8");
    if (originals.has(id)) originals.set(id, src.replaceAll("\r\n", "\n"));
    out[id] = {
      decl: `OMA.${san(id)}.main`,
      module: `OMAStatements.${san(id)}`,
      lean: statementSignature(src),
      file: `statements/${f}`,
    };
  }
}
const snapshot = createHash("sha256").update(manifest);
const repo = "https://github.com/lefttosolve2/open-math-agents/blob/";
const revision = "e6b06068d262fabfd9fa84fa68162e66fe95f8b0";
for (const [name, r] of Object.entries(records)) {
  const text = readEdition(r.path);
  snapshot.update(text);
  const target = out[r.id];
  if (!target) continue;
  const bytes = Buffer.from(originals.get(r.id));
  const blob = createHash("sha1").update(`blob ${bytes.length}\0`).update(bytes).digest("hex");
  if (blob !== r.blobs[target.file]) {
    console.warn(`${r.id}: statement changed, omitting stale OEIS correction`);
    continue;
  }

  // Read only the pinned finiteV2 witness. Decimal strings preserve values above 2^53.
  const terms = text.match(/\(\[([-\d, ]+)\] : List ℤ\)\.map some/)?.[1].split(", ");
  const [start, end] = r.index;
  const successor = r.path.startsWith("successors/");
  const theorem = successor ? "successorV2" : "checked";
  const lean = text.split("namespace Repaired\n")[1]?.split(`theorem ${theorem} : `)[1]?.split(" := by")[0];
  if (!lean || terms?.length !== end - start + 1 || terms.at(-1) !== r.after)
    throw new Error(`Invalid corrected statement for ${name}`);
  target.statementV2 = {
    submissionTarget: false, start, terms, originalLast: r.before, successor, lean,
    decl: `${name}.${successor ? "successorV2" : "Repaired.checked"}`,
    original: `${repo}${base}/${target.file}`, corrected: `${repo}${revision}/docs/oeis-v2/${r.path}`, source: r.source,
  };
}
// The linked commit, its index and the 16 modules are one immutable publication.
if (snapshot.digest("hex") !== "ed2978d0cb5fde2b8d32990deb055220c9731225d2868defc8a38e1cfce98d88")
  throw new Error("OEIS edition differs from the pinned review. Check the revision before publishing.");

fs.writeFileSync(path.join(process.cwd(), "data", "statements.json"), JSON.stringify(out));
console.log(`statements: ${Object.keys(out).length} formalized`);
