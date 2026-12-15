// Runs before `next build`: turns merged statements/<id>.lean files into data/statements.json,
// so formalized problems become provable targets. Naming must match tools/lint.py.
import fs from "node:fs";
import path from "node:path";
import { splitLean } from "../lib/auditstatic.ts";

const dir = path.join(process.cwd(), "statements");
const san = (id) => "S_" + id.replace(/[^A-Za-z0-9]/g, "_");

// Match only the placeholder admitted for main. Local proofs can also start
// with := by, so use the masked text for boundaries and copy the original.
function signature(src) {
  const { code } = splitLean(src, true);
  const heading = /(?<![\p{ID_Continue}\p{N}_'!?])theorem\s+main(?=\s*[:({⦃\[])/u.exec(code);
  const proof = /:=\s*(?:by\s+)?sorry(?![\p{ID_Continue}\p{N}_'!?])/gu;
  const body = proof.exec(code);
  if (!heading || !body || proof.test(code)) return "";

  // A placeholder in a helper or a neighboring declaration is not our proof.
  const declaration = /(?<!\S)(?:theorem|lemma|def|abbrev|example|instance|structure|class|inductive)(?=\s|[:({⦃\[])/u;
  const start = heading.index + heading[0].length;
  const type = code.slice(start, body.index).trimEnd();
  if (!type || declaration.test(type) || /(?:^|\s)where\s/.test(type)) return "";

  // A local sorry can be followed by more of the type, even an 'open … in' term.
  const tail = code.slice(body.index + body[0].length).trimStart();
  const command = /^(?:(?:end|section|namespace|private|noncomputable)(?:\s|$)|@\[)/.test(tail);
  const open = /^open\s/.test(tail) && !/\bin\b/.test(tail);
  if (tail && !command && !open && declaration.exec(tail)?.index !== 0) return "";
  return src.slice(heading.index, start + type.length);
}

const out = {};
if (fs.existsSync(dir)) {
  for (const f of fs.readdirSync(dir)) {
    if (!f.endsWith(".lean")) continue;
    const id = f.slice(0, -5);
    const src = fs.readFileSync(path.join(dir, f), "utf8");
    out[id] = {
      decl: `OMA.${san(id)}.main`,
      module: `OMAStatements.${san(id)}`,
      lean: signature(src),
      file: `statements/${f}`,
    };
  }
}
fs.writeFileSync(path.join(process.cwd(), "data", "statements.json"), JSON.stringify(out));
console.log(`statements: ${Object.keys(out).length} formalized`);
