// Runs before `next build`: turns merged statements/<id>.lean files into data/statements.json,
// so formalized problems become provable targets. Naming must match tools/lint.py.
import fs from "node:fs";
import { splitLean } from "../lib/auditstatic.ts";
import path from "node:path";

const dir = path.join(process.cwd(), "statements");
const san = (id) => "S_" + id.replace(/[^A-Za-z0-9]/g, "_");
const out = {};
if (fs.existsSync(dir)) {
  for (const f of fs.readdirSync(dir)) {
    if (!f.endsWith(".lean")) continue;
    const id = f.slice(0, -5);
    const src = fs.readFileSync(path.join(dir, f), "utf8");
    // Match the placeholder accepted by tools/lint.py, not a local proof inside the type.
    // Mask comments and strings for matching only. Keep the original text for reviewers.
    const { code } = splitLean(src, true);
    const heading = /(?<![\p{ID_Continue}\p{N}_'!?])theorem\s+main(?=\s*[:({⦃\[])/u.exec(code);
    const [body, extra] = code.matchAll(/:=\s*(?:by\s+)?sorry(?![\p{ID_Continue}\p{N}_'!?])/gu);
    // Never cross into another declaration to find a missing proof.
    // A local sorry followed by more of the type or proof is not the outer body.
    const closed = body && /^\s*(?:$|(?:end|theorem|lemma|def|example|open)(?:\s|$))/.test(code.slice(body.index + body[0].length));
    const type = heading && closed && !extra && code.slice(heading.index + heading[0].length, body.index).trimEnd();
    const signature = type && !/(?:^|\s)(?:theorem|lemma|def|example)\s/u.test(type)
      ? src.slice(heading.index, heading.index + heading[0].length + type.length) : "";
    out[id] = {
      decl: `OMA.${san(id)}.main`,
      module: `OMAStatements.${san(id)}`,
      lean: signature,
      file: `statements/${f}`,
    };
  }
}
fs.writeFileSync(path.join(process.cwd(), "data", "statements.json"), JSON.stringify(out));
console.log(`statements: ${Object.keys(out).length} formalized`);
