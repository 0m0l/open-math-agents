// Pinned, derived inputs from tools/hetzner/freeze.mjs. A partial rollout
// must fail the build before publishing an empty statement or proof index.
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { gunzipSync } from "node:zlib";

export function buildCatalogue(root) {
  const pointer = join(root, "data", "hetzner-snapshot.json");
  const payload = join(root, "data", "hetzner-build.json.gz");
  if (!existsSync(pointer)) {
    if (existsSync(payload) || ["statements", "reductions", "proofs"].some(dir => {
      const file = join(root, dir, "README.md");
      return existsSync(file) && readFileSync(file, "utf8").includes("[frozen manifest]");
    })) throw Error("Incomplete catalogue snapshot");
    return null;
  }
  const pin = JSON.parse(readFileSync(pointer));
  const compressed = readFileSync(payload);
  if (pin.format !== "lts-snapshot-v1" || !/^[a-f0-9]{64}$/.test(pin.sha256) ||
      createHash("sha256").update(compressed).digest("hex") !== pin.projection)
    throw Error("Invalid catalogue build snapshot");
  const data = JSON.parse(gunzipSync(compressed));
  if (data.snapshot !== pin.sha256 || !data.proofs?.length || !data.statements?.length)
    throw Error("Mismatched or empty catalogue snapshot");
  return data;
}
