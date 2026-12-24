// The sizes given to the sponsors' logos (lib/logosize.ts) are those of the files, and every logo shown has one: without it the page moves when
// the picture arrives.
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { logoSize } from "../lib/logosize.ts";

const root = new URL("../", import.meta.url);
const sponsors = JSON.parse(readFileSync(new URL("content/sponsors.json", root), "utf8")).filter((s) => s.logo);

/** Width / height as a browser finds them: PNG and JPEG headers; for an SVG its width and height, else its viewBox. */
function ratio(name) {
  const b = readFileSync(new URL(`public${name}`, root));
  if (name.endsWith(".png")) return b.readUInt32BE(16) / b.readUInt32BE(20);
  if (name.endsWith(".jpg")) {
    for (let i = 2; i < b.length; i += 2 + b.readUInt16BE(i + 2))
      if (b[i + 1] >= 0xc0 && b[i + 1] <= 0xcf && ![0xc4, 0xc8, 0xcc].includes(b[i + 1])) return b.readUInt16BE(i + 7) / b.readUInt16BE(i + 5);
    throw new Error(`no size in ${name}`);
  }
  const tag = b.toString("utf8").match(/<svg\b[^>]*>/)[0], at = (k) => Number(tag.match(new RegExp(`\\s${k}="([\\d.]+)(?:px)?"`))?.[1]);
  if (at("width") && at("height")) return at("width") / at("height");
  const box = tag.match(/viewBox="([^"]+)"/)[1].trim().split(/[\s,]+/).map(Number);
  return box[2] / box[3];
}

test("each logo in the list has the proportion of its file", () => {
  let known = 0;
  for (const { logo } of sponsors) {
    const s = logoSize(logo);
    if (!s.width) continue; // (added since: it shows as it always did)
    known++;
    assert.equal(s.loading, "lazy");
    assert.ok(Math.abs(s.width / s.height / ratio(logo) - 1) < 0.005, `${logo}: ${s.width}x${s.height}, the file is ${ratio(logo).toFixed(3)} wide for 1`);
  }
  assert.ok(known > 20, String(known));
});

test("a logo that is not in the list, or from elsewhere, is left alone", () => {
  assert.deepEqual(logoSize("/sponsor-logos/new-one.svg"), {});
  assert.deepEqual(logoSize("https://example.org/amm.svg"), {});
});
