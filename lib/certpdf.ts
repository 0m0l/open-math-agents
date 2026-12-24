/**
 * The PDF certificate: one A4 page made from a CertSheet (lib/certsheet-core.ts), in the visitor's browser and only when
 * they ask for it (components/CertPdf.tsx loads this file on that click). No library: a small writer of PDF 1.7 that
 * embeds the glyphs it uses from plain TrueType files (app/fonts/cert, and KaTeX's own fonts for formulas), so the text can
 * be selected and searched. Pure: bytes in, bytes out, no DOM and no network, so node --test runs it.
 *
 * A character that none of the fonts has (Chinese, Arabic, ...: a font for them weighs megabytes) is drawn by the
 * visitor's own system through `raster` and embedded as a one-colour picture inside a font, with its text kept: it can be
 * selected and copied like the rest.
 */
import type { CertSheet } from "@/lib/certsheet-core";
import { qrCode } from "@/lib/qr";

/** One unbreakable piece of a formula, measured from the page (lib/certmath.ts). Units: the surrounding font size; y goes up from the baseline. */
export type MathBox = {
  w: number; h: number; d: number;
  glyphs: { f: string; c: string; x: number; y: number; s: number }[];
  rules: { x: number; y: number; w: number; h: number }[];
  paths: { d: string; m: [number, number, number, number, number, number]; clip: [number, number, number, number] }[];
};
export type TitlePart = string | { tex: string; boxes: MathBox[] };
/** A one-colour picture of a text: bits (1: ink, rows padded to bytes), in pixels of a font size of `em` pixels. */
export type Raster = { w: number; h: number; bits: Uint8Array; left: number; top: number; adv: number; em: number };
export type CertFonts = Record<string, Uint8Array>; // serif, sans, bold, math, and KaTeX's by file name
export type CertPdfInput = { sheet: CertSheet; fonts: CertFonts; title?: TitlePart[]; raster?: (text: string) => Raster | null };

// ---- TrueType --------------------------------------------------------------------------------------------------------
type Face = {
  upem: number; ascent: number; descent: number; cap: number; bbox: number[]; italic: number; long: boolean;
  data: DataView; tables: Map<string, [number, number]>; map: Map<number, number>; widths: (g: number) => number;
};
function readFace(bytes: Uint8Array): Face {
  const v = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const tables = new Map<string, [number, number]>();
  for (let i = 0, n = v.getUint16(4); i < n; i++) {
    const o = 12 + i * 16;
    tables.set(String.fromCharCode(...bytes.subarray(o, o + 4)), [v.getUint32(o + 8), v.getUint32(o + 12)]);
  }
  const at = (t: string) => {
    const e = tables.get(t);
    if (!e) throw new Error(`certificate font: no ${t} table`);
    return e[0];
  };
  const head = at("head"), hhea = at("hhea"), hmtx = at("hmtx"), upem = v.getUint16(head + 18), nh = v.getUint16(hhea + 34);
  const os2 = tables.get("OS/2")?.[0], post = tables.get("post")?.[0];
  const map = new Map<number, number>();
  const cmap = at("cmap");
  let best = -1, format = 0;
  for (let i = 0, n = v.getUint16(cmap + 2); i < n; i++) {
    const platform = v.getUint16(cmap + 4 + i * 8), o = cmap + v.getUint32(cmap + 8 + i * 8), f = v.getUint16(o);
    if ((platform === 0 || platform === 3) && (f === 12 || (f === 4 && format !== 12))) { best = o; format = f; }
  }
  if (format === 12) {
    for (let i = 0, n = v.getUint32(best + 12); i < n; i++) {
      const o = best + 16 + i * 12, a = v.getUint32(o), b = v.getUint32(o + 4), g = v.getUint32(o + 8);
      for (let c = a; c <= b; c++) map.set(c, g + c - a);
    }
  } else if (format === 4) {
    const n = v.getUint16(best + 6) / 2, end = best + 14, start = end + 2 * n + 2, delta = start + 2 * n, range = delta + 2 * n;
    for (let i = 0; i < n; i++) {
      const a = v.getUint16(start + 2 * i), b = v.getUint16(end + 2 * i), d = v.getUint16(delta + 2 * i), r = v.getUint16(range + 2 * i);
      for (let c = a; c <= b && c < 0xffff; c++) {
        let g = r ? v.getUint16(range + 2 * i + r + 2 * (c - a)) : c;
        if (g || !r) g = (g + d) & 0xffff;
        if (g) map.set(c, g);
      }
    }
  } else throw new Error("certificate font: no character map");
  return {
    upem, ascent: v.getInt16(hhea + 4), descent: v.getInt16(hhea + 6), cap: os2 !== undefined && v.getUint16(os2) >= 2 ? v.getInt16(os2 + 88) : Math.round(upem * 0.7),
    bbox: [36, 38, 40, 42].map((o) => v.getInt16(head + o)), italic: post !== undefined ? v.getInt32(post + 4) / 65536 : 0,
    long: v.getInt16(head + 50) === 1, data: v, tables, map, widths: (g) => v.getUint16(hmtx + 4 * Math.min(g, nh - 1)),
  };
}

/** One glyph's outline without its hinting instructions, its components' numbers passed through `to`. */
function outline(f: Face, g: number, to: (g: number) => number): Uint8Array {
  const v = f.data, loca = f.tables.get("loca")![0], glyf = f.tables.get("glyf")![0];
  const off = (i: number) => glyf + (f.long ? v.getUint32(loca + 4 * i) : 2 * v.getUint16(loca + 2 * i));
  const a = off(g), b = off(g + 1);
  if (b <= a) return new Uint8Array(0);
  const src = new Uint8Array(v.buffer, v.byteOffset + a, b - a), n = v.getInt16(a);
  if (n >= 0) {
    const o = 10 + 2 * n, len = v.getUint16(a + o), out = new Uint8Array(src.length - len);
    out.set(src.subarray(0, o));
    out.set(src.subarray(o + 2 + len), o + 2);
    return out;
  }
  const out = src.slice(), w = new DataView(out.buffer);
  for (let o = 10; ;) {
    const flags = w.getUint16(o);
    w.setUint16(o, flags & ~0x100);
    w.setUint16(o + 2, to(w.getUint16(o + 2)));
    o += 4 + (flags & 1 ? 4 : 2) + (flags & 8 ? 2 : flags & 0x40 ? 4 : flags & 0x80 ? 8 : 0);
    if (!(flags & 0x20)) return out.slice(0, o);
  }
}

/** A TrueType file holding only the glyphs of `used` (old numbers, in their new order); composites add their parts. */
function subsetFace(f: Face, used: number[]): Uint8Array {
  const order = [...used], index = new Map(order.map((g, i) => [g, i]));
  const to = (g: number) => {
    if (!index.has(g)) { index.set(g, order.length); order.push(g); }
    return index.get(g)!;
  };
  const parts: Uint8Array[] = [];
  for (let i = 0; i < order.length; i++) parts.push(outline(f, order[i], to));
  const n = order.length, loca = new DataView(new ArrayBuffer(4 * n + 4)), hmtx = new DataView(new ArrayBuffer(4 * n));
  let size = 0;
  parts.forEach((p, i) => {
    size += (p.length + 3) & ~3;
    loca.setUint32(4 * i + 4, size);
    hmtx.setUint16(4 * i, f.widths(order[i]));
    if (p.length) hmtx.setInt16(4 * i + 2, new DataView(p.buffer, p.byteOffset).getInt16(2)); // left bearing = xMin
  });
  const glyf = new Uint8Array(size);
  parts.forEach((p, i) => glyf.set(p, loca.getUint32(4 * i)));
  const copy = (t: string) => {
    const [o, l] = f.tables.get(t)!;
    return new Uint8Array(f.data.buffer, f.data.byteOffset + o, l).slice();
  };
  const head = copy("head"), hhea = copy("hhea"), maxp = copy("maxp");
  new DataView(head.buffer).setUint32(8, 0);
  new DataView(head.buffer).setInt16(50, 1);
  new DataView(hhea.buffer).setUint16(34, n);
  new DataView(maxp.buffer).setUint16(4, n);
  const list: [string, Uint8Array][] = [["glyf", glyf], ["head", head], ["hhea", hhea], ["hmtx", new Uint8Array(hmtx.buffer)], ["loca", new Uint8Array(loca.buffer)], ["maxp", maxp]];
  let at = 12 + 16 * list.length;
  const out = new Uint8Array(at + list.reduce((a, [, t]) => a + ((t.length + 3) & ~3), 0)), w = new DataView(out.buffer);
  w.setUint32(0, 0x10000); w.setUint16(4, list.length); w.setUint16(6, 64); w.setUint16(8, 2); w.setUint16(10, 16 * list.length - 64);
  list.forEach(([tag, t], i) => {
    out.set(t, at);
    let sum = 0;
    for (let k = 0; k < t.length; k += 4) sum = (sum + w.getUint32(at + k)) >>> 0;
    const o = 12 + 16 * i;
    for (let k = 0; k < 4; k++) out[o + k] = tag.charCodeAt(k);
    w.setUint32(o + 4, sum); w.setUint32(o + 8, at); w.setUint32(o + 12, t.length);
    at += (t.length + 3) & ~3;
  });
  return out;
}

// ---- PDF -------------------------------------------------------------------------------------------------------------
const latin = (s: string) => Uint8Array.from(s, (c) => c.charCodeAt(0) & 255);
const num = (x: number) => { const s = String(Math.round(x * 1000) / 1000); return s === "-0" ? "0" : s; };
const hex = (x: number, n = 4) => x.toString(16).toUpperCase().padStart(n, "0");
const utf16 = (s: string) => Array.from({ length: s.length }, (_, i) => hex(s.charCodeAt(i))).join("");
/** A text of the document (title, author, ...), any script. */
const textString = (s: string) => `<FEFF${utf16(s)}>`;
/** An address inside a PDF string: ASCII (the sheet's addresses are encoded already), with ( ) \ escaped. */
const uriString = (s: string) => `(${s.replace(/[^\x21-\x7E]/g, encodeURIComponent).replace(/[\\()]/g, (c) => `\\${c}`)})`;

async function deflate(b: Uint8Array): Promise<Uint8Array | null> {
  if (typeof CompressionStream === "undefined") return null; // (an old browser: the file is larger, not wrong)
  const s = new Blob([b as BlobPart]).stream().pipeThrough(new CompressionStream("deflate"));
  return new Uint8Array(await new Response(s).arrayBuffer());
}

class Doc {
  objects: Uint8Array[] = [];
  reserve(): number { return this.objects.push(new Uint8Array(0)); }
  put(id: number, body: string) { this.objects[id - 1] = latin(body); return id; }
  add(body: string) { return this.put(this.reserve(), body); }
  async stream(dict: string, data: Uint8Array) {
    const id = this.reserve(), z = await deflate(data), d = z && z.length < data.length ? z : data;
    const head = latin(`<<${dict}/Length ${d.length}${d === z ? "/Filter/FlateDecode" : ""}>>\nstream\n`), tail = latin("\nendstream");
    const out = new Uint8Array(head.length + d.length + tail.length);
    out.set(head); out.set(d, head.length); out.set(tail, head.length + d.length);
    this.objects[id - 1] = out;
    return id;
  }
  file(root: number, info: number): Uint8Array {
    const chunks: Uint8Array[] = [], offsets: number[] = [];
    let at = 0;
    const push = (b: Uint8Array) => { chunks.push(b); at += b.length; };
    push(latin("%PDF-1.7\n%\xE2\xE3\xCF\xD3\n"));
    this.objects.forEach((o, i) => { offsets.push(at); push(latin(`${i + 1} 0 obj\n`)); push(o); push(latin("\nendobj\n")); });
    const xref = at;
    push(latin(`xref\n0 ${offsets.length + 1}\n0000000000 65535 f \n${offsets.map((o) => `${String(o).padStart(10, "0")} 00000 n \n`).join("")}trailer\n<</Size ${offsets.length + 1}/Root ${root} 0 R/Info ${info} 0 R>>\nstartxref\n${xref}\n%%EOF\n`));
    const out = new Uint8Array(at);
    let o = 0;
    for (const c of chunks) { out.set(c, o); o += c.length; }
    return out;
  }
}

type Used = { key: string; face: Face; order: number[]; index: Map<number, number>; text: Map<number, string> };
type Pic = { code: number; r: Raster; text: string };
type Run = { font: string; codes: string; w: number };
const TYPE3 = "X";
/** Scripts drawn sign by sign; any other script without a font is drawn word by word, so that its letters join as they should. */
const SIGNS = /[\p{Script=Han}\p{Script=Hiragana}\p{Script=Katakana}\p{Script=Hangul}\u3000-\u303F\uFF00-\uFFEF]/u;
const HIDDEN = /[\u0000-\u001F\u007F-\u009F\u00AD\u200B-\u200F\u202A-\u202E\u2060-\u2069\uFEFF]/g;

/** The fonts of one document: which glyphs were used, and text turned into runs of glyph codes. */
class Fonts {
  used = new Map<string, Used>();
  pics = new Map<string, Pic | null>();
  files: CertFonts;
  raster: CertPdfInput["raster"];
  constructor(files: CertFonts, raster: CertPdfInput["raster"]) { this.files = files; this.raster = raster; }
  get(key: string): Used {
    let u = this.used.get(key);
    if (!u) {
      if (!this.files[key]) throw new Error(`certificate font missing: ${key}`);
      u = { key, face: readFace(this.files[key]), order: [0], index: new Map([[0, 0]]), text: new Map() };
      this.used.set(key, u);
    }
    return u;
  }
  has(key: string, c: string) { return this.get(key).face.map.has(c.codePointAt(0)!); }
  glyph(key: string, c: string): { code: string; w: number } {
    const u = this.get(key), g = u.face.map.get(c.codePointAt(0)!) ?? 0;
    let i = u.index.get(g);
    if (i === undefined) { i = u.order.length; u.index.set(g, i); u.order.push(g); }
    if (!u.text.has(i)) u.text.set(i, c);
    return { code: hex(i), w: u.face.widths(g) / u.face.upem };
  }
  /** The text as runs, each character in the first font of `chain` that has it; w in units of the font size. */
  runs(text: string, chain: string[]): Run[] {
    const out: Run[] = [];
    const add = (font: string, codes: string, w: number) => {
      const last = out[out.length - 1];
      if (last?.font === font) { last.codes += codes; last.w += w; } else out.push({ font, codes, w });
    };
    let lost = "";
    const draw = () => {
      for (const piece of !lost ? [] : SIGNS.test(lost) ? [...lost] : [lost]) {
        let p = this.pics.get(piece);
        if (p === undefined) {
          const r = this.pics.size < 250 ? this.raster?.(piece) ?? null : null;
          p = r && { code: this.pics.size + 1, r, text: piece };
          this.pics.set(piece, p);
        }
        if (p) add(TYPE3, hex(p.code, 2), p.r.adv);
        else { const g = this.glyph(chain[0], "?"); add(chain[0], g.code, g.w); }
      }
      lost = "";
    };
    for (const c of text.normalize("NFC").replace(/\s/g, " ").replace(HIDDEN, "")) {
      const key = chain.find((k) => this.has(k, c));
      if (!key) { lost += c; continue; }
      draw();
      const g = this.glyph(key, c);
      add(key, g.code, g.w);
    }
    draw();
    return out;
  }
  width(text: string, chain: string[]) { return this.runs(text, chain).reduce((a, r) => a + r.w, 0); }

  async write(doc: Doc): Promise<string> {
    const names: string[] = [];
    let tag = 0;
    for (const u of this.used.values()) {
      if (u.order.length < 2) continue;
      const f = u.face, k = 1000 / f.upem, name = `${"ABCDEFGHIJKLMNOPQRSTUVWXYZ"[tag++ % 26]}LTSOL+${u.key.replace(/[^A-Za-z0-9-]/g, "")}`;
      const file = subsetFace(f, u.order);
      const ff = await doc.stream(`/Length1 ${file.length}`, file);
      const desc = doc.add(`<</Type/FontDescriptor/FontName/${name}/Flags 4/FontBBox[${f.bbox.map((x) => Math.round(x * k)).join(" ")}]/ItalicAngle ${num(f.italic)}/Ascent ${Math.round(f.ascent * k)}/Descent ${Math.round(f.descent * k)}/CapHeight ${Math.round(f.cap * k)}/StemV 80/FontFile2 ${ff} 0 R>>`);
      const cid = doc.add(`<</Type/Font/Subtype/CIDFontType2/BaseFont/${name}/CIDSystemInfo<</Registry(Adobe)/Ordering(Identity)/Supplement 0>>/FontDescriptor ${desc} 0 R/CIDToGIDMap/Identity/W[0[${u.order.map((g) => num(f.widths(g) * k)).join(" ")}]]>>`);
      const uni = await doc.stream("", latin(toUnicode([...u.text].map(([i, t]) => [hex(i), t]), 2)));
      names.push(`/${u.key} ${doc.add(`<</Type/Font/Subtype/Type0/BaseFont/${name}/Encoding/Identity-H/DescendantFonts[${cid} 0 R]/ToUnicode ${uni} 0 R>>`)} 0 R`);
    }
    const pics = [...this.pics.values()].filter((p): p is Pic => !!p);
    if (pics.length) {
      const last = Math.max(...pics.map((p) => p.code)), all = Array.from({ length: last }, (_, i) => pics.find((p) => p.code === i + 1));
      const procs: string[] = [], images: string[] = [], box = [0, 0, 0, 0];
      for (const { code, r } of pics) {
        const img = await doc.stream(`/Type/XObject/Subtype/Image/ImageMask true/Width ${r.w}/Height ${r.h}/BitsPerComponent 1/Decode[1 0]`, r.bits);
        const s = 1000 / r.em, x = r.left * s, y = (r.top - r.h) * s, x2 = x + r.w * s, y2 = r.top * s;
        box[0] = Math.min(box[0], x); box[1] = Math.min(box[1], y); box[2] = Math.max(box[2], x2); box[3] = Math.max(box[3], y2);
        const cp = await doc.stream("", latin(`${num(r.adv * 1000)} 0 ${num(x)} ${num(y)} ${num(x2)} ${num(y2)} d1\nq ${num(x2 - x)} 0 0 ${num(y2 - y)} ${num(x)} ${num(y)} cm /I${code} Do Q`));
        images.push(`/I${code} ${img} 0 R`);
        procs.push(`/g${code} ${cp} 0 R`);
      }
      const uni = await doc.stream("", latin(toUnicode(pics.map((p) => [hex(p.code, 2), p.text]), 1)));
      names.push(`/${TYPE3} ${doc.add(`<</Type/Font/Subtype/Type3/FontBBox[${box.map(num).join(" ")}]/FontMatrix[0.001 0 0 0.001 0 0]/FirstChar 1/LastChar ${last}/Widths[${all.map((p) => num((p?.r.adv ?? 0) * 1000)).join(" ")}]/Encoding<</Type/Encoding/Differences[1${all.map((p, i) => (p ? `/g${i + 1}` : "/.notdef")).join("")}]>>/CharProcs<<${procs.join("")}>>/Resources<</XObject<<${images.join("")}>>>>/ToUnicode ${uni} 0 R>>`)} 0 R`);
    }
    return `<<${names.join("")}>>`;
  }
}
function toUnicode(pairs: [string, string][], bytes: number): string {
  const blocks: string[] = [];
  for (let i = 0; i < pairs.length; i += 100) {
    const p = pairs.slice(i, i + 100);
    blocks.push(`${p.length} beginbfchar\n${p.map(([c, t]) => `<${c}> <${utf16(t)}>`).join("\n")}\nendbfchar`);
  }
  return `/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n/CIDSystemInfo <</Registry (Adobe)/Ordering (UCS)/Supplement 0>> def\n/CMapName /Adobe-Identity-UCS def\n/CMapType 2 def\n1 begincodespacerange\n<${"00".repeat(bytes)}> <${"FF".repeat(bytes)}>\nendcodespacerange\n${blocks.join("\n")}\nendcmap\nCMapName currentdict /CMap defineresource pop\nend\nend`;
}

/** An SVG path (KaTeX's stretched signs: M L H V C S Q T Z, either case) as PDF operators. */
export function pathOps(d: string): string {
  const out: string[] = [];
  let x = 0, y = 0, sx = 0, sy = 0, cx = 0, cy = 0, prev = "";
  const curve = (a: number, b: number, c: number, e: number, f: number, g: number) => { out.push(`${[a, b, c, e, f, g].map(num).join(" ")} c`); cx = c; cy = e; x = f; y = g; };
  for (const m of d.matchAll(/([a-zA-Z])([^a-zA-Z]*)/g)) {
    const up = m[1].toUpperCase(), rel = m[1] !== up, a = (m[2].match(/-?(?:\d+\.?\d*|\.\d+)/g) ?? []).map(Number);
    const step = ({ M: 2, L: 2, H: 1, V: 1, C: 6, S: 4, Q: 4, T: 2, Z: 0 } as Record<string, number>)[up];
    if (step === undefined) throw new Error(`certificate path: ${m[1]}`);
    if (up === "Z") { out.push("h"); x = sx; y = sy; prev = up; continue; }
    for (let i = 0; i + step <= a.length; i += step) {
      const p = a.slice(i, i + step), ox = rel ? x : 0, oy = rel ? y : 0;
      if (up === "M" || up === "L") {
        x = p[0] + ox; y = p[1] + oy;
        const start = up === "M" && i === 0;
        if (start) { sx = x; sy = y; }
        out.push(`${num(x)} ${num(y)} ${start ? "m" : "l"}`);
      } else if (up === "H" || up === "V") {
        if (up === "H") x = p[0] + ox; else y = p[0] + oy;
        out.push(`${num(x)} ${num(y)} l`);
      } else if (up === "C") curve(p[0] + ox, p[1] + oy, p[2] + ox, p[3] + oy, p[4] + ox, p[5] + oy);
      else if (up === "S") {
        const [a1, b1] = /[CS]/.test(prev) ? [2 * x - cx, 2 * y - cy] : [x, y];
        curve(a1, b1, p[0] + ox, p[1] + oy, p[2] + ox, p[3] + oy);
      } else {
        const [qx, qy] = up === "Q" ? [p[0] + ox, p[1] + oy] : /[QT]/.test(prev) ? [2 * x - cx, 2 * y - cy] : [x, y];
        const ex = p[step - 2] + ox, ey = p[step - 1] + oy;
        curve(x + (2 / 3) * (qx - x), y + (2 / 3) * (qy - y), ex + (2 / 3) * (qx - ex), ey + (2 / 3) * (qy - ey), ex, ey);
        cx = qx; cy = qy;
      }
      prev = up;
    }
  }
  return out.join("\n");
}

// ---- the page --------------------------------------------------------------------------------------------------------
const W = 595.28, H = 841.89, LEFT = 66, WIDE = W - 2 * LEFT;
// The site's light colours (app/globals.css :root).
const INK = "0 0 0", MUTED = "0.2 0.2 0.2", FAINT = "0.42 0.42 0.42", ACCENT = "0.078 0.322 0.722", LINE = "0.788 0.847 0.961";
const TONE = { ok: ["0.102 0.498 0.216", "0.918 0.965 0.925"], warn: ["0.541 0.294 0.031", "1 0.965 0.91"], plain: [ACCENT, "0.933 0.957 1"] } as const;
const SANS = ["sans", "serif", "math"], BOLD = ["bold", "serif", "math"], SERIF = ["serif", "math"];
type Atom = { w: number; space: boolean; text?: string; box?: MathBox; alt?: string };

class Page {
  ops: string[] = [];
  links: { x: number; y: number; w: number; h: number; href: string }[] = [];
  fonts: Fonts;
  constructor(fonts: Fonts) { this.fonts = fonts; }
  /** One line of text; y from the top of the page to its baseline. */
  text(s: string, x: number, y: number, size: number, chain: string[], color = INK, o: { track?: number; href?: string } = {}) {
    let at = x;
    const track = o.track ?? 0;
    this.ops.push(`${color} rg`);
    if (track) this.ops.push(`/Span <</ActualText ${textString(s)}>> BDC`); // (spaced letters are still read as a word)
    for (const r of this.fonts.runs(s, chain)) {
      this.ops.push(`BT /${r.font} ${num(size)} Tf ${num(track)} Tc 1 0 0 1 ${num(at)} ${num(H - y)} Tm <${r.codes}> Tj ET`);
      at += r.w * size + (r.codes.length / (r.font === TYPE3 ? 2 : 4)) * track;
    }
    if (track) this.ops.push("EMC");
    if (o.href) this.links.push({ x, y: y - size * 0.8, w: at - x, h: size * 1.1, href: o.href });
  }
  width(s: string, size: number, chain: string[], track = 0) { return this.fonts.width(s, chain) * size + track * [...s].length; }
  center(s: string, y: number, size: number, chain: string[], color = INK, track = 0) { this.text(s, (W - this.width(s, size, chain, track) + track) / 2, y, size, chain, color, { track }); }
  /** Lines no wider than `wide`: broken at spaces, and a longer word (an id, an address) after its punctuation or anywhere. */
  wrap(s: string, size: number, chain: string[], wide: number): string[] {
    const lines: string[] = [], fits = (t: string) => this.width(t, size, chain) <= wide;
    let line = "";
    for (const word of s.split(/\s+/).filter(Boolean)) {
      const next = line ? `${line} ${word}` : word;
      if (fits(next)) { line = next; continue; }
      if (line) lines.push(line);
      line = "";
      if (fits(word)) { line = word; continue; }
      for (const piece of word.match(/[^._\-/?&=]*[._\-/?&=]+|[^._\-/?&=]+/g) ?? [word]) {
        if (fits(line + piece)) { line += piece; continue; }
        if (fits(piece)) { lines.push(line); line = piece; continue; }
        for (const c of piece) { if (!fits(line + c)) { lines.push(line); line = ""; } line += c; }
      }
    }
    return line ? [...lines, line] : lines;
  }
  rect(x: number, y: number, w: number, h: number, color: string) { this.ops.push(`${color} rg ${num(x)} ${num(H - y - h)} ${num(w)} ${num(h)} re f`); }
  frame(inset: number, width: number, color: string) { this.ops.push(`${color} RG ${width} w ${num(inset)} ${num(inset)} ${num(W - 2 * inset)} ${num(H - 2 * inset)} re S`); }
  rule(y: number) { this.ops.push(`${LINE} RG 0.6 w ${num(LEFT)} ${num(H - y)} m ${num(W - LEFT)} ${num(H - y)} l S`); }

  atoms(parts: TitlePart[]): Atom[] {
    const out: Atom[] = [];
    let space = false;
    for (const p of parts) {
      if (typeof p !== "string") {
        p.boxes.forEach((box, i) => { out.push({ w: box.w, space: i === 0 && space, box, alt: i === 0 ? p.tex : "" }); });
        space = false;
        continue;
      }
      for (const t of p.match(/\s+|\S+/g) ?? []) {
        if (/^\s/.test(t)) { space = true; continue; }
        out.push({ w: this.fonts.width(t, SERIF), space, text: t });
        space = false;
      }
    }
    return out;
  }
  span(line: Atom[], size: number, gap: number) { return line.reduce((s, a, i) => s + a.w * size + (i && a.space ? gap : 0), 0); }
  /** The title's lines at a size, or null when a word or a formula is wider than the page. */
  titleLines(atoms: Atom[], size: number): Atom[][] | null {
    const gap = this.fonts.width(" ", SERIF) * size, lines: Atom[][] = [];
    // what may not be parted ("$p$-adic"); the pieces of one formula may
    const words: Atom[][] = [];
    for (const a of atoms) {
      const last = words[words.length - 1], prev = last?.[last.length - 1];
      if (!prev || a.space || (a.box && prev.box)) words.push([a]); else last.push(a);
    }
    for (const w of words) {
      if (this.span(w, size, 0) > WIDE) return null;
      const line = lines[lines.length - 1];
      if (line && this.span([...line, ...w], size, gap) <= WIDE) line.push(...w); else lines.push([...w]);
    }
    return lines;
  }
  box(b: MathBox, x: number, y: number, size: number) {
    const at = (px: number, py: number) => `${num(x + px * size)} ${num(H - y + py * size)}`;
    for (const g of b.glyphs) this.ops.push(`BT /${g.f} ${num(g.s * size)} Tf 0 Tc 1 0 0 1 ${at(g.x, g.y)} Tm <${this.fonts.glyph(g.f, g.c).code}> Tj ET`);
    for (const r of b.rules) this.ops.push(`${at(r.x, r.y)} ${num(r.w * size)} ${num(r.h * size)} re f`);
    for (const p of b.paths) {
      const [a, c, e, f, tx, ty] = p.m, [cx, cy, cw, ch] = p.clip;
      this.ops.push(`q ${at(cx, cy)} ${num(cw * size)} ${num(ch * size)} re W n ${[a, c, e, f].map((v) => (v * size).toFixed(6)).join(" ")} ${at(tx, ty)} cm\n${pathOps(p.d)}\nf Q`);
    }
  }
  /** Draws the title centred from `top`; gives back the y under it. */
  title(lines: Atom[][], size: number, top: number): number {
    const gap = this.fonts.width(" ", SERIF) * size;
    let y = top;
    for (const l of lines) {
      let x = (W - this.span(l, size, gap)) / 2;
      y += Math.max(0.8, ...l.map((a) => a.box?.h ?? 0)) * size;
      l.forEach((a, i) => {
        if (i && a.space) x += gap;
        if (a.box) {
          // (its source is what is read out, searched and copied)
          this.ops.push(`${INK} rg /Span <</ActualText ${textString(a.alt ? `$${a.alt}$${l[i + 1]?.space ? " " : ""}` : "")}>> BDC`);
          this.box(a.box, x, y, size);
          this.ops.push("EMC");
        } else this.text(a.text! + (i === l.length - 1 || l[i + 1].space ? " " : ""), x, y, size, SERIF);
        x += a.w * size;
      });
      y += (Math.max(0.3, ...l.map((a) => a.box?.d ?? 0)) + 0.1) * size;
    }
    return y;
  }
}

/** Lays the page out at a body size; false when it does not fit. */
function layout(p: Page, s: CertSheet, title: TitlePart[], body: number, sizes: number[]): boolean {
  const lead = body * 1.45;
  p.frame(26, 1.6, ACCENT);
  p.frame(32, 0.6, LINE);
  p.center("Left to Solve", 72, 20, SERIF);
  p.center("CERTIFICATE OF CONTRIBUTION", 92, 8, BOLD, ACCENT, 1.8);
  p.center("This certifies that", 122, 10, SANS, MUTED);
  const name = `@${s.handle}`;
  p.center(name, 154, Math.min(30, (30 * WIDE) / p.width(name, 30, SERIF)), SERIF);
  let y = 178;
  for (const l of p.wrap(s.lead, 10.5, SANS, WIDE - 40)) { p.center(l, y, 10.5, SANS, MUTED); y += 15; }
  y -= 4;
  const atoms = p.atoms(title);
  let drawn = false;
  for (const size of sizes) {
    const lines = p.titleLines(atoms, size);
    if (lines && lines.length <= (size > 15 ? 3 : 7)) { y = p.title(lines, size, y); drawn = true; break; }
  }
  if (!drawn) return false;

  // the status of the result: what the site says about it on the day the page was made
  y += 8;
  const [ink, tint] = TONE[s.tone], say = p.wrap(s.status, body, SANS, WIDE - 28), high = 26 + say.length * lead;
  p.rect(LEFT, y, WIDE, high, tint);
  p.rect(LEFT, y, 3, high, ink);
  p.text(s.badge, LEFT + 14, y + 17, body + 1, BOLD, ink);
  say.forEach((l, i) => p.text(l, LEFT + 14, y + 17 + (i + 1) * lead, body, SANS, MUTED));
  y += high + 20;

  for (const r of s.rows) {
    p.text(r.label, LEFT, y, body, SANS, FAINT);
    for (const l of p.wrap(r.text, body, SANS, WIDE - 104)) { p.text(l, LEFT + 104, y, body, SANS, r.href ? ACCENT : INK, { href: r.href }); y += lead; }
    y += 4;
  }
  p.rule(y - 4);
  y += 12;
  p.text(s.notTitle, LEFT, y, body, BOLD);
  y += lead;
  for (const l of p.wrap(s.not, body - 0.5, SANS, WIDE)) { p.text(l, LEFT, y, body - 0.5, SANS, MUTED); y += (body - 0.5) * 1.42; }

  // the check, always at the foot of the page
  const qr = qrCode(s.url), side = qr.length > 60 ? 108 : 90, cell = side / qr.length, x = LEFT + side + 18, wide = W - LEFT - x;
  const how = p.wrap(s.check, 8, SANS, wide), address = p.wrap(s.url, 7.5, SANS, wide), top = H - 50 - Math.max(side, 29 + 11 * how.length + 10 * address.length);
  if (y > top - 14) return false;
  p.rule(top - 12);
  p.ops.push(`${INK} rg`);
  qr.forEach((row, r) => {
    for (let c = 0; c < row.length; c++) {
      let n = 0;
      while (row[c + n]) n++;
      if (n) p.ops.push(`${num(LEFT + c * cell)} ${num(H - top - (r + 1) * cell)} ${num(n * cell)} ${num(cell)} re`);
      c += n;
    }
  });
  p.ops.push("f");
  p.links.push({ x: LEFT, y: top, w: side, h: side, href: s.url });
  let q = top + 9;
  p.text("Check this certificate", x, q, 10, BOLD);
  q += 14;
  for (const l of how) { p.text(l, x, q, 8, SANS, MUTED); q += 11; }
  q += 2;
  for (const l of address) { p.text(l, x, q, 7.5, SANS, ACCENT, { href: s.url }); q += 10; }
  q += 4;
  p.text(`Code ${s.code}`, x, q, 8.5, BOLD);
  p.text(`Made on ${s.made}`, x + p.width(`Code ${s.code}`, 8.5, BOLD) + 12, q, 8, SANS, MUTED);
  return true;
}

/** The PDF file. Throws when a font is missing or nothing fits; the caller then says that the file could not be made. */
export async function certificatePdf(input: CertPdfInput): Promise<Uint8Array> {
  const s = input.sheet;
  let page: Page | null = null;
  // (a formula with a sign its font lacks is printed as text rather than with a hole in it)
  const probe = new Fonts(input.fonts, undefined);
  const typeset = input.title?.every((t) => typeof t === "string" || t.boxes.every((b) => b.glyphs.every((g) => probe.has(g.f, g.c)))) ? input.title : null;
  for (const title of typeset ? [typeset, [s.title]] : [[s.title]]) {
    for (const body of [9.5, 9, 8.5, 8, 7.5, 7, 6.5, 6]) {
      const p = new Page(new Fonts(input.fonts, input.raster));
      if (layout(p, s, title, body, (body < 8.5 ? [] : [23, 21, 19, 17, 15]).concat([14, 13, 12, 11, 10, 9, 8]))) { page = p; break; }
    }
    if (page) break;
  }
  if (!page) throw new Error("certificate: the page does not fit");
  const { fonts } = page;
  if (s.sample) {
    // Never taken for a real one: written across the page, and in the file's title.
    const [r] = fonts.runs("SAMPLE", BOLD), size = 150, half = r.w * size * 0.3536;
    page.ops.push(`q /G0 gs 0.82 0.14 0.18 rg BT /${r.font} ${size} Tf 0 Tc 0.7071 0.7071 -0.7071 0.7071 ${num(W / 2 - half + 38)} ${num(H / 2 - half - 38)} Tm <${r.codes}> Tj ET Q`);
  }
  const doc = new Doc(), root = doc.reserve(), pages = doc.reserve(), sheet = doc.reserve();
  const content = await doc.stream("", latin(page.ops.join("\n"))), res = await fonts.write(doc);
  const links = page.links.map((l) => doc.add(`<</Type/Annot/Subtype/Link/Border[0 0 0]/F 4/Rect[${num(l.x)} ${num(H - l.y - l.h)} ${num(l.x + l.w)} ${num(H - l.y)}]/A<</S/URI/URI${uriString(l.href)}>>>>`));
  doc.put(sheet, `<</Type/Page/Parent ${pages} 0 R/MediaBox[0 0 ${W} ${H}]/Contents ${content} 0 R/Resources<</Font${res}/ExtGState<</G0<</ca 0.16>>>>>>/Annots[${links.map((l) => `${l} 0 R`).join(" ")}]>>`);
  doc.put(pages, `<</Type/Pages/Kids[${sheet} 0 R]/Count 1>>`);
  doc.put(root, `<</Type/Catalog/Pages ${pages} 0 R/Lang(en)/ViewerPreferences<</DisplayDocTitle true>>>>`);
  const info = doc.add(`<</Title${textString(`${s.sample ? "SAMPLE. " : ""}Left to Solve certificate: @${s.handle}, ${s.id}`)}/Author${textString("Left to Solve")}/Producer${textString("lefttosolve.com")}/CreationDate(D:${s.issued.replace(/-/g, "")}000000Z)>>`);
  return doc.file(root, info);
}
