import type { MathBox, Raster, TitlePart } from "@/lib/certpdf";

/**
 * Browser half of the PDF certificate: a title's formulas as the page typesets them (KaTeX's HTML is on it already), read
 * sign by sign with their places, so that lib/certpdf.ts can draw the same formula; and pictures of the characters that no
 * font of the certificate has. Loaded on the click only.
 */
const S = 200; // measured large, so that the browser's rounding of a line's height does not show

/** The title in parts, or null when a formula holds something this does not read (the plain title is printed then). */
export async function titleParts(tex: string, host: Element | null): Promise<TitlePart[] | null> {
  const found = [...(host?.querySelectorAll(".katex") ?? [])], re = /\$\$([^$]+?)\$\$|\$([^$\n]+?)\$/g; // (as lib/render.ts renderTitle)
  const math = [...tex.matchAll(re)];
  if (!math.length || math.length !== found.length) return null;
  const room = document.createElement("div");
  room.className = "mtitle";
  room.setAttribute("aria-hidden", "true");
  room.style.cssText = `position:absolute;left:0;top:0;visibility:hidden;pointer-events:none;white-space:nowrap;font-size:${S}px;line-height:1.2;width:max-content;max-width:none`;
  // (a box of no size around it: the page neither grows nor scrolls)
  const hide = document.createElement("div");
  hide.style.cssText = "position:absolute;left:0;top:0;width:0;height:0;overflow:hidden";
  hide.append(room);
  document.body.append(hide);
  try {
    const copies = found.map((k) => { const line = document.createElement("div"), c = k.cloneNode(true) as Element; line.append(c); room.append(line); return c; });
    room.getBoundingClientRect();
    await document.fonts.ready;
    const out: TitlePart[] = [];
    let last = 0;
    math.forEach((m, i) => {
      out.push(tex.slice(last, m.index));
      out.push({ tex: m[1] ?? m[2], boxes: [...copies[i].querySelectorAll(".katex-html > .base")].map(readBase) });
      last = m.index + m[0].length;
    });
    out.push(tex.slice(last));
    return out.some((p) => typeof p !== "string" && !p.boxes.length) ? null : out;
  } catch (e) {
    console.warn("certificate: formula printed as text", e);
    return null;
  } finally {
    hide.remove();
  }
}

let pen: CanvasRenderingContext2D | null = null;
const context = () => (pen ??= document.createElement("canvas").getContext("2d", { willReadFrequently: true })!);

function readBase(base: Element): MathBox {
  const strut = base.querySelector<HTMLElement>(":scope > .strut");
  if (!strut || base.querySelector(".vertical-separator, .fbox, .fcolorbox, .sout, svg line, img, .katex-error")) throw new Error("not read");
  const em = parseFloat(getComputedStyle(strut).fontSize), depth = -(parseFloat(strut.style.verticalAlign) || 0) * em;
  const box = base.getBoundingClientRect(), left = box.left, line = strut.getBoundingClientRect(), y0 = line.bottom - depth;
  const out: MathBox = { w: box.width / S, h: (y0 - line.top) / S, d: depth / S, glyphs: [], rules: [], paths: [] };
  const walk = document.createTreeWalker(base, NodeFilter.SHOW_TEXT), range = document.createRange();
  for (let n = walk.nextNode(); n; n = walk.nextNode()) {
    const css = getComputedStyle(n.parentElement!), px = parseFloat(css.fontSize), family = css.fontFamily.split(",")[0].replace(/["']/g, "").trim();
    let at = 0, up = 0;
    for (const c of n.nodeValue ?? "") {
      range.setStart(n, at);
      range.setEnd(n, (at += c.length));
      if (/[\s\u200B\u2060]/.test(c)) continue;
      if (!/^KaTeX_/.test(family)) throw new Error(`font ${family}`);
      if (!up) { const g = context(); g.font = `${css.fontStyle} ${css.fontWeight} ${px}px ${family}`; up = g.measureText("x").fontBoundingBoxAscent; }
      const r = range.getBoundingClientRect(), bold = Number(css.fontWeight) >= 600, slant = css.fontStyle === "italic";
      out.glyphs.push({ f: `${family}-${bold ? "Bold" : ""}${slant ? "Italic" : bold ? "" : "Regular"}`, c, x: (r.left - left) / S, y: (y0 - r.top - up) / S, s: px / S });
    }
  }
  for (const e of base.querySelectorAll(".frac-line, .overline-line, .underline-line, .hline, .rule")) {
    const r = e.getBoundingClientRect();
    if (r.width && r.height) out.rules.push({ x: (r.left - left) / S, y: (y0 - r.bottom) / S, w: r.width / S, h: r.height / S });
  }
  for (const p of base.querySelectorAll<SVGPathElement>("svg path")) {
    const m = p.getScreenCTM(), c = (p.closest(".hide-tail") ?? p.ownerSVGElement!).getBoundingClientRect(), s = p.ownerSVGElement!.getBoundingClientRect();
    if (!m) throw new Error("no place for a sign");
    const x1 = Math.max(c.left, s.left), x2 = Math.min(c.right, s.right), y1 = Math.min(c.top, s.top), y2 = Math.max(c.bottom, s.bottom);
    out.paths.push({ d: p.getAttribute("d") ?? "", m: [m.a / S, -m.b / S, m.c / S, -m.d / S, (m.e - left) / S, (y0 - m.f) / S], clip: [(x1 - left) / S, (y0 - y2) / S, (x2 - x1) / S, (y2 - y1) / S] });
  }
  return out;
}

/** A text drawn by the visitor's system, in one colour. Null when it draws nothing. */
export function rasterText(text: string): Raster | null {
  const em = 256, font = `${em}px "Songti SC","Noto Serif CJK SC","Noto Sans CJK SC","Microsoft YaHei",serif`, g = context();
  g.font = font;
  const m = g.measureText(text), left = Math.floor(-m.actualBoundingBoxLeft) - 1, top = Math.ceil(m.actualBoundingBoxAscent) + 1;
  const w = Math.ceil(m.actualBoundingBoxRight) + 1 - left, h = Math.ceil(m.actualBoundingBoxDescent) + 1 + top;
  if (!(w > 2 && h > 2) || w > 4000 || h > 1000) return null;
  g.canvas.width = w;
  g.canvas.height = h;
  g.font = font;
  g.fillText(text, -left, top);
  const px = g.getImageData(0, 0, w, h).data, row = (w + 7) >> 3, bits = new Uint8Array(row * h);
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) if (px[(y * w + x) * 4 + 3] > 127) bits[y * row + (x >> 3)] |= 128 >> (x & 7);
  return { w, h, bits, left, top, adv: m.width / em, em };
}
