import type { CertSheet } from "@/lib/certsheet-core";
import { certificatePdf, type CertFonts } from "@/lib/certpdf";
import { rasterText, titleParts } from "@/lib/certmath";
import serif from "@/app/fonts/cert/serif.ttf?url";
import sans from "@/app/fonts/cert/sans.ttf?url";
import bold from "@/app/fonts/cert/sansbold.ttf?url";
import math from "@/app/fonts/cert/math.ttf?url";
import KaTeXAMSRegular from "katex/dist/fonts/KaTeX_AMS-Regular.ttf?url";
import KaTeXCaligraphicBold from "katex/dist/fonts/KaTeX_Caligraphic-Bold.ttf?url";
import KaTeXCaligraphicRegular from "katex/dist/fonts/KaTeX_Caligraphic-Regular.ttf?url";
import KaTeXFrakturBold from "katex/dist/fonts/KaTeX_Fraktur-Bold.ttf?url";
import KaTeXFrakturRegular from "katex/dist/fonts/KaTeX_Fraktur-Regular.ttf?url";
import KaTeXMainBold from "katex/dist/fonts/KaTeX_Main-Bold.ttf?url";
import KaTeXMainBoldItalic from "katex/dist/fonts/KaTeX_Main-BoldItalic.ttf?url";
import KaTeXMainItalic from "katex/dist/fonts/KaTeX_Main-Italic.ttf?url";
import KaTeXMainRegular from "katex/dist/fonts/KaTeX_Main-Regular.ttf?url";
import KaTeXMathBoldItalic from "katex/dist/fonts/KaTeX_Math-BoldItalic.ttf?url";
import KaTeXMathItalic from "katex/dist/fonts/KaTeX_Math-Italic.ttf?url";
import KaTeXSansSerifBold from "katex/dist/fonts/KaTeX_SansSerif-Bold.ttf?url";
import KaTeXSansSerifItalic from "katex/dist/fonts/KaTeX_SansSerif-Italic.ttf?url";
import KaTeXSansSerifRegular from "katex/dist/fonts/KaTeX_SansSerif-Regular.ttf?url";
import KaTeXScriptRegular from "katex/dist/fonts/KaTeX_Script-Regular.ttf?url";
import KaTeXSize1Regular from "katex/dist/fonts/KaTeX_Size1-Regular.ttf?url";
import KaTeXSize2Regular from "katex/dist/fonts/KaTeX_Size2-Regular.ttf?url";
import KaTeXSize3Regular from "katex/dist/fonts/KaTeX_Size3-Regular.ttf?url";
import KaTeXSize4Regular from "katex/dist/fonts/KaTeX_Size4-Regular.ttf?url";
import KaTeXTypewriterRegular from "katex/dist/fonts/KaTeX_Typewriter-Regular.ttf?url";

/** Makes the PDF in the browser, from the sheet the page carries (components/CertPdf.tsx, on the click). The fonts are static
 * files, fetched only here; KaTeX's only when the title has a formula that uses them. */
const KATEX: Record<string, string> = {
  "KaTeX_AMS-Regular": KaTeXAMSRegular,
  "KaTeX_Caligraphic-Bold": KaTeXCaligraphicBold,
  "KaTeX_Caligraphic-Regular": KaTeXCaligraphicRegular,
  "KaTeX_Fraktur-Bold": KaTeXFrakturBold,
  "KaTeX_Fraktur-Regular": KaTeXFrakturRegular,
  "KaTeX_Main-Bold": KaTeXMainBold,
  "KaTeX_Main-BoldItalic": KaTeXMainBoldItalic,
  "KaTeX_Main-Italic": KaTeXMainItalic,
  "KaTeX_Main-Regular": KaTeXMainRegular,
  "KaTeX_Math-BoldItalic": KaTeXMathBoldItalic,
  "KaTeX_Math-Italic": KaTeXMathItalic,
  "KaTeX_SansSerif-Bold": KaTeXSansSerifBold,
  "KaTeX_SansSerif-Italic": KaTeXSansSerifItalic,
  "KaTeX_SansSerif-Regular": KaTeXSansSerifRegular,
  "KaTeX_Script-Regular": KaTeXScriptRegular,
  "KaTeX_Size1-Regular": KaTeXSize1Regular,
  "KaTeX_Size2-Regular": KaTeXSize2Regular,
  "KaTeX_Size3-Regular": KaTeXSize3Regular,
  "KaTeX_Size4-Regular": KaTeXSize4Regular,
  "KaTeX_Typewriter-Regular": KaTeXTypewriterRegular,
};

async function load(url: string): Promise<Uint8Array> {
  const r = await fetch(url);
  if (!r.ok) throw new Error(`certificate font: ${r.status}`);
  return new Uint8Array(await r.arrayBuffer());
}

export async function makeCertificate(sheet: CertSheet, host: Element | null): Promise<Blob> {
  const parts = sheet.tex ? await titleParts(sheet.tex, host) : null;
  const names = new Set((parts ?? []).flatMap((p) => (typeof p === "string" ? [] : p.boxes.flatMap((b) => b.glyphs.map((g) => g.f)))));
  const known = [...names].every((n) => Object.hasOwn(KATEX, n));
  const urls: [string, string][] = [["serif", serif], ["sans", sans], ["bold", bold], ["math", math], ...(known ? [...names].map((n): [string, string] => [n, KATEX[n]]) : [])];
  const fonts: CertFonts = Object.fromEntries(await Promise.all(urls.map(async ([k, u]) => [k, await load(u)] as const)));
  const pdf = await certificatePdf({ sheet, fonts, title: known && parts ? parts : undefined, raster: rasterText });
  return new Blob([pdf as BlobPart], { type: "application/pdf" });
}
