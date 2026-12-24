"""Builds the four fonts of the PDF certificate (app/fonts/cert/*.ttf, lib/certpdf.ts): plain TrueType, because a PDF
embeds TrueType outlines and a browser cannot unpack its own woff2 files for a script. Run by hand, never by the build:

  python3 scripts/cert_fonts.py <folder with DejaVuSerif.ttf and DejaVuSans.ttf>      (needs fonttools and brotli)

serif.ttf, sans.ttf, sansbold.ttf: Newsreader 500, Inter 400 and 600, cut from the site's own app/fonts/*.woff2 (OFL 1.1).
math.ttf: DejaVu Serif, and DejaVu Sans for the few signs it lacks (LICENSE-DejaVu.txt), for Greek, Cyrillic and mathematics.
"""
import os
import sys
import tempfile

from fontTools import subset
from fontTools.merge import Merger
from fontTools.ttLib import TTFont
from fontTools.varLib.instancer import instantiateVariableFont

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "app", "fonts")
OUT = os.path.join(HERE, "cert")


def span(*rs):
    return {c for a, b in rs for c in range(a, b + 1)}


LATIN = span((0x20, 0x7E), (0xA0, 0x24F), (0x2B0, 0x2FF), (0x1E00, 0x1EFF), (0x2010, 0x2027), (0x2030, 0x205E)) | {0x20AC, 0x2122, 0x2212}
BASIC = span((0x20, 0x7E), (0xA0, 0x17F), (0x2010, 0x2027)) | {0x2212}
MATH = (span((0x370, 0x3FF), (0x400, 0x45F), (0x2010, 0x2064), (0x2070, 0x209C), (0x2100, 0x214F), (0x2190, 0x21FF), (0x2200, 0x22FF),
             (0x2300, 0x230B), (0x25A0, 0x25FF), (0x27C0, 0x27EF), (0x27F5, 0x27FF), (0x2A00, 0x2A2F), (0x1D2C, 0x1D6A), (0x1D9C, 0x1DBF),
             (0x1D538, 0x1D56B)) | {0xAC, 0xB1, 0xB7, 0xD7, 0xF7})


def cut(font, chars):
    o = subset.Options()
    o.layout_features, o.hinting, o.notdef_outline, o.name_IDs, o.glyph_names = [], False, True, [0, 1, 2, 4, 6, 13, 14], False
    o.drop_tables += ["GSUB", "GPOS", "GDEF", "STAT", "FFTM", "kern", "gasp", "MATH"]
    s = subset.Subsetter(o)
    s.populate(unicodes=chars)
    s.subset(font)
    return font


def join(fonts, name):
    with tempfile.TemporaryDirectory() as d:
        paths = []
        for i, f in enumerate(fonts):
            paths.append(os.path.join(d, f"{i}.ttf"))
            f.flavor = None
            f.save(paths[-1])
        f = Merger().merge(paths) if len(paths) > 1 else TTFont(paths[0])
        f["post"].formatType = 3.0
        for t in ("FFTM", "DSIG", "gasp", "prep", "fpgm", "cvt "):
            if t in f:
                del f[t]
        path = os.path.join(OUT, name)
        f.save(path)
    print(name, os.path.getsize(path), "bytes,", len(TTFont(path).getBestCmap()), "characters")


def site(family, parts, wght, chars):
    fonts, left = [], set(chars)
    for p in parts:
        f = TTFont(os.path.join(HERE, f"{family}-{p}.woff2"))
        have = set(f.getBestCmap()) & left
        if have:
            fonts.append(cut(instantiateVariableFont(f, {"wght": wght}), have))
            left -= have
    return fonts


def main(dejavu):
    os.makedirs(OUT, exist_ok=True)
    parts = ["latin", "latin-ext", "latin-ext-hu", "vietnamese"]
    join(site("newsreader", parts, 500, LATIN), "serif.ttf")
    join(site("inter", parts, 400, BASIC), "sans.ttf")
    join(site("inter", parts, 600, BASIC), "sansbold.ttf")
    serif, sans = (TTFont(os.path.join(dejavu, f"DejaVu{x}.ttf")) for x in ("Serif", "Sans"))
    a = MATH & set(serif.getBestCmap())
    b = (MATH & set(sans.getBestCmap())) - a
    join([cut(serif, a), cut(sans, b)], "math.ttf")


if __name__ == "__main__":
    main(sys.argv[1])
