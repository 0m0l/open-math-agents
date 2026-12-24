"""Makes the site's own font files lighter without changing a letter (app/fonts/*.woff2, app/fonts/fonts.css). Run by hand on the files
Google Fonts serves, never by the build:

  python3 scripts/site_fonts.py <folder with the downloaded woff2 files>      (needs fonttools and brotli)

1. The weights under 400 are taken out of the variable fonts: the site uses none. Every letter and every weight from 400 up stays as it was.
2. <family>-latin-ext-hu.woff2 (ő ű), <family>-latin-ext-a.woff2 (the other letters of European names, U+0100-017F) and
   inter-latin-ext-idx.woff2 (indices such as ᵢ ⱼ) are cut from the latin-ext file: one such letter on a page loads 4 or 11 KB, not 85.
   The latin-ext file keeps every letter; fonts.css says which file answers for which one."""
import glob, io, os, sys
from fontTools import subset
from fontTools.ttLib import TTFont
from fontTools.varLib import instancer

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "app", "fonts")
HU = {0x150, 0x151, 0x170, 0x171}
EUROPE = set(range(0x100, 0x180)) - HU
INDEX = set(range(0x1D00, 0x1DC0)) | {0x2C7C}


def light(path):
    font = TTFont(path, recalcTimestamp=False)
    axis, letters = font["fvar"].axes[0], set(font.getBestCmap())
    font = instancer.instantiateVariableFont(font, {"wght": (400, axis.defaultValue, axis.maxValue)})
    assert set(font.getBestCmap()) == letters
    return font


def cut(font, letters):
    plain = io.BytesIO()
    font.flavor = None
    font.save(plain)
    plain.seek(0)
    font = TTFont(plain, recalcTimestamp=False)
    options = subset.Options(layout_features=["*"], notdef_outline=True, recalc_timestamp=False)
    s = subset.Subsetter(options)
    s.populate(unicodes=set(font.getBestCmap()) & letters)
    s.subset(font)
    return font


def save(font, name):
    font.flavor = "woff2"
    path = os.path.join(OUT, name)
    font.save(path)
    print(name, os.path.getsize(path))


def main(src):
    for path in sorted(glob.glob(os.path.join(src, "*.woff2"))):
        name = os.path.basename(path)
        if any(name.endswith(f"-{part}.woff2") for part in ("hu", "a", "idx")):
            continue
        save(light(path), name)
        if name.endswith("-latin-ext.woff2"):
            family = name.removesuffix("-latin-ext.woff2")
            save(cut(light(path), HU), f"{family}-latin-ext-hu.woff2")
            save(cut(light(path), EUROPE), f"{family}-latin-ext-a.woff2")
            if family == "inter":
                save(cut(light(path), INDEX), "inter-latin-ext-idx.woff2")


if __name__ == "__main__":
    main(sys.argv[1])
