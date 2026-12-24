/** Width and height of each sponsor's logo (public/sponsor-logos), so that a page keeps its place before the picture is there: only the
 * proportion counts, the size on the page is in app/globals.css. A logo that is not in the list still shows: it is then asked for at
 * once and its place opens when it arrives, as before. tests/logosize.test.mjs compares the list with the files. */
const SIZES: Record<string, readonly [number, number]> = {
  "amm.svg": [1206, 400], "ando.svg": [571, 129], "athenacalc.png": [84, 108], "atlas-studios.svg": [707, 192], "autogpt-v2.svg": [89, 40],
  "avonlabs.png": [654, 108], "bilbel-capital.jpg": [319, 320], "blockbot.svg": [330, 330], "brainchain.svg": [2642, 770], "diplometre.png": [304, 84],
  "greenai.svg": [200, 200], "halldon.png": [457, 108], "hanan-beer.svg": [722, 96], "huggingface.svg": [963, 256], "kausable.svg": [717, 160],
  "lts-token-community.png": [486, 80], "mnx.svg": [716, 196], "parallel-wordmark.svg": [2658, 540], "parallel.svg": [271, 270], "qed.svg": [324, 112],
  "ringover.svg": [398, 98], "skipcalls.svg": [3218, 740], "slash-digital-lab.svg": [1629, 283], "swaymak.svg": [400, 400], "taco.svg": [404, 96],
  "vertus.svg": [115, 24], "wayfare.svg": [640, 100],
};

/** The attributes of a logo's <img>: its proportion, and to be asked for only near the screen, after the page's own text and fonts. */
export function logoSize(src: string): { width?: number; height?: number; loading?: "lazy" } {
  const size = src.startsWith("/sponsor-logos/") ? SIZES[src.slice("/sponsor-logos/".length)] : undefined;
  return size ? { width: size[0], height: size[1], loading: "lazy" } : {};
}
