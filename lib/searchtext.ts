/**
 * The text a list's search box looks in, without its repetitions. The lists of /physics and /biology match when every typed
 * word is found somewhere in the text, and a typed word never holds a space: so a word already there, alone or inside a longer
 * one, adds nothing. The answers are the same as with the whole text (tests/page-weight.test.mjs). Pure, no imports.
 */
const kept = new Map<string, string>(); // the catalogues are fixed: each text is worked out once per isolate
const KEPT_MAX = 2000;

export function searchText(text: string): string {
  const had = kept.get(text);
  if (had !== undefined) return had;
  const words = [...new Set(text.toLowerCase().split(/\s+/).filter(Boolean))].sort((a, b) => b.length - a.length);
  let out = "";
  for (const w of words) if (!out.includes(w)) out += (out && " ") + w;
  if (kept.size >= KEPT_MAX) kept.clear();
  kept.set(text, out);
  return out;
}
