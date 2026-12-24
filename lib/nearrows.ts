/**
 * The rows of one problem out of a list kept as JSON text, without parsing the list (23 Dec 2026). The shared lists
 * hold every problem and step of the site (the solved list 77,631 rows and 10 MB, the steps 82,060 rows and 10 MB, the
 * active ids 5 MB, the stats 5 MB), and a page, a brief or an API answer about one problem parsed all of them in a fresh
 * isolate: about a second of CPU, and about 50 MB of objects in a 128 MB Worker. Such an answer only looks at ids that
 * share the problem's first segment (X, X.variants.y, X.R1.H2.R3.H1: all "X"), so only those rows are parsed here, in the
 * order of the list.
 *
 * Every text is what JSON.stringify({ at, value }) wrote. Inside a JSON string a quote is always escaped, so the
 * characters searched for below only ever match the start of a real array, object or string. Anything that does not look as
 * expected gives null: the caller then reads the whole list, as before.
 */
import type { SharedText } from "@/lib/edgecache";

/** What an id shares with its problem, its steps and the other statements of the same source file. */
export const nearKey = (id: string) => id.split(".", 1)[0];
export const isNear = (id: unknown, key: string) => typeof id === "string" && (id === key || id.startsWith(`${key}.`));

const valueStart = (t: SharedText) => `{"at":${t.at},"value":`.length;
const quoted = (s: string) => JSON.stringify(s).slice(0, -1);
/** The character after a matched prefix ends the id, or its first segment. */
const ends = (c: string) => c === '"' || c === ".";

/**
 * Where the rows of a text start, by a hash of their id's first segment: one isolate that answers for many problems then
 * goes to the rows of each without searching the whole text (four lists, about 25 MB). Most isolates answer for one or two
 * before the text is past its time (23 Dec 2026), so it is built at a text's INDEX_AT-th use only. Two arrays of 32-bit
 * numbers, about 0.6 MB a list: the rows of bucket b are rows[heads[b]] to rows[heads[b + 1] - 1], in the list's order.
 * A row found through it is checked as one found by a search. null: not built (yet).
 */
export const INDEX_AT = 3;
const BUCKETS = 1 << 16;
/** The hash of the characters from `at` to the end of the id (a quote) or of its first segment (a dot). */
function segmentHash(text: string, at: number): number {
  let h = 0;
  for (let i = at; i < text.length; i++) {
    const c = text.charCodeAt(i);
    if (c === 34 || c === 46) break;
    h = (Math.imul(h, 31) + c) | 0;
  }
  return (h ^ (h >>> 16)) & (BUCKETS - 1);
}
/** open: what a row starts with, up to and with the quote of its id; between: what comes before it after another row. */
function rowIndex(t: SharedText, first: number, open: string, between: string, end = t.text.length) {
  if (t.index !== undefined) return t.index;
  t.uses = (t.uses ?? 0) + 1;
  if (t.uses < INDEX_AT) return null;
  const { text } = t;
  const starts: number[] = [];
  const hashes: number[] = [];
  for (let i = first; i < end;) {
    starts.push(i);
    hashes.push(segmentHash(text, i + open.length));
    const next = text.indexOf(between + open, i);
    if (next < 0) break;
    i = next + between.length;
  }
  const heads = new Int32Array(BUCKETS + 1), rows = new Int32Array(starts.length);
  for (const h of hashes) heads[h + 1]++;
  for (let b = 0; b < BUCKETS; b++) heads[b + 1] += heads[b];
  const at = heads.slice();
  for (let i = 0; i < starts.length; i++) rows[at[hashes[i]]++] = starts[i];
  t.index = { heads, rows };
  return t.index;
}
/** The places in the text where a row near `key` may start: from the index, or (null) to be searched for. */
function bucketOf(ix: { heads: Int32Array; rows: Int32Array } | null, key: string): Int32Array | null {
  if (!ix) return null;
  const b = segmentHash(`${quoted(key)}"`, 1);
  return ix.rows.subarray(ix.heads[b], ix.heads[b + 1]);
}
/** The places where `want` stands, in order: those of the bucket, or every one from `from` to `end`. */
function* places(text: string, want: string, bucket: Int32Array | null, from: number, end = text.length): Generator<number> {
  if (bucket) {
    for (const i of bucket) if (text.startsWith(want, i)) yield i;
    return;
  }
  for (let i = text.indexOf(want, from); i >= 0 && i < end; i = text.indexOf(want, i + 1)) yield i;
}

/** The rows [id, ...] of a list of arrays whose id is near `key`. `empty` when the list has no row at all. */
export function nearRows(t: SharedText, key: string): { rows: unknown[][]; empty: boolean } | null {
  const { text } = t;
  const start = valueStart(t);
  if (text.startsWith("[]}", start) && text.length === start + 3) return { rows: [], empty: true };
  if (!key || !text.startsWith('[["', start) || !text.endsWith("]]}")) return null;
  const want = `[${quoted(key)}`;
  const rows: unknown[][] = [];
  try {
    for (const i of places(text, want, bucketOf(rowIndex(t, start + 1, '["', "],"), key), start + 1)) {
      // a row, not an array inside one (a solution's contributors): the first of the list, or after another row
      if (i !== start + 1 && !(text[i - 1] === "," && text[i - 2] === "]")) continue;
      if (!ends(text[i + want.length])) continue;
      const next = text.indexOf('],["', i);
      const row = JSON.parse(text.slice(i, next < 0 ? text.length - 2 : next + 1)) as unknown;
      if (!Array.isArray(row) || !isNear(row[0], key)) return null;
      rows.push(row);
    }
  } catch {
    return null;
  }
  return { rows, empty: false };
}

/** The rows [id, handle, ...] of a list of arrays that `keep` wants, in one pass; only those are parsed. null: not such a list. */
export function pickRows(t: SharedText, keep: (id: string, handle: string) => boolean): unknown[][] | null {
  const { text } = t;
  const start = valueStart(t);
  if (!text.startsWith('[["', start) || !text.endsWith("]]}")) return null;
  const rows: unknown[][] = [];
  try {
    for (let i = start + 1; i > 0;) {
      const next = text.indexOf('],["', i), idEnd = text.indexOf('"', i + 2), named = text.startsWith('","', idEnd);
      if (keep(text.slice(i + 2, idEnd), named ? text.slice(idEnd + 3, text.indexOf('"', idEnd + 3)) : ""))
        rows.push(JSON.parse(text.slice(i, next < 0 ? text.length - 2 : next + 1)) as unknown[]);
      i = next < 0 ? 0 : next + 2;
    }
  } catch {
    return null;
  }
  return rows;
}

/** The objects {"problem_id":...} near `key` in the list `field` of a shared object (the stats' solved list). */
export function nearObjects(t: SharedText, field: string, key: string): Record<string, unknown>[] | null {
  const { text } = t;
  const open = `"${field}":[`;
  const at = text.indexOf(open, valueStart(t));
  if (!key || at < 0) return null;
  const start = at + open.length;
  if (text[start] === "]") return [];
  if (!text.startsWith('{"problem_id":"', start)) return null;
  const end = text.indexOf("}]", start);
  if (end < 0) return null;
  const want = `{"problem_id":${quoted(key)}`;
  const out: Record<string, unknown>[] = [];
  try {
    for (const i of places(text, want, bucketOf(rowIndex(t, start, '{"problem_id":"', "},", end), key), start, end)) {
      if (!ends(text[i + want.length])) continue;
      const row = JSON.parse(text.slice(i, text.indexOf("}", i) + 1)) as Record<string, unknown>;
      if (!isNear(row.problem_id, key)) return null;
      out.push(row);
    }
  } catch {
    return null;
  }
  return out;
}

/** Whether a list of strings holds `id`; null when the text is not such a list. */
export function holdsId(t: SharedText, id: string): boolean | null {
  const { text } = t;
  const start = valueStart(t);
  if (text.startsWith("[]}", start) && text.length === start + 3) return false;
  if (!text.startsWith('["', start) || !text.endsWith('"]}')) return null;
  for (const _ of places(text, JSON.stringify(id), bucketOf(rowIndex(t, start + 1, '"', '",'), nearKey(id)), start)) return true;
  return false;
}
