/**
 * The site's index of main (submit-time dedupe): every statements/, reductions/ and proofs/ *.lean file on main, with its
 * git blob id, its length for the shortest-proof rule (normLen, below) and when it first reached main (addedAt). The batch job keeps
 * it (tools/main_sync.py, run by tools/site_batch.sh after its fetch of main) through POST /api/queue {action:
 * "main_sync"} (mainSyncAction) and reads the record through {action: "main_state"}; the store keeps it in D1
 * (lib/submitstore.ts main_files, main_sync).
 *
 * FAIL OPEN: the index only ever lets the site refuse, hold or purge a file it is SURE about. Absent, half-written (a
 * sync in progress), stale (main observed longer ago than MAIN_INDEX_MAX_AGE_MS: the job stopped syncing), from the
 * future, or unreadable, there is no index (mainSnapshot and freshMainIndex are null) and the site behaves as it did
 * without one; a path the index does not hold is not on main as far as the site knows, and the batch job, which keeps
 * all its own checks, decides. A missing normLen (the job could not read the file's bytes) decides nothing either.
 *
 * One read, one generation: a decision is taken on ONE mainSnapshot (the record and the files in one D1 batch, so one
 * transaction), and a write acting on it carries MAIN_GEN_GUARD bound to the snapshot's gen, so it writes nothing when
 * the index changed (another sync published, a reset began, a sync is in progress) between the read and the write.
 *
 * A sync is sent in chunks, each its own transaction, identified by the job's syncId and numbered from 1 (seq): a chunk
 * is applied only when it is the next one of the sync in progress (or the first one of a sync from the recorded commit,
 * or of a full load the record allows), and a chunk already applied is answered "ok" again without writing (a retry).
 * The index is published (commit, observedAt, gen + 1) by the last chunk, so only when every chunk of the sync is in.
 *
 * Observations of main are ordered strictly (whole seconds): nothing changes the recorded commit from an observation
 * older than the record's newest, nor from one of the same second of another commit (unordered). A main rolled back
 * below the published commit, confirmed by a strictly newer observation, makes the job invalidate the index
 * (main_invalidate: that generation only) and then load the older tip in full.
 *
 * Pure (no Workers imports), so node --test runs it.
 */

/** An index older than this (from when the job observed main) is not used (the Worker's MAIN_INDEX_MAX_AGE_MS overrides it). */
export const MAIN_INDEX_MAX_AGE_MS = 30 * 60_000;
/** Entries (added and removed together) in one main_sync call: a full load (~106,000 files) is sent in chunks. */
export const MAIN_SYNC_MAX = 2000;
/** Proofs on main whose normLen the index does not know, listed to the job by main_state (it reads them again: a backfill). */
export const MAIN_UNKNOWN_LENS_MAX = 500;
/** A sync left half-written (a job that died between chunks) for this long may be replaced by a full load. */
export const MAIN_SYNC_STALE_MS = 15 * 60_000;
/** The paths the index holds: lib/submitcore.ts PATH_SHAPE_RE (not imported: this module stays importable alone). */
export const MAIN_PATH_RE = /^(proofs|reductions|statements)\/[A-Za-z0-9_.'-]+\.lean$/;
const SHA1_RE = /^[0-9a-f]{40}$/;
/** A sync's id (the job's): letters, digits, - and _. */
export const SYNC_ID_RE = /^[A-Za-z0-9_-]{8,64}$/;
/** The times the index takes: ISO 8601 UTC, seconds, optional milliseconds (stored as toISOString's, so they compare as strings). */
export const ISO_UTC_RE = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,3})?Z$/;

/**
 * A file on main: its blob id, its normLen (null: not known) and addedAt, when it first reached main (ISO): the time of the
 * oldest first-parent commit of main's whole history that added the path, as the batch job's filed-early check reads it
 * (tools/site_batch.sh added_index / reached_main). NULL: UNKNOWN (the job could not read that history: none built in
 * time, a shallow history that may begin after the addition, a path it does not list). Nothing may refuse, reject or
 * hold a file on an unknown addedAt. Every load writes the addedAt of every row it sends (never kept from an earlier
 * load: a reset's history may differ). Proofs: always null (no decision uses a proof's addedAt).
 */
export type MainFile = { blob: string; normLen: number | null; addedAt: string | null };
export type MainEntry = { path: string } & MainFile;
/**
 * The index as recorded: the commit of main it describes, when the job observed that commit on main (freshness counts
 * from it), when a sync last confirmed it, and its generation (bumped whenever its contents may have changed).
 */
export type MainIndex = { commit: string; syncedAt: string; observedAt: string; gen: number };
/**
 * One consistent read of the index (store.mainSnapshot): the commit, the generation (main_sync.gen, bumped at every
 * publish that changed it and at every reset), when main was observed at that commit, and the files of the paths asked
 * about (a path the index does not hold is left out). Null: no index, a sync in progress, stale, from the future, or any
 * error.
 */
export type MainSnapshot = { commit: string; gen: number; observedAt: string; files: Map<string, MainFile> };
/**
 * A SQL condition with ONE positional parameter (the gen a decision was read at, MainSnapshot.gen): true only while the
 * index is still that complete generation. Appended to a write that acts on index evidence (a conditional UPDATE), whose
 * effect (meta.changes) the caller then checks: no change, the evidence is gone, behave as without the index.
 */
export const MAIN_GEN_GUARD = "EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND pending IS NULL AND commit_sha != '' AND gen = ?)";
/**
 * The recorded state, for the job: a complete index (commit; null while none, or invalidated) and a sync in progress
 * (pending). observedAt: the newest observation of main the record holds (whole seconds), and observedCommit the commit
 * of main then observed (that of commit once published; a sync in progress records its own at its first chunk; an
 * invalidation, main's as then observed): a sync that would change the commit is refused when its observation is older,
 * or of the same second and another commit (mainSync).
 */
export type MainSyncState = {
  commit: string | null; syncedAt: string | null; observedAt: string | null; observedCommit: string | null; gen: number;
  pending: string | null; pendingAt: string | null; syncId: string | null; seq: number;
  /** (main_state only) up to MAIN_UNKNOWN_LENS_MAX proofs of the index whose normLen is null: the job reads them again */
  unknownLens?: { path: string; blob: string }[];
};

/** What reads the index (the door, the claim, the purge). Optional on lib/submitcore.ts SubmitStore: a store without it has none. */
export interface MainIndexReader {
  /** The recorded index, metadata only, from ONE row read (null: none yet, or a full load in progress); pending while a sync is in progress. */
  mainIndex(): Promise<(MainIndex & { pending?: string }) | null>;
  /**
   * The index metadata and these paths' files in ONE read (one D1 batch): null when there is no index usable now (none,
   * a sync in progress, observed longer than maxAgeMs ago or in the future) or on ANY error. Never throws.
   */
  mainSnapshot(paths: string[], now: Date, maxAgeMs?: number): Promise<MainSnapshot | null>;
}
/** One chunk of a sync (POST /api/queue main_sync, validated by parseMainSync). */
export type MainSyncRequest = {
  commit: string;
  /** a delta: the commit the site records, the sync's starting point; null: a full load */
  base: string | null;
  /** a full load's first chunk: the record the job read (the commit it holds; null: none). Ignored otherwise. */
  expect: string | null;
  /**
   * a full load's first chunk taking over a stale sync in progress: the sync the job read (its syncId and its last chunk,
   * seq). The takeover applies only while that very sync is still the one in progress, at that chunk, and stale.
   * Null: no takeover (the record must have no sync in progress).
   */
  expectSync: { syncId: string; seq: number } | null;
  syncId: string; seq: number; reset: boolean; more: boolean;
  /** when the job observed `commit` on main (its fetch of main): the index's freshness counts from it */
  observedAt: string;
  added: MainEntry[]; removed: string[];
};
export type MainSyncResult = "ok" | "base_mismatch";
/** POST /api/queue main_invalidate (parseMainInvalidate): the generation read (commit, gen) and main as then observed. */
export type MainInvalidateRequest = { commit: string; gen: number; main: string; observedAt: string };
export interface MainIndexStore extends MainIndexReader {
  /**
   * One chunk of a sync, in one transaction. Chunk 1 of a delta (base) applies when the record is `base` with no sync in
   * progress; chunk 1 of a full load (reset, base null) when there is no record, or the record is `expect` with no sync
   * in progress (expectSync null), or the sync in progress is the one in expectSync (same syncId, same last chunk) and
   * stale (MAIN_SYNC_STALE_MS since its last chunk): it begins a new generation and empties the index (membership).
   * Chunk k > 1 applies only after chunk k - 1 of the same syncId. `removed` leave the index; `added` are written whole,
   * addedAt included (the job's, from main's whole first-parent history; null: unknown): nothing of a row is kept from
   * an earlier load. The last chunk (more false) publishes the index: commit, observedAt (whole seconds, clamped to
   * now; a plain max), gen + 1 (unless an empty sync confirmed the same commit). Observations are strictly ordered: a
   * chunk of a sync that does not keep the recorded commit applies only when the record's newest observation is older
   * than its own, or of the same second and of the same commit (observedCommit); otherwise it is refused
   * (base_mismatch, nothing written), checked in the same transaction: a job's older fetch of main never replaces
   * another job's newer one (main rolled back to an ancestor and that published), and two fetches of different commits
   * in the same second never replace each other. The first chunk of such a sync records its observation (so its next
   * chunks pass, and a takeover of it must be newer). A chunk already applied (same syncId and seq) is "ok" again,
   * writing nothing (never applied twice: no second gen bump). "base_mismatch": nothing written.
   */
  mainSync(r: MainSyncRequest, now: Date): Promise<MainSyncResult>;
  /**
   * The recorded generation (commit, gen, no sync in progress) made unusable: main observed at `main` (another commit:
   * an ancestor of it, main rolled back) strictly after the record's newest observation. The index is then none
   * (commit '', gen + 1) until a full load publishes one; the observation is recorded, so only a newer one, or this
   * one's own full load of `main`, may load. "ok" when done (or already done by this observation: a retry);
   * "base_mismatch" otherwise, nothing written.
   */
  mainInvalidate?(r: MainInvalidateRequest, now: Date): Promise<MainSyncResult>;
  mainSyncState(): Promise<MainSyncState>;
  /** Up to `limit` proofs of the index whose normLen is null (path, blob): main_state lists them for the job's backfill. */
  mainUnknownLens?(limit: number): Promise<{ path: string; blob: string }[]>;
}

/** Whether a recorded index may be used at `now`: complete, no sync in progress, main observed within maxAgeMs (not in the future). */
export function mainIndexUsable(ix: { commit?: string | null; observedAt?: string | null; pending?: string | null } | null | undefined, now: Date, maxAgeMs = MAIN_INDEX_MAX_AGE_MS): boolean {
  if (!ix || ix.pending || !ix.commit || typeof ix.observedAt !== "string") return false;
  const at = Date.parse(ix.observedAt), t = now instanceof Date ? now.getTime() : NaN;
  if (!Number.isFinite(at) || !Number.isFinite(t) || !(maxAgeMs > 0)) return false;
  // (a time ahead of now by more than a minute is not believed either: a clock that went back)
  return t - at <= maxAgeMs && at - t <= 60_000;
}

/**
 * The index if it can be used now (metadata only: commit, gen, observedAt, syncedAt, read in ONE row). Null otherwise,
 * or when the store has no index or cannot be read: the caller then does exactly what it did without an index. A caller
 * that also needs files reads mainSnapshot instead (never this and then the files: two reads, two indexes).
 */
export async function freshMainIndex(store: Partial<MainIndexReader> | null | undefined, now: Date, maxAgeMs = MAIN_INDEX_MAX_AGE_MS): Promise<MainIndex | null> {
  if (!store || typeof store.mainIndex !== "function") return null;
  let ix: (MainIndex & { pending?: string }) | null;
  try { ix = await store.mainIndex(); } catch { return null; }
  if (!ix || !mainIndexUsable(ix, now, maxAgeMs) || !Number.isSafeInteger(ix.gen)) return null;
  return { commit: ix.commit, syncedAt: ix.syncedAt, observedAt: ix.observedAt, gen: ix.gen };
}

/** store.mainSnapshot, failing open: null for a store without the index, or on any error. */
export async function freshMainSnapshot(store: Partial<MainIndexReader> | null | undefined, paths: string[], now: Date, maxAgeMs = MAIN_INDEX_MAX_AGE_MS): Promise<MainSnapshot | null> {
  if (!store || typeof store.mainSnapshot !== "function") return null;
  try { return await store.mainSnapshot(paths, now, maxAgeMs); } catch { return null; }
}

// --- the shortest-proof length ---------------------------------------------------------------------------------------
// tools/prooflen.py, character for character: the batch job's "already proved: ... A new proof replaces it only if it is
// at least 5% and 20 characters shorter, comments and spaces not counted" (tools/batch_check.sh). Comments (-- to the end
// of the line, /- -/ nested) and all whitespace removed, string literals kept (a comment marker inside one is not a
// comment); the length is in characters (code points, as Python counts them, not UTF-16 units). Python reads the file
// with universal newlines (\r\n and \r are \n: a -- comment ends there) and its \s is Unicode whitespace
// (str.isspace), which is not JavaScript's \s (that has U+FEFF, and lacks U+001C-U+001F and U+0085): the class below
// is Python's, checked over every code point by tests/mainindex.test.mjs.
const PY_SPACE = /[\t\n\v\f\r \x1c-\x1f\x85\xa0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000]+/g;
export const MIN_RATIO = 0.95, MIN_CHARS = 20;

/**
 * Lone surrogates (a JS string that is not well-formed UTF-16) as U+FFFD, one each: what the file's bytes hold once
 * encoded (TextEncoder writes U+FFFD for each), so what Python counts when it reads them.
 */
function wellFormed(src: string): string {
  const s = src as string & { toWellFormed?: () => string };
  return typeof s.toWellFormed === "function" ? s.toWellFormed()
    : src.replace(/[\ud800-\udbff](?![\udc00-\udfff])|(?<![\ud800-\udbff])[\udc00-\udfff]/g, "�");
}

// Mirror tools/prooflen.py lean_scan. Only the first issue other than "char"
// matters to strip(): leave the entire suffix from that token intact. Use UTF-16
// slice offsets throughout, advancing by code point where Lean consumes a character.
const LEAN_SPACE = " \t\r\n", OPEN = "([{⟨,", CLOSE = ")]}⟩";
const FIRST = /[a-zA-Z_\u03b1-\u03c9\u0391-\u03a9\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\u{1d49c}-\u{1d59f}\u00c0-\u017f]/u;
const REST = /[0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]/;
function first(c: string): boolean { return FIRST.test(c) && !"λΠΣ×÷".includes(c); }
function rest(c: string): boolean { return first(c) || REST.test(c); }
function point(s: string, i: number): string {
  return i < s.length ? String.fromCodePoint(s.codePointAt(i)!) : "";
}
function back(s: string, i: number): number {
  return i - (s.charCodeAt(i - 1) >= 0xdc00 && s.charCodeAt(i - 1) <= 0xdfff ? 2 : 1);
}
function numberEnd(s: string, j: number): number {
  const num = /0[bB][01_]*|0[oO][0-7_]*|0[xX][a-fA-F0-9_]*|[0-9][0-9_]*(?:\.(?!\.)[0-9_]*)?(?:[eE][+-]?[0-9][0-9_]*)?/y;
  num.lastIndex = j;
  num.test(s);
  return num.lastIndex;
}

type Before = "space" | "ident" | "number" | "symbol";
function leanBefore(s: string, i: number, p: number, prev: Before): Before {
  if (!p || LEAN_SPACE.includes(s[p - 1])) return "space";
  if (p === i) return prev;
  let j = p;
  while (j > i) {
    const k = back(s, j);
    if (s[k] !== "." && !rest(point(s, k))) break;
    j = k;
  }
  let last: Before = "symbol";
  while (j < p) {
    const c = point(s, j);
    if (first(c)) {
      j += c.length;
      while (j < p && (rest(point(s, j)) || (s[j] === "." && first(point(s, j + 1))))) j += point(s, j).length;
      last = "ident";
    } else if (/[0-9]/.test(c)) {
      j = numberEnd(s, j);
      last = "number";
    } else {
      j += c.length;
      last = "symbol";
    }
  }
  return last;
}

// After a backslash. An invalid escape returns the negated failure position.
function escapeEnd(s: string, j: number): number {
  if (j < s.length && "\\\"'rnt".includes(s[j])) return j + 1;
  if (s[j] !== "x" && s[j] !== "u") return -j;
  const end = j + (s[j] === "x" ? 3 : 5);
  while (++j < end) if (j >= s.length || !/[0-9a-fA-F]/.test(s[j])) return -j;
  return end;
}

// _lean_char_lit_end and _lean_char_error_at share a scan. A negative
// result denotes the offset where Lean would resume after a failed literal.
function charEnd(s: string, p: number): number {
  let j = p + 1;
  if (s[j] === "\\") {
    j = escapeEnd(s, j + 1);
    if (j < 0) return j;
  } else j += point(s, j).length;
  return s[j] === "'" ? j + 1 : -(j + point(s, j).length);
}

// A quote following a symbol may end a token instead. Check whether both
// readings rejoin, with the same shared 64-step budget as _lean_same_after.
function sameAfter(s: string, p: number, end: number, budget = { left: 64 }): boolean {
  while (--budget.left >= 0) {
    for (let q = p + 1; q < end; q++) {
      if ("'\"«»`".includes(s[q]) || s.startsWith("--", q) || s.startsWith("/-", q)) return false;
      if (s[q] === "r") {
        let k = q + 1;
        while (s[k] === "#") k++;
        if (s[k] === '"') return false;
      }
    }
    if (end >= s.length) return true;
    const c = point(s, end);
    if (!rest(point(s, back(s, end))) || !rest(c)) return true;
    if (c === "'") {
      if (s[end + 1] === "'") {
        const j = charEnd(s, end + 1);
        return sameAfter(s, end + 1, end + 2, budget) && j < 0 && sameAfter(s, end + 1, -j, budget);
      }
      const j = charEnd(s, end);
      if (j > 0) return false;
      p = end;
      end = -j;
    } else if (c === "r" && (s[end + 1] === "#" || s[end + 1] === '"')) return false;
    else if (first(c)) return true;
    else if (/[0-9]/.test(c)) {
      end = numberEnd(s, end);
      p = end - 1;
    } else {
      p = end;
      end += c.length;
    }
  }
  return false;
}

// A plain string whose interpolated reading could differ also stops stripping.
function stringEnd(s: string, j: number): number {
  let depth = 0;
  while (j < s.length) {
    const c = s[j++];
    if (c === '"') return depth ? -1 : j;
    if (c === "\\") {
      if (depth) return -1;
      if (s[j] === "\n") {
        j++;
        while (j < s.length && LEAN_SPACE.includes(s[j])) if (s[j++] === "\n") return -1;
      } else {
        j = escapeEnd(s, j);
        if (j < 0) return -1;
      }
    } else if (c === "{") depth++;
    else if (depth && c === "}") depth--;
    else if (depth && (c === "'" || c === "«" || ((c === "-" || c === "/") && s[j] === "-"))) return -1;
  }
  return -1;
}

function withoutComments(s: string): string {
  if (!s.includes("--") && !s.includes("/-")) return s;
  const interest = /--|\/-|["'«]|r#*"/g, closing = /\/-|-\//g;
  const out: string[] = [];
  let i = 0, from = 0, prev: Before = "space";
  while (i < s.length) {
    interest.lastIndex = i;
    const m = interest.exec(s);
    if (!m) break;
    const p = m.index, t = m[0];
    if (t === "--" || t === "/-") {
      if (leanBefore(s, i, p, prev) === "symbol" && !(OPEN + CLOSE).includes(s[p - 1])) break;
      if (t === "--") {
        const j = s.indexOf("\n", p);
        i = j < 0 ? s.length : j;
      } else {
        // Lean skips one more character after the outer opener only.
        closing.lastIndex = p + 2 + point(s, p + 2).length;
        let depth = 1;
        while (depth) {
          const marker = closing.exec(s);
          if (!marker) break;
          depth += marker[0] === "/-" ? 1 : -1;
        }
        if (depth) break;
        i = closing.lastIndex;
      }
      if (p > from) out.push(s.slice(from, p));
      from = i;
    } else if (t === "«") {
      const j = s.indexOf("»", p + 1);
      if (j < 0) break;
      i = j + 1;
    } else if (t === '"') {
      i = stringEnd(s, p + 1);
      if (i < 0) break;
    } else {
      const before = leanBefore(s, i, p, prev);
      if (before === "ident") {
        i = p + 1;
        while (i < s.length && rest(point(s, i))) i += point(s, i).length;
        prev = "ident";
        continue;
      }
      if (t[0] === "r") {
        if (before !== "space") break;
        const close = '"' + t.slice(1, -1);
        const j = s.indexOf(close, p + t.length);
        if (j < 0) break;
        i = j + close.length;
      } else if (s[p + 1] === "'") {
        const j = charEnd(s, p + 1);
        if (j > 0 || !sameAfter(s, p + 1, -j)) break;
        i = p + 2;
        prev = "symbol";
        continue;
      } else if (before === "symbol" && s[p - 1] === "]") {
        i = p + 1;
        prev = "symbol";
        continue;
      } else {
        const space = before === "space" || (before === "symbol" && OPEN.includes(s[p - 1]));
        const j = charEnd(s, p);
        if (j < 0) {
          if (space || !sameAfter(s, p, -j)) break;
          i = p + 1;
          prev = "symbol";
          continue;
        }
        const c = point(s, p + 1);
        if (!space && !(before === "symbol" && j === p + 2 + c.length && first(c) &&
                        j < s.length && (LEAN_SPACE + CLOSE + ",").includes(s[j]))) break;
        i = j;
      }
    }
    prev = "space";
  }
  if (!from) return s;
  out.push(s.slice(from));
  return out.join("");
}

/** prooflen.py strip(): the code without comments, and (unless keepWhitespace) without whitespace. */
export function stripLean(src: string, keepWhitespace = false): string {
  const code = withoutComments(wellFormed(src).replace(/\r\n?/g, "\n"));
  return keepWhitespace ? code : code.replace(PY_SPACE, "");
}
/** The length the shortest-proof rule compares (prooflen.py length): code points of stripLean(src). */
export function normLen(src: string): number {
  const s = stripLean(src);
  let k = s.length;
  for (let i = 0; i < s.length; i++) {   // (a surrogate pair is one code point; stripLean leaves no lone ones)
    const c = s.charCodeAt(i);
    if (c >= 0xd800 && c <= 0xdbff) { k--; i++; }
  }
  return k;
}
/** prooflen.py shorter(): a proof of length `next` replaces one of length `cur` only if 5% and 20 characters shorter. */
export function isShorter(cur: number, next: number): boolean {
  return next <= cur * MIN_RATIO && cur - next >= MIN_CHARS;
}

// --- POST /api/queue {action: "main_sync"} ---------------------------------------------------------------------------
const bool = (v: unknown) => v === undefined || typeof v === "boolean";
function isoTime(v: unknown): string | null {
  if (typeof v !== "string" || !ISO_UTC_RE.test(v)) return null;
  const t = Date.parse(v);
  return Number.isFinite(t) ? new Date(t).toISOString() : null;
}

/**
 * Validates a main_sync body: {commit, base, expect?, expectSync?: {syncId, seq}, syncId, seq, observedAt, added: [{path,
 * blob, normLen, addedAt}], removed: [path], reset?, more?}. Times are ISO UTC and stored as toISOString's; addedAt may be
 * null (unknown).
 */
export function parseMainSync(b: Record<string, unknown>): MainSyncRequest | { error: string; hint: string } {
  const bad = (hint: string) => ({ error: "bad_request", hint });
  if (typeof b.commit !== "string" || !SHA1_RE.test(b.commit)) return bad("commit: 40 hex");
  const sha = (v: unknown) => v === null || v === undefined || (typeof v === "string" && SHA1_RE.test(v));
  if (!sha(b.base)) return bad("base: 40 hex or null");
  if (!sha(b.expect)) return bad("expect: 40 hex or null");
  let expectSync: { syncId: string; seq: number } | null = null;
  if (b.expectSync !== undefined && b.expectSync !== null) {
    const x = b.expectSync as Record<string, unknown>;
    if (typeof x !== "object" || typeof x.syncId !== "string" || !SYNC_ID_RE.test(x.syncId) || !Number.isSafeInteger(x.seq) || (x.seq as number) < 1) {
      return bad("expectSync: {syncId, seq} of the sync in progress taken over, or null");
    }
    expectSync = { syncId: x.syncId, seq: x.seq as number };
  }
  if (!bool(b.reset) || !bool(b.more)) return bad("reset, more: true or false");
  const base = (b.base as string | null | undefined) ?? null, expect = (b.expect as string | null | undefined) ?? null;
  const reset = b.reset === true, more = b.more === true;
  if (typeof b.syncId !== "string" || !SYNC_ID_RE.test(b.syncId)) return bad("syncId: 8 to 64 of A-Z a-z 0-9 _ -");
  if (!Number.isSafeInteger(b.seq) || (b.seq as number) < 1) return bad("seq: 1, 2, ... (the chunk's number in its sync)");
  const seq = b.seq as number;
  if (reset !== (base === null && seq === 1)) return bad("reset: exactly the first chunk of a full load (base null)");
  const observedAt = isoTime(b.observedAt);
  if (!observedAt) return bad("observedAt: an ISO UTC time");
  if (b.gone !== undefined) return bad("gone: no longer taken (every load sends each path's addedAt)");
  const addedIn = b.added ?? [], removedIn = b.removed ?? [];
  if (!Array.isArray(addedIn) || !Array.isArray(removedIn)) return bad("added, removed: arrays");
  if (addedIn.length + removedIn.length > MAIN_SYNC_MAX) return bad(`at most ${MAIN_SYNC_MAX} entries a call`);
  const added: MainEntry[] = [];
  for (const x of addedIn) {
    const o = x as Record<string, unknown>;
    if (!o || typeof o !== "object" || typeof o.path !== "string" || !MAIN_PATH_RE.test(o.path)) return bad("added[].path: proofs|reductions|statements/<id>.lean");
    if (typeof o.blob !== "string" || !SHA1_RE.test(o.blob)) return bad("added[].blob: 40 hex");
    const nl = o.normLen ?? null;
    if (!(nl === null || (Number.isSafeInteger(nl) && (nl as number) >= 0))) return bad("added[].normLen: a whole number or null");
    if (!("addedAt" in o)) return bad("added[].addedAt: an ISO UTC time or null (unknown)");
    const t = o.addedAt === null ? null : isoTime(o.addedAt);
    if (o.addedAt !== null && !t) return bad("added[].addedAt: an ISO UTC time or null (unknown)");
    added.push({ path: o.path, blob: o.blob, normLen: nl as number | null, addedAt: t });
  }
  if (!removedIn.every((p) => typeof p === "string" && MAIN_PATH_RE.test(p))) return bad("removed[]: proofs|reductions|statements/<id>.lean");
  const paths = [...added.map((x) => x.path), ...(removedIn as string[])];
  if (new Set(paths).size !== paths.length) return bad("a path at most once a call");
  return { commit: b.commit, base, expect: reset ? expect : null, expectSync: reset ? expectSync : null, syncId: b.syncId, seq, reset, more, observedAt, added, removed: removedIn as string[] };
}

/** The answer to a main_sync call: {ok, result: ok|base_mismatch, state} (state: mainSyncState after it; null if unreadable). */
export async function mainSyncAction(store: MainIndexStore, b: Record<string, unknown>, now: Date) {
  const r = parseMainSync(b);
  if ("error" in r) return { status: 400, body: r };
  const result = await store.mainSync(r, now);
  const state = await store.mainSyncState().catch(() => null);
  return { status: 200, body: { ok: result === "ok", result, state } };
}

/** Validates a main_invalidate body: {commit, gen, main, observedAt} (commit and main differ). */
export function parseMainInvalidate(b: Record<string, unknown>): MainInvalidateRequest | { error: string; hint: string } {
  const bad = (hint: string) => ({ error: "bad_request", hint });
  if (typeof b.commit !== "string" || !SHA1_RE.test(b.commit)) return bad("commit: 40 hex (the commit the index records)");
  if (!Number.isSafeInteger(b.gen) || (b.gen as number) < 0) return bad("gen: the generation read");
  if (typeof b.main !== "string" || !SHA1_RE.test(b.main) || b.main === b.commit) return bad("main: 40 hex, main as observed (not commit)");
  const observedAt = isoTime(b.observedAt);
  if (!observedAt) return bad("observedAt: an ISO UTC time");
  return { commit: b.commit, gen: b.gen as number, main: b.main, observedAt };
}

/** The answer to a main_invalidate call: {ok, result: ok|base_mismatch, state}. */
export async function mainInvalidateAction(store: MainIndexStore, b: Record<string, unknown>, now: Date) {
  const r = parseMainInvalidate(b);
  if ("error" in r) return { status: 400, body: r };
  if (typeof store.mainInvalidate !== "function") return { status: 501, body: { error: "not_supported" } };
  const result = await store.mainInvalidate(r, now);
  const state = await store.mainSyncState().catch(() => null);
  return { status: 200, body: { ok: result === "ok", result, state } };
}

/** The answer to a main_state call (the job's read of the record, authenticated): {ok, state}; 503 when it cannot be read
 * (never an empty record: the job would take it for "no index" and send a full load). state.unknownLens: the proofs whose
 * normLen is unknown (at most MAIN_UNKNOWN_LENS_MAX; left out when they cannot be read: only a backfill is missed). */
export async function mainStateAction(store: MainIndexStore) {
  let state: MainSyncState;
  try { state = await store.mainSyncState(); }
  catch { return { status: 503, body: { ok: false, error: "unavailable" } }; }
  if (state.commit && !state.pending && typeof store.mainUnknownLens === "function") {
    try { state = { ...state, unknownLens: await store.mainUnknownLens(MAIN_UNKNOWN_LENS_MAX) }; } catch { /* (no backfill this time) */ }
  }
  return { status: 200, body: { ok: true, state } };
}
