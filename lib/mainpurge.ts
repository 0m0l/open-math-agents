/**
 * The queue's purge, JOB-CONFIRMED: queued receipts that can no longer land (their path on main, a proof not shorter
 * than main's) rejected before any claim, so they cost no claim slot and none of the batch job's checks. The site never
 * rejects a receipt on its own copy of main (main_files, lib/mainindex.ts): that copy may lag main (an upstream revert or
 * a lengthened proof leaves no trace in it until the next sync). Instead, two calls of the batch job (tools/site_batch.sh
 * --main-sync, in the background, never in a claim's way), POST /api/queue:
 *   purge_candidates {paths?}: the site OFFERS a bounded list of candidates from its copy of main (lib/submitstore.ts
 *     purgeCandidates: seq, path, gitBlob, the candidate's normLen for a proof that differs, the reason it guesses;
 *     the receipts at the paths named, then those received since the last purge (the door's hinted files among them,
 *     lib/submitcore.ts mainHints), then a sweep), and the next places of its cursors (cursor, tail); writes nothing;
 *   purge_confirm {commit, observedAt, confirmed: [{seq, path, reason, len?, mainLen?, gen?, gitBlob?, mainBlob?}], cursor?, tail?}: the job sends back those it
 *     CONFIRMED against main as it fetched it itself after the offer (commit, fetched at observedAt): the path on that
 *     tree with the same blob, or a statement or reduction there (already_on_main), or a proof there that the candidate
 *     is not shorter than (not_shorter: main's length measured by the job with tools/prooflen.py, the shortest-proof
 *     rule). The site rejects each only if it is still as it was offered (queued, never claimed: purgeConfirm), and
 *     stores the cursors with them (the job sends them once it judged every candidate of the offer; commit and
 *     observedAt may be left out when it confirms none): a round whose confirmations are lost moves neither cursor.
 * That is the batch job's own judgement on its own fetched main, the one it makes on every file it claims; anything it
 * cannot confirm (its fetch failed, a blob it cannot read) is not purged, and stays queued for a claim to decide.
 *
 * Only while the site is live and its receipt log whole (`gate`: the live switch, the restore guard open, D1's last
 * receipt at or past the high-water mark, each read afresh by a strict reader that tells "read, absent" from "could not
 * be read": submitLiveStrict, submitRestoreGuardStrict, submitSeqMark.strictFloor): after a restore of D1, receipts that
 * landed after the snapshot read as queued again (their own bytes on main), and must be left to the batch job's "landed
 * earlier". A gate that is closed, or that cannot be read: nothing offered, nothing rejected.
 *
 * Candidates only from a recent copy (at most PURGE_MAX_AGE_MS old, or the operator's MAIN_INDEX_MAX_AGE_MS if shorter),
 * and only receipts received by the time main was observed; a confirmation only of receipts received by the job's own
 * observation of main. FAIL OPEN everywhere: a call that fails leaves the queue as it was.
 */
import type { gitBlobId, PurgeConfirmItem, QueueStore, RestoreGuard, SeqMark, SubmitStore } from "@/lib/submitcore";

/** At most this many candidates offered (and confirmations taken) a call, this many receipts examined (paths and window
 * together), this many bytes of proof bodies a call and this many a read (D1; the Worker's memory). */
export const PURGE_LIMIT = 200, PURGE_SCAN = 2000, PURGE_MAX_BYTES = 8_000_000, PURGE_BATCH_BYTES = 2_000_000;
/** At most this many paths a purge_candidates call names (the job's last sync's added paths). */
export const PURGE_PATHS_MAX = 500;
/** The oldest copy of main (from its observation) the site offers candidates from. */
export const PURGE_MAX_AGE_MS = 5 * 60_000;
/** The purge's freshness: PURGE_MAX_AGE_MS, or the operator's MAIN_INDEX_MAX_AGE_MS (lib/submitenv.ts) when shorter. */
export function purgeMaxAgeMs(override?: number): number {
  return typeof override === "number" && Number.isFinite(override) && override > 0 ? Math.min(override, PURGE_MAX_AGE_MS) : PURGE_MAX_AGE_MS;
}
const PATH_RE = /^(proofs|reductions|statements)\/[A-Za-z0-9_.'-]+\.lean$/;
type Rule = { normLen: (src: string) => number; isShorter: (cur: number, next: number) => boolean; maxAgeMs?: number };
type Answer = { status: number; body: Record<string, unknown> };
const errorOf = (e: unknown) => String(e instanceof Error ? e.message : e).slice(0, 200);

/** purge_candidates {paths?}: {ok, candidates, commit, scanned, cursor, tail, tailDone, bytes, skipped?}; the gate closed: skipped "closed". */
export async function purgeCandidatesAction(
  store: QueueStore, b: Record<string, unknown>, now: Date, rule: Rule, gate: () => Promise<boolean> = async () => false,
): Promise<Answer> {
  const paths = b.paths ?? [];
  if (!Array.isArray(paths) || paths.length > PURGE_PATHS_MAX || !paths.every((p) => typeof p === "string" && PATH_RE.test(p))) {
    return { status: 400, body: { error: "bad_request", hint: `paths: at most ${PURGE_PATHS_MAX} paths of statements/, reductions/ or proofs/` } };
  }
  if (!store.purgeCandidates || !store.purgeConfirm) return { status: 200, body: { ok: true, candidates: [], skipped: "unsupported" } };
  try { if (!(await gate())) return { status: 200, body: { ok: true, candidates: [], skipped: "closed" } }; } catch { return { status: 200, body: { ok: true, candidates: [], skipped: "closed" } }; }
  try {
    const r = await store.purgeCandidates(now, {
      normLen: rule.normLen, shorter: rule.isShorter, paths: paths as string[],
      limit: PURGE_LIMIT, scan: PURGE_SCAN, maxBytes: PURGE_MAX_BYTES, batchBytes: PURGE_BATCH_BYTES, maxAgeMs: purgeMaxAgeMs(rule.maxAgeMs),
    });
    return { status: 200, body: { ok: true, ...r } };
  } catch (e) {
    return { status: 200, body: { ok: true, candidates: [], skipped: "failed", error: errorOf(e) } };
  }
}

/**
 * The confirmations, as the job sends them: each {seq, path, reason}, and for not_shorter both lengths (whole numbers)
 * and the generation and both blob IDs, with the candidate's not shorter than main's (isShorter: the rule the job applied). Anything malformed: null.
 */
export function parseConfirmed(v: unknown, isShorter: Rule["isShorter"]): PurgeConfirmItem[] | null {
  if (!Array.isArray(v) || v.length > PURGE_LIMIT) return null;
  const out: PurgeConfirmItem[] = [];
  const seen = new Set<number>();
  const len = (x: unknown) => Number.isSafeInteger(x) && (x as number) >= 0;
  for (const x of v as Record<string, unknown>[]) {
    if (!x || typeof x !== "object" || !Number.isSafeInteger(x.seq) || (x.seq as number) <= 0 || seen.has(x.seq as number)) return null;
    if (typeof x.path !== "string" || !PATH_RE.test(x.path)) return null;
    if (x.reason === "already_on_main") out.push({ seq: x.seq as number, path: x.path, reason: "already_on_main" });
    else if (x.reason === "not_shorter" && x.path.startsWith("proofs/") && len(x.len) && len(x.mainLen) && !isShorter(x.mainLen as number, x.len as number)) {
      // Legacy jobs cannot tie the comparison to an offer. Leave these for ordinary verification.
      if (!Number.isSafeInteger(x.gen) || (x.gen as number) <= 0 ||
          typeof x.gitBlob !== "string" || !/^[0-9a-f]{40}$/.test(x.gitBlob) ||
          typeof x.mainBlob !== "string" || !/^[0-9a-f]{40}$/.test(x.mainBlob)) continue;
      out.push({ seq: x.seq as number, path: x.path, reason: "not_shorter", len: x.len as number, mainLen: x.mainLen as number,
        gen: x.gen as number, gitBlob: x.gitBlob, mainBlob: x.mainBlob });
    } else return null;
    seen.add(x.seq as number);
  }
  return out;
}

/** purge_confirm {commit?, observedAt?, confirmed, cursor?, tail?}: {ok, rejected, already_on_main, not_shorter}; the
 * gate closed: skipped (nothing rejected, no cursor moved). commit and observedAt are required with any confirmation. */
export async function purgeConfirmAction(
  store: QueueStore, b: Record<string, unknown>, now: Date, rule: Rule & { gitBlobId: typeof gitBlobId }, gate: () => Promise<boolean> = async () => false,
): Promise<Answer> {
  const items = parseConfirmed(b.confirmed, rule.isShorter);
  const observed = typeof b.observedAt === "string" ? Date.parse(b.observedAt) : NaN;
  const mark = (v: unknown) => v === undefined || (Number.isSafeInteger(v) && (v as number) >= 0);
  const stamped = typeof b.commit === "string" && /^[0-9a-f]{40}$/.test(b.commit) && Number.isFinite(observed);
  if (!items || (items.length && !stamped) || (b.commit !== undefined && !stamped) || !mark(b.cursor) || !mark(b.tail)) {
    return { status: 400, body: { error: "bad_request", hint: `commit (40 hex) and observedAt (ISO time) with any confirmation, confirmed: at most ${PURGE_LIMIT} [{seq, path, reason: already_on_main | not_shorter, len?, mainLen?, gen?, gitBlob?, mainBlob?}], cursor?, tail? (whole numbers)` } };
  }
  const none = (skipped: string, extra: Record<string, unknown> = {}) => ({ status: 200, body: { ok: true, rejected: [], already_on_main: 0, not_shorter: 0, skipped, ...extra } });
  if (!store.purgeConfirm) return none("unsupported");
  try { if (!(await gate())) return none("closed"); } catch { return none("closed"); }
  try {
    // A prior offer may have been measured by older code. Reread the immutable receipts with
    // today's scanner and the same bounded budget. A miss (including budget exhaustion) is
    // left to the ordinary claim. Never take the guard from the request.
    const seqs = items.filter(x => x.reason === "not_shorter").map(x => x.seq);
    const verified = new Set<number>();
    // An index heartbeat can refresh the same generation without refreshing the job's Git read.
    const age = now.getTime() - observed;
    if (seqs.length && store.purgeCandidates && age >= -60_000 && age <= purgeMaxAgeMs(rule.maxAgeMs)) {
      const offer = await store.purgeCandidates(now, {
        normLen: rule.normLen, shorter: rule.isShorter, recheck: { seqs, verifyBlob: rule.gitBlobId }, limit: PURGE_LIMIT, scan: PURGE_SCAN,
        maxBytes: PURGE_MAX_BYTES, batchBytes: PURGE_BATCH_BYTES, maxAgeMs: purgeMaxAgeMs(rule.maxAgeMs),
      });
      const gen = offer.gen;
      if (offer.commit === b.commit && gen !== undefined && Number.isSafeInteger(gen) && gen > 0) {
        const fresh = new Map(offer.candidates.map(c => [c.seq, c]));
        for (const x of items) {
          const c = fresh.get(x.seq);
          if (x.reason === "not_shorter" && c?.reason === "not_shorter" && c.path === x.path && c.normLen === x.len &&
              x.gen === gen && x.gitBlob === c.gitBlob) {
            verified.add(x.seq);
          }
        }
      }
    }
    const r = await store.purgeConfirm(now, {
      ...(stamped ? { commit: b.commit as string, observedAt: new Date(observed).toISOString() } : {}),
      items: items.filter(x => x.reason === "already_on_main" || verified.has(x.seq)),
      ...(b.cursor !== undefined ? { cursor: b.cursor as number } : {}), ...(b.tail !== undefined ? { tail: b.tail as number } : {}),
    });
    return { status: 200, body: { ok: true, ...r } };
  } catch (e) {
    return none("failed", { error: errorOf(e) });
  }
}

/**
 * The purge's gate (the route's, injected): true only when the live switch reads true, the restore guard reads open
 * (lib/submitcore.ts restoreGate answers null; an unreadable guard is closed) and D1's last receipt is at or past the
 * receipt log's high-water mark. Strict readers only (lib/submitenv.ts submitLiveStrict, submitRestoreGuardStrict,
 * submitSeqMark.strictFloor): each answers what KV holds now, null when it cannot be read; a reader that answers null,
 * anything but a whole number for the mark, a mark without strictFloor, or a read that throws: false.
 */
export function purgeGate(d: {
  store: Pick<SubmitStore, "head" | "receiptHash">; live: () => Promise<boolean | null>; guard: () => Promise<RestoreGuard>; seqMark: SeqMark;
  restoreGate: (store: Pick<SubmitStore, "head" | "receiptHash">, guard?: RestoreGuard) => Promise<unknown>;
}): () => Promise<boolean> {
  return async () => {
    try {
      if ((await d.live()) !== true) return false;
      const guard = await d.guard();
      if (!guard || guard.unreadable) return false;
      if (await d.restoreGate(d.store, guard)) return false;
      if (typeof d.seqMark.strictFloor !== "function") return false;
      const floor = await d.seqMark.strictFloor();
      if (typeof floor !== "number" || !Number.isSafeInteger(floor) || floor < 0) return false;
      return !(floor && (await d.store.head()).seq < floor);
    } catch {
      return false;
    }
  };
}
