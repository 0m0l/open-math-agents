import { guarded, json } from "@/lib/desk";
import { acceptSubmission, PROTOCOL, readLimited, checkpointState, restoreGate, SUBMIT_BODY_MAX } from "@/lib/submitcore";
import { freshMainSnapshot, isShorter, normLen } from "@/lib/mainindex";
import { ON_MAIN_MAX_AGE_MS } from "@/lib/deskonmain";
import { blobMirrorBound, githubKeys, mainIndexMaxAgeMs, submitBlobBackfill, submitBlobMirror, submitBlobMode, submitDbMaxBytes, submitLive, submitRestoreGuard, submitSeqMark, submitSiteBytesPerDay, submitStore, submitFailOpen } from "@/lib/submitenv";

/**
 * Submissions through the site: signed, checked at the door, stored, receipted (lib/submitcore.ts); while the site is
 * live (lib/submitenv.ts submitLive) the receipted files are also queued for the batch job, which lands and credits them.
 * Per-IP limits are Cloudflare's (a rate limiting rule: docs/site-submissions.md); the per-handle ones are the door's.
 */
export async function GET() {
  const live = await submitLive(), store = submitStore();
  // (blobStore: where new files' contents go, and this isolate's bucket writes and reads since it started; backfill: the
  // move of the bodies stored in D1 before, from the database, shared by every isolate: lib/submitstore.ts blobBackfillStep;
  // mirror: the R2 copy, SUBMIT_BLOB_MIRROR, whether its binding is there, and this isolate's writes and reads of it)
  return json({ ...PROTOCOL, limits: { ...PROTOCOL.limits, siteBytesPerDay: submitSiteBytesPerDay(), dbMaxBytes: submitDbMaxBytes() }, enabled: Boolean(store), mode: live ? "live" : "shadow",
    ...(store ? { receipts: await receiptsState(store), blobStore: { mode: submitBlobMode(), ...store.blobStats,
      mirror: { mode: submitBlobMirror(), bound: blobMirrorBound(), ...store.mirrorStats }, backfill: await backfillState(store) } } : {}) });
}
/** The backfill's switch and progress (null progress: it never ran); an unreadable progress row fails nothing here. */
async function backfillState(store: NonNullable<ReturnType<typeof submitStore>>) {
  const sw = submitBlobBackfill();
  try {
    return { ...sw, runs: sw.on && submitBlobMode() === "hf", progress: await store.blobBackfillState() };
  } catch {
    return { ...sw, runs: sw.on && submitBlobMode() === "hf", progress: null, unreadable: true };
  }
}
/**
 * Whether receipts are issued now, and the restore guard as this deployment reads it (KV, docs/site-submissions.md):
 * closed, the checkpoint (number and hash) and whether the log holds it, shown even while closed, and the log's head, so
 * the checkpoint is verified before the database is restored and again before reopening (checkpoint.seq == head.seq);
 * and the receipt numbers' high-water mark (mark: the log behind it refuses receipts too).
 */
async function receiptsState(store: NonNullable<ReturnType<typeof submitStore>>) {
  const guard = await submitRestoreGuard();
  const about = { closed: guard.closed, ...(guard.malformed ? { malformed: guard.malformed } : {}), ...(guard.unreadable ? { unreadable: guard.unreadable } : {}) };
  try {
    const head = await store.head();
    // (the high-water mark of receipt numbers in KV, lib/submitcore.ts kvSeqMark: the log behind it refuses too)
    let mark = 0;
    try { mark = await submitSeqMark.floor(); } catch { mark = 0; }
    const gate = (await restoreGate(store, guard)) ?? (head.seq < mark ? { error: "receipt_log_behind" } : null);
    const cp = guard.checkpoint ? { ...guard.checkpoint, state: await checkpointState(store, guard.checkpoint) } : null;
    return { open: !gate, ...(gate ? { refused: gate.error } : {}), ...about, checkpoint: cp, head, mark };
  } catch {
    return { open: false, refused: "receipt_log_unreadable", ...about, checkpoint: guard.checkpoint, head: null };
  }
}

async function post(req: Request) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled", hint: "send a [batch] pull request instead (tools/oma.sh does)" }, 503);
  // the files as UTF-8, the manifest and signature (lib/submitcore.ts SUBMIT_BODY_MAX: bounded so two requests at once
  // fit an isolate's memory); the text is parsed and dropped before the files are checked
  let text: string | null = await readLimited(req, SUBMIT_BODY_MAX);
  if (text === null) return json({ error: "submission_too_large", hint: `send fewer files at once (the body may be ${SUBMIT_BODY_MAX} bytes; send UTF-8 as is, not \\u escapes)` }, 413);
  let body: unknown;
  try { body = JSON.parse(text); } catch { return json({ error: "bad_request", hint: "the body must be JSON" }, 400); }
  text = null;
  if (!body || typeof body !== "object" || Array.isArray(body)) return json({ error: "bad_request" }, 400);
  const now = new Date();
  const out = await acceptSubmission(store, githubKeys, body as Record<string, unknown>, now, {
    live: await submitLive(), guard: await submitRestoreGuard(), siteBytesPerDay: submitSiteBytesPerDay(), dbMaxBytes: submitDbMaxBytes(), seqMark: submitSeqMark,
    // main as the batch job last synced it (lib/mainindex.ts), ONE snapshot: the door's refusals (lib/submitcore.ts
    // deadOnMain: an exact copy of a proof, a statement or reduction already there) from an index up to the desk's
    // ON_MAIN_MAX_AGE_MS old (1 h; syncs lagged up to 35 min over a day),
    // and the advisory mainHints only from one within MAIN_INDEX_MAX_AGE_MS (the Worker variable overrides it). No usable
    // index (none, a full load in progress, older than 1 h, an error): 503 main_index_unavailable, nothing received (fail
    // closed, 21 Dec; SUBMIT_FAIL_OPEN="1" restores receipting unchecked files)
    // (desk-fail-closed r1: refusals only from a copy at most ON_MAIN_MAX_AGE_MS old, 1 h, P1-E; never from a sync in
    // progress, whose rows are partly the next commit's (Jannes's two-chunk case, r2): no snapshot then; refusals and the 503 only for a client that says it understands them, P1-A, lib/submitcore.ts
    // doorAccepts; SUBMIT_FAIL_OPEN = "1", the door's own switch, receipts what it could not check, F)
    main: async (paths: string[]) => {
      const hintAge = mainIndexMaxAgeMs();
      const snap = await freshMainSnapshot(store, paths, now, Math.max(hintAge, ON_MAIN_MAX_AGE_MS));
      if (!snap) return null;
      const at = Date.parse(snap.observedAt), age = Number.isFinite(at) ? now.getTime() - at : Infinity;
      return { commit: snap.commit, files: snap.files, normLen, isShorter, fresh: age <= hintAge, refusable: age <= ON_MAIN_MAX_AGE_MS };
    },
    mainRequired: !submitFailOpen(),
  });
  const { status, ...rest } = out;
  const res = json(rest, status);
  if (status === 503) { console.error({ event: "submit_503", error: (rest as { error?: string }).error }); res.headers.set("Retry-After", "30"); }
  return res;
}
export const POST = guarded(post);
