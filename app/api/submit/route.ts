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
    // main as the batch job last synced it (lib/mainindex.ts), ONE snapshot, read during a sync too (duringSync: a delta
    // in progress, or a full load, is not "no index": Julian's review r1 B). Fresh (main as it is now: within
    // MAIN_INDEX_MAX_AGE_MS, the Worker variable overrides it, no sync in progress): the door refuses exact copies
    // (lib/submitcore.ts deadOnMain) and hints. Older, up to the desk's ON_MAIN_MAX_AGE_MS (6 h), or mid-sync: everything
    // receipted, no hint (Julian's review r1 E). No usable index (none, older than 6 h, an error): 503
    // main_index_unavailable to clients 2 and later, nothing received (fail closed, 21 Dec; SUBMIT_FAIL_OPEN="1"
    // receipts unchecked files as before)
    main: async (paths: string[]) => {
      const hintAge = mainIndexMaxAgeMs();
      const snap = await freshMainSnapshot(store, paths, now, Math.max(hintAge, ON_MAIN_MAX_AGE_MS), { duringSync: true });
      if (!snap) return null;
      if (snap.loading) console.log({ event: "submit_main_loading" });
      const at = Date.parse(snap.observedAt);
      return { commit: snap.commit, files: snap.files, normLen, isShorter, fresh: !snap.pending && !snap.loading && Number.isFinite(at) && now.getTime() - at <= hintAge };
    },
    mainRequired: !submitFailOpen(),
    // tools/oma.sh sends X-OMA-Client: 2 from 21 Dec and reads already_on_main and the 503; an older client is answered
    // as before 21 Dec, no refusal and no 503 on main (lib/submitcore.ts; Julian's review r1 A)
    client: clientVersion(req.headers.get("x-oma-client")),
  });
  const { status, ...rest } = out;
  const res = json(rest, status);
  if (status === 503) { console.error({ event: "submit_503", error: (rest as { error?: string }).error }); res.headers.set("Retry-After", "30"); }
  return res;
}
export const POST = guarded(post);

/** X-OMA-Client: a whole number from 1 to 99; absent or anything else: 1 (a client older than this header). */
function clientVersion(v: string | null): number {
  const n = /^[0-9]{1,2}$/.test(String(v ?? "").trim()) ? Number(String(v).trim()) : 1;
  return n >= 1 ? n : 1;
}
