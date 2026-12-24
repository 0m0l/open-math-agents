import { guarded, json } from "@/lib/desk";
import { verifyWorkflowToken, PR_INGEST_FILE } from "@/lib/ghoidc";
import { getPrList } from "@/lib/submissions";
import { cachedJSON } from "@/lib/edgecache";
import { BLOCKERS_MAX, BLOCKERS_TTL, EARLIEST_TTL, PATH_SHAPE_RE, HANDLE_RE, QUEUE_BODY_MAX, deadBatchSet, earliestCacheKey, earliestView, openPrSet, parseCredits, parseResults, readLimited, restoreGate } from "@/lib/submitcore";
import { mainIndexMaxAgeMs, submitLive, submitLiveStrict, submitRestoreGuard, submitRestoreGuardStrict, submitSeqMark, submitStore } from "@/lib/submitenv";
import { PR_LEDGER_MAX_ROWS, acceptRedAlertDrill, acceptCreditArmed, acceptKillRecord, acceptRecheck, acceptShadow, acceptSummary, acceptUnmirroredExist, ensureAcceptSchema, parseAcceptFiles, parsePathReserve, parsePrLedgerPut, pathReserve, prLedgerPut } from "@/lib/acceptshadow";
import type { MirrorAcceptance } from "@/lib/submitstore";
import { acceptHolds } from "@/lib/acceptholds";
import { laneGate, laneKeyName, laneMode, laneRejections, laneSkipMarks, takeLaneRate, type LaneMode } from "@/lib/acceptlane";
import { laneAdmit } from "@/lib/acceptadmit";
import { isShorter, mainInvalidateAction, mainStateAction, mainSyncAction, normLen } from "@/lib/mainindex";
// (the workflows whose OIDC token the queue takes: the lanes' batch-pr.yml; and, for pr_ledger_put only, the PR ingester)
const QUEUE_FILES: readonly string[] = ["batch-pr.yml"];
const QUEUE_LEDGER_FILES: readonly string[] = ["batch-pr.yml", PR_INGEST_FILE];
// (path_reserve: every publisher of main, the lanes' batch-pr.yml and the merger's backlog.yml; that action only)
const QUEUE_RESERVE_FILES: readonly string[] = ["batch-pr.yml", "backlog.yml"];
import { purgeCandidatesAction, purgeConfirmAction, purgeGate } from "@/lib/mainpurge";

/** A receipt is claimed only once the merger's list of open pull requests is this much newer than it: the batch job then
 * sees every pull request opened before the receipt (the filing order between the two; the listing takes minutes). */
const ORDER_MARGIN_MS = 30 * 60_000;
const LEASE_SECONDS = 3600;     // a claim's files return to the queue if the job neither lands nor rejects them by then
const MAX_FILES = 200, MAX_BYTES = 8_000_000;
/**
 * Large files' share of a claim's bytes (lib/submitstore.ts claim, opts.large). A claim ends at maxBytes (8 MB), long before its 200 files:
 * 24 Dec, 07:30-11:17Z, all 33 claims stopped at 8 MB with 47-156 files; the files of 256 KB and more were 12% of the
 * files claimed and 57% of their bytes. A submission whose files are LARGE.file bytes or more on average counts as
 * large; all of them together take at most LARGE.bytes of a claim while anything else can be claimed (one always
 * goes in every claim, whatever its size, and the share is lifted once a round takes nothing else, or from the fourth
 * round on, so the room is not left empty). The claim's order, its other shares, its files and its bytes in all are as before.
 */
const LARGE = { file: 256 * 1024, bytes: 3_000_000 };

/** The accept settings (lib/acceptenv.ts), loaded only where one is needed; not loadable: every switch off (as today). */
async function acceptEnv() {
  try { return await import("@/lib/acceptenv"); } catch { return null; }
}
/**
 * GET /api/queue: whether the site is live and how many receipts stand where (public; the counts are at most a minute
 * old: up to 30 s in D1SubmitStore.counts and 30 s in the shared cache).
 * GET /api/queue?view=earliest&paths=<file>,...&by=<author>: for each file, the earliest receipt not yet landed or
 * rejected from another author (the batch job's filing order: an earlier receipt goes before a later pull request);
 * without by=, the earliest and ("other") the earliest from another handle, for any author (the merger asks for up to
 * 200 files at once); nothing while the site is not live (lib/submitcore.ts earliestView). Cached 20 s per set of files
 * and author (lib/submitcore.ts earliestCacheKey).
 */
async function get(req: Request) {
  const store = submitStore();
  const sp = new URL(req.url).searchParams;
  if (sp.get("view") === "earliest") {
    // by= omitted: one answer for every author (per path the earliest and the earliest from another handle)
    const paths = (sp.get("paths") ?? "").split(",").filter(Boolean), by = sp.get("by") ?? "";
    if (!paths.length || paths.length > 200 || !paths.every((p) => PATH_SHAPE_RE.test(p)) || (by !== "" && !HANDLE_RE.test(by))) return json({ error: "bad_request" }, 400);
    const live = store ? await submitLive() : false;
    if (!store || !live) return json(await earliestView(store, live, paths, by));   // (no read at all)
    // (OMA_ACCEPT_CREDIT: a receipt credited at acceptance and not on main yet answers for its path, marked accepted:
    // lib/acceptholds.ts; /api/desk/taken reads the same view and key)
    const acc = await acceptHolds();
    // Public and unauthenticated: the same set of paths and author is answered from a cache for EARLIEST_TTL seconds
    // (this isolate, then the data centre's), so repeating a request costs no D1 read; a request is at most 200 paths,
    // read 90 at a time (3 queries). A receipt received or decided in the last 20 s may not show yet: the merger asks
    // about pull requests whose checks took minutes, and asks again before it merges a held one.
    return json(await cachedJSON(`${await earliestCacheKey(paths, by)}${acc ? ":acc" : ""}`, EARLIEST_TTL, () => earliestView(store, true, paths, by, acc)));
  }
  if (!store) return json({ enabled: false, live: false });
  // Only the aggregate is shared. The live switch, restore guard and all claim decisions stay independent.
  const [live, counts] = await Promise.all([submitLive(), cachedJSON("submit-counts-v1", 30, () => store.counts(), { global: true })]);
  return json({ enabled: true, live, counts });
}

/**
 * The batch job's side of the queue (tools/site_batch.sh), only from .github/workflows/batch-pr.yml on main, proved by
 * its GitHub OIDC token: {oidc, action, ...}
 *   claim  {n, claim, main?, noLocal?, needsLocalOnly?, newPaths?, dead?}: up to n files (oldest receipt first, whole submissions), this claim's for an hour; none while
 *          the receipt log is closed or behind its checkpoint (lib/submitcore.ts restoreGate); dead: open batches the job's map
 *          found cannot land, which hold no deferred receipt at this claim (lib/submitcore.ts deadBatchSet; echoed as deadBatches, a count)
 *   renew  {claim, detail?}: the claim's lease extended; the receipts it still holds (only those may be landed); with
 *          detail: true, also each one's path, gitBlob, needsLocal and claims (the give-back's read)
 *   report {claim, results: [{seq, outcome: landed|rejected|fault|defer, sha?, reason?, retryAt?, keep?, slow?, runnerFault?, slowPassed?, needsLocal?}]} (on a defer only: slow, its check ran over its time limit, counted for its second try; runnerFault, the checker gave no verdict, counted without spending an attempt; slowPassed, it passed, its counts cleared; needsLocal, it needs a check with Lean on a runner the job may not run, so a claim with noLocal leaves its submission out until a deferral without it)
 *   credit {results: [{seq, credit: ok|held|withheld|owed|refused, due?}]}
 *   owed   {limit}: landed files whose credit is still owed (the sweep)
 *   release {seq}: a MAINTAINER's action (tools/site_batch.sh --release, run by batch-pr.yml's site_release input):
 *          the quarantined receipt (its submission's quarantined receipts) back to the queue; the receipts released
 *   main_state: the record of the site's index of main (lib/mainindex.ts), for the batch job's next sync: {ok, state}
 *          (state.unknownLens: proofs whose normLen is unknown, for the job to read again); 503 when it cannot be read
 *          (never an empty record: the job would send a full load)
 *   main_sync {commit, base, expect?, expectSync?, syncId, seq, observedAt, added: [{path, blob, normLen, addedAt|null}],
 *          removed: [path], reset?, more?}: one chunk of a sync of the site's index of main from base (the
 *          commit it records; null: a full load) to commit, at most MAIN_SYNC_MAX entries a call (more: further chunks
 *          follow); {ok, result: ok|base_mismatch, state} (tools/site_batch.sh main_sync, tools/main_sync.py)
 *   purge_candidates {paths?}: queued receipts the site's index of main says can no longer land, OFFERED to the job
 *          (never rejected on the site's index alone): {ok, candidates: [{seq, path, gitBlob, normLen|null, reason}],
 *          commit, cursor, tail, scanned, bytes, skipped?} (lib/mainpurge.ts; tools/site_batch.sh --main-sync)
 *   purge_confirm {commit?, observedAt?, confirmed: [{seq, path, reason, len?, mainLen?}], cursor?, tail?}: those the job
 *          confirmed on main as it fetched it, rejected if still never claimed, and the offer's cursors stored with them:
 *          {ok, rejected, already_on_main, not_shorter}
 * (purge_*: nothing while the site is not live or its receipt log is being restored: skipped "closed")
 *   main_invalidate {commit, gen, main, observedAt}: the index of that generation made unusable (main rolled back below
 *          it, observed strictly after the record's observation); {ok, result: ok|base_mismatch, state} *   accept {claim, files: [{seq, path, sha256, gitBlob?, envCommit?, ltsCheckCommit?, toolchain?, prereqs?, verdict?,
 *          bytes?, jobId?, attempt?, failedCheck?, receipt?: {record, sig, key_id}, envOnMain?, admit?, admitAt?,
 *          replacesBlob?}]}: SHADOW ONLY (lib/acceptshadow.ts),
 *          only while OMA_ACCEPT_SHADOW is "1" (else 404 accept_shadow_disabled): records in sub_accept what crediting
 *          these checking-server accepts now WOULD decide (would_credit, refuse reasons); changes nothing else, never a
 *          state, a credit or the claims' order: {ok, shadow: true, results: [{seq, wouldCredit, wouldCreditSansLedger, refuse (all reasons),
 *          sigOk, credited}]}.
 *          With OMA_ACCEPT_CREDIT "1" (LIVE, off by default): a file whose row says would_credit with a production receipt,
 *          still held by this claim, becomes 'accepted' (final, credit owed, mirror pending) in the same batch;
 *          credited: true for each such file (shadow: false); the first ~75 s after the switch is first seen on (the D1
 *          row sub_meta 'accept_credit_on') still a shadow (shadow: true). With a lane key (the accept lane): admit,
 *          envOnMain, admitAt and replacesBlob are the site's own (lib/acceptadmit.ts laneAdmit), the lane's ignored;
 *          refuse carries "admit:<code>"
 *   mirror_pending {limit, after?}: the bulk mirror's work list (tools/accept_mirror.sh; read only): {ok, more, files:
 *          [{seq, path, sha256, gitBlob, content, acceptedAt, envCommit, acceptance, receipt: {record, sig, key_id}}]}, ascending seq
 *   mirror_requeue {seqs, acceptances, reason}: atomically return matching pending acceptances to the queue.
 *   mirrored {seqs, mirror_sha, already?, lagSeconds?}: those receipts' bytes are on main in mirror_sha (mirror_state
 *          'done'); idempotent, never a credit: {ok, updated}. All three: 409 accept_killed (the kill switch) or
 *          accept_credit_off (OMA_ACCEPT_CREDIT off)
 *   pr_ledger_put {gen, part, parts, seed, base_gen, final, through_at, from_at, rows: [{path, filing_at, pr, merged, blob}], epoch,
 *          contract: 12} (or the probe {probe: true}, or {invalidate: true, reason, contract: 12}): the PR ledger bridge
 *          (lib/acceptshadow.ts prLedgerPut; Julian's contract 12, pr-ingest r14 docs/pr-ledger-put.md: a seed replaces
 *          the ledger and names the doneGen it replaces, its final chunk its coverage start; every chunk and invalidate
 *          carries contract 12, a 400 without it, so no older sender's request lands), the one
 *          action that also takes the PR ingester's pr-ingest.yml@main token: {ok, contract: 12, applied, throughAt,
 *          seeded, gen, doneGen, mainSha, epoch};
 *          400 a bad body or any unknown or missing field; 409 stale_epoch, stale_gen, seed_required, gen_in_flight, base_gen or
 *          out_of_order (nothing written). With OMA_ACCEPT_SHADOW and OMA_ACCEPT_CREDIT off, the probe and the invalidate
 *          are still answered (200, the same answer: an invalidate's shows its new epoch) whenever the D1 binding exists;
 *          a chunk, a bad body, or no binding: 404 accept_shadow_disabled (Codex + Neon review of c12, P1)
 *   accept_summary {days?}: the shadow's accuracy over the rows accepted in the last days (1-90, default 7; read only),
 *          with the double-credit RED ALERTs (redAlerts, redAlertDrills, redAlertRows)
 *   accept_red_alert_drill {seq}: one forced RED ALERT for that shadow row (never a credited one): the alert row, the
 *          summary's redAlertDrills and the ACCEPT_RED_ALERT log line, crediting nothing (lib/acceptshadow.ts
 *          acceptRedAlertDrill): {ok, alerted}
 *   path_reserve {holder, items: [{path, seq?}] (or paths), ttl?}: a publisher's final reservation of the paths it is about
 *          to push (lib/acceptshadow.ts pathReserve; tools/path_reserve.sh), the one action that also takes the merger's
 *          backlog.yml@main token: {ok, required, reserved, until?, results: {<path>: {ok, by?}}}. A path held by a
 *          receipt credited at acceptance (mirror not done) answers ok: false, by "receipt <seq>": not pushed. With every
 *          accept switch off and no credited row unmirrored nothing can hold a path: all ok, nothing written (reserved:
 *          false); required: whether a credit at acceptance may exist (the holds, lib/acceptholds.ts)
 */
async function post(req: Request) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled" }, 503);
  // (read before the token can be checked, which it carries: so no more than a report's worth)
  const text = await readLimited(req, QUEUE_BODY_MAX);
  if (text === null) return json({ error: "too_large" }, 413);
  let b: Record<string, unknown> | null = null;
  try { b = JSON.parse(text) as Record<string, unknown> | null; } catch { b = null; }
  if (!b || typeof b !== "object" || Array.isArray(b)) return json({ error: "bad_request" }, 400);
  const now = new Date();
  // The accept lane (lib/acceptlane.ts, tools/accept_lane.py; DRAFT, off while OMA_ACCEPT_LANE_KEYS holds no key): a
  // bearer token instead of the OIDC token, only when the body carries no oidc. Unknown or absent: today's 401. A valid
  // key: only claim, renew, report (defer; an immediate release only in shadow; rejected only in live), accept and
  // main_state, with its own claim ids, rate limited per key, and only while the accept is on (shadow or credit; off:
  // renew and report only, for a claim in flight); the body passed on is the gate's, not the caller's
  const authz = req.headers.get("authorization");
  let lane: LaneMode | null = null;
  if (authz !== null && b.oidc === undefined) {
    const a = await acceptEnv();
    const le = a && typeof a.acceptLaneEnv === "function" ? a.acceptLaneEnv() : null;
    const name = le ? await laneKeyName(authz, le.keys) : null;
    if (!le || !name) return json({ error: "unauthorized" }, 401);
    const sh = a!.acceptShadowEnv();
    const mode = laneMode(sh);
    const db = sh?.db ?? le.db;
    if (!db) return json({ error: "accept_shadow_disabled" }, 404);
    // (killed: OMA_ACCEPT_KILL or the D1 row a re-check mismatch writes; unreadable: killed)
    const killed = !!sh && (sh.kill || (await acceptKillRecord(sh.db).catch(() => "unreadable")) !== null);
    const gate = laneGate(b, le.policy, mode, killed, now.getTime());
    if (!gate.ok) {
      console.log({ event: "queue_lane_refused", key: name, mode, error: gate.error, why: gate.why });
      return json(gate.status === 404 || gate.status === 503 ? { error: gate.error } : { error: gate.error, why: gate.why }, gate.status);
    }
    const wait = await takeLaneRate(db, name, le.policy.rpm, now.getTime());
    if (wait !== null) {
      console.log({ event: "queue_lane_throttled", key: name, action: gate.action, retryAfter: wait });
      return json({ error: "rate_limited", retry_after: wait }, 429);
    }
    console.log({ event: "queue_lane", key: name, mode, action: gate.action });
    lane = mode;
    if (gate.action === "report") {
      // the receipts the lane is done with: marked, so no lane claim takes them again; a rejection only on a signed receipt
      const marked = await laneSkipMarks(db, String(gate.body.claim), gate.body.results, now, mode);
      if (mode === "live" && sh) {
        const rj = await laneRejections(db, sh.verify, String(gate.body.claim), gate.body.results, now);
        gate.body.results = rj.results;
        if (Object.keys(rj.refused).length) console.log({ event: "queue_lane_rejection_refused", key: name, refused: rj.refused });
      }
      if (marked) console.log({ event: "queue_lane_skip", key: name, marked });
    }
    b = gate.body;
  } else {
    // (the lanes' batch-pr.yml on main for every action; the PR ingester's pr-ingest.yml on main for pr_ledger_put ONLY)
    const ledgerPut = b.action === "pr_ledger_put";
    const files = ledgerPut ? QUEUE_LEDGER_FILES : b.action === "path_reserve" ? QUEUE_RESERVE_FILES : QUEUE_FILES;
    const claims = await verifyWorkflowToken(b.oidc, files);
    if (!claims || !files.some((w) => claims.workflow_ref === `${claims.repository}/.github/workflows/${w}@refs/heads/main`)) {
      return json({ error: "unauthorized" }, 401);
    }
  }
  switch (b.action) {
    case "claim": {
      if (!(await submitLive())) return json({ live: false, files: [] });
      // while the receipt log is closed or behind its checkpoint (a restore: docs/site-submissions.md), nothing is claimed
      const gate = await restoreGate(store, await submitRestoreGuard());
      if (gate) return json({ live: true, files: [], note: `nothing is claimed while receipts are refused (${gate.error})` });
      if (typeof b.claim !== "string" || !/^[A-Za-z0-9_-]{8,64}$/.test(b.claim)) return json({ error: "bad_request", hint: "claim: 8-64 [A-Za-z0-9_-]" }, 400);
      const list = await getPrList().catch(() => null);
      const at = list ? Date.parse(list.at) : NaN;
      if (!Number.isFinite(at)) return json({ live: true, files: [], note: "no list of open pull requests: nothing is claimed (filing order)" });
      const n = Math.min(MAX_FILES, Math.max(1, Math.floor(Number(b.n) || 100)));
      // receipts received before the listing began (when the merger says), else 30 minutes before it was published
      const from = list?.listedFrom ? Date.parse(list.listedFrom) : NaN;
      const cutoff = Number.isFinite(from) && from <= at ? from : at - ORDER_MARGIN_MS;
      // main: the commit of main the job fetched (optional): only an index of exactly that commit rejects a proof as filed
      // early at the claim (lib/submitstore.ts PREREQ_HOLD_MAX_HOURS); anything else, the job decides
      const main = typeof b.main === "string" && /^[0-9a-f]{40}$/.test(b.main) ? b.main : undefined;
      // noLocal (a job that runs no Lean: tools/site_batch.sh SITE_NO_LOCAL_LEAN): the submissions with a file a job gave
      // back for a hosted runner (needsLocal) are left out; echoed, so the job knows they are
      const noLocal = b.noLocal === true;
      // needsLocalOnly (a job with Lean whose checking server is down or full): only the submissions with a file marked
      // needsLocal, checked there; echoed too. Both at once ask for nothing: refused
      const needsLocalOnly = b.needsLocalOnly === true;
      if (noLocal && needsLocalOnly) return json({ error: "bad_request", hint: "noLocal and needsLocalOnly" }, 400);
      // newPaths (true or 1; the accept lane's ACCEPT_LANE_NEW_PATHS): only whole submissions none of whose files has its
      // path on main in the site's index (lib/submitstore.ts claim), so files that cannot be credited at acceptance are
      // never claimed only to be given back; echoed, so the caller knows the site applied it. Absent: as before
      const newPaths = b.newPaths === true || b.newPaths === 1;
      // openPrs: every open pull request, [batch] ones included, not rejected, from the merger's list (fresh: getPrList;
      // its `open`, published by /api/pending; none on a list from before it: nothing held), so files deferred behind
      // one still open are not claimed only to be deferred again (lib/submitstore.ts ORDER_HOLD_SECONDS). Less the
      // batches the job says cannot land (dead: no head on GitHub, or one unrelated to main; lib/submitcore.ts
      // deadBatchSet): those hold nothing here, the job's map decides at the claim
      const dead = deadBatchSet(b.dead);
      const openPrs = openPrSet(list!.open, dead);
      const started = Date.now();
      let replay = false, unserved = 0;
      // (unserved: files of submissions whose bodies the files' bucket could not serve, given back to the queue: lib/submitstore.ts serveClaim)
      const acceptedHolds = await acceptHolds();
      const files = await store.claim(n, MAX_BYTES, b.claim, LEASE_SECONDS, now, new Date(cutoff).toISOString(),
        { main, noLocal, needsLocalOnly, openPrs, ...(lane ? {} : { large: LARGE }), ...(newPaths ? { newPaths: true } : {}), ...(acceptedHolds ? { acceptedHolds } : {}), ...(lane ? { laneSkip: lane === "live" ? "live" as const : "shadow" as const, strictN: true } : {}), onReplay: () => { replay = true; }, onUnserved: (k) => { unserved += k; } }).catch((e: unknown) => {
        // Keep payloads, tokens, file names and raw D1 errors out of this diagnostic.
        const message = String(e);
        const reason = /time.?out|timed out/i.test(message) ? "timeout" : /overload|busy/i.test(message) ? "busy"
          : /too many|limit/i.test(message) ? "limit" : /D1_ERROR/i.test(message) ? "d1" : "other";
        console.error({ event: "queue_claim_failed", reason, replay, elapsedMs: Date.now() - started });
        throw e;
      });
      // A repeated id with no current files can also mean an interrupted or still running
      // request. Never tell the lane that the entire queue is empty in that case.
      // (nor when files were left out because their bodies could not be read: the queue is not empty)
      const state = files.length ? "assigned" : replay || unserved ? "unconfirmed" : "empty";
      return json({ live: true, claim: b.claim, leaseSeconds: LEASE_SECONDS, listAt: list!.at, files,
        claimState: state, claimMs: Date.now() - started, ...(unserved ? { unserved } : {}),
        ...(state === "unconfirmed" ? { note: unserved && !replay ? "Some files could not be read from storage and went back to the queue; retry later with a fresh id."
          : "Repeated claim has no confirmed files. Preserve its lease and retry with a fresh id." } : {}),
        ...(noLocal ? { noLocal: true } : {}), ...(needsLocalOnly ? { needsLocalOnly: true } : {}), ...(newPaths ? { newPaths: true } : {}), ...(dead.size ? { deadBatches: dead.size } : {}) });
    }
    case "renew": {
      if (typeof b.claim !== "string") return json({ error: "bad_request" }, 400);
      const held = await store.renew(b.claim, LEASE_SECONDS, now);
      // (detail: the give-back's read, tools/site_split.sh split_release: never gated as a claim is (live, restore, list))
      return json({ ok: true, held, ...(b.detail === true ? { detail: await store.heldDetail(b.claim, now) } : {}) });
    }
    case "report": {
      if (typeof b.claim !== "string") return json({ error: "bad_request" }, 400);
      return json({ ok: true, results: await store.report(b.claim, parseResults(b.results), now) });
    }
    case "credit":
      return json({ ok: true, updated: await store.credit(parseCredits(b.results), now) });
    case "release": {
      if (!Number.isSafeInteger(b.seq) || (b.seq as number) <= 0) return json({ error: "bad_request", hint: "seq: a receipt number" }, 400);
      const released = await store.releaseQuarantine(b.seq as number, now);
      return json({ ok: true, released, ...(released.length ? {} : { note: "that receipt is not quarantined" }) });
    }
    case "owed": {
      // (OMA_ACCEPT_CREDIT on and not killed: the receipts credited at acceptance too, landedSha their env_commit)
      const sh = (await acceptEnv())?.acceptShadowEnv();
      const withAccepted = !!sh && sh.credit && !sh.kill && (await acceptKillRecord(sh.db)) === null;
      if (withAccepted) await ensureAcceptSchema(sh!.db);
      const limit = Math.min(200, Math.max(1, Math.floor(Number(b.limit) || 100)));
      return json({ ok: true, files: await (withAccepted ? store.owed(now, limit, true) : store.owed(now, limit)) });
    }
    case "main_state": {
      const r = await mainStateAction(store);
      // (the accept lane: its mode, which the gate above enforces)
      return json(lane ? { ...r.body, acceptMode: lane } : r.body, r.status);
    }
    case "main_sync": {
      // (whether or not the site is live: the index is main's, and only read by the door while it is fresh)
      const r = await mainSyncAction(store, b, now);
      return json(r.body, r.status);
    }
    case "purge_candidates":
    case "purge_confirm": {
      // the queue's purge, job-confirmed (lib/mainpurge.ts): only while the site is live and its receipt log whole (a
      // restored D1 shows receipts that landed after its snapshot as queued: never offered nor rejected), each read
      // afresh (strict readers: unreadable is not absent); any doubt, nothing. Candidates only from an index observed at
      // most 5 minutes ago (or MAIN_INDEX_MAX_AGE_MS if shorter)
      const whole = purgeGate({ store, live: submitLiveStrict, guard: submitRestoreGuardStrict, seqMark: submitSeqMark, restoreGate });
      const r = b.action === "purge_candidates"
        ? await purgeCandidatesAction(store, b, now, { normLen, isShorter, maxAgeMs: mainIndexMaxAgeMs() }, whole)
        : await purgeConfirmAction(store, b, now, { isShorter }, whole);
      return json(r.body, r.status);
    }
    case "blockers": {
      // the open batches queued receipts wait behind (their filing-order deferral), with how many authors and receipts
      // wait on each, most first: tools/batch_pr.sh --loop takes them first. Cached BLOCKERS_TTL seconds (stale up to
      // 600 s more while one isolate refreshes it); nothing while the site is not live
      if (!(await submitLive())) return json({ live: false, blockers: [] });
      return json(await cachedJSON("queue-blockers-v2", BLOCKERS_TTL, async () =>
        ({ live: true, blockers: await store.blockingBatches(BLOCKERS_MAX) }), { staleFor: 600 }));
    }
    case "main_invalidate": {
      const r = await mainInvalidateAction(store, b, now);
      return json(r.body, r.status);
    }
    case "accept": {
      // (shadow only: writes sub_accept and nothing else; off unless OMA_ACCEPT_SHADOW is "1")
      const sh = (await acceptEnv())?.acceptShadowEnv();
      if (!sh) return json({ error: "accept_shadow_disabled" }, 404);
      await store.init();   // (the live tables it reads exist, sub_meta among them)
      // the kill switch (OMA_ACCEPT_KILL, or the D1 row a re-check mismatch wrote): no accept write at all
      const kill = sh.kill ? "OMA_ACCEPT_KILL" : await acceptKillRecord(sh.db);
      if (kill) return json({ error: "accept_killed", kill }, 503);
      if (typeof b.claim !== "string" || !/^[A-Za-z0-9_-]{8,64}$/.test(b.claim)) return json({ error: "bad_request", hint: "claim: 8-64 [A-Za-z0-9_-]" }, 400);
      let files = parseAcceptFiles(b.files);
      if (!files) return json({ error: "bad_request", hint: "files: 1-200 of {seq, path, sha256, ...}" }, 400);
      if (lane) {
        // the accept lane (a lane key): admit, envOnMain, admitAt and the pre-state are the site's own (lib/acceptadmit.ts),
        // from the signed receipt, main_sync, main_sync_hist and main_files; whatever the lane sent for them is ignored
        const ad = await laneAdmit(sh.db, files, now, sh.verify, undefined, b.claim);
        files = ad.files;
        console.log({ event: "queue_lane_admit", mode: lane, main: ad.main, admit: ad.codes });
      }
      // OMA_ACCEPT_CREDIT on: also credited at acceptance, in the same batch, each file only on its own row's evaluation
      // (lib/submitstore.ts acceptCreditStmts), once the switch has been armed longer than the holds' cache of "none"
      // (lib/acceptshadow.ts acceptCreditArmed: until then a shadow); off: shadow only
      const armed = sh.credit && (await acceptCreditArmed(sh.db, now));
      const live = armed ? (seq: number, claim: string, at: Date) => store.acceptCreditStmts(seq, claim, at) : undefined;
      return json({ ok: true, shadow: !armed, results: await acceptShadow(sh.db, b.claim, files, now, { verify: sh.verify, maxAgeMs: sh.maxAgeMs, live }) });
    }
    case "mirrored":
    case "mirror_requeue":
    case "mirror_pending": {
      // the bulk mirror (tools/accept_mirror.sh, docs/accept-mirror.md): only while the credit at acceptance is on and the
      // kill switch is off (409 accept_killed / accept_credit_off: the tool then stops and pushes nothing)
      const a = await acceptEnv(), sh = a?.acceptShadowEnv();
      if (!sh) return json({ error: "accept_credit_off" }, 409);
      await store.init();
      if (sh.kill || (await acceptKillRecord(sh.db)) !== null) return json({ error: "accept_killed" }, 409);
      if (!sh.credit) return json({ error: "accept_credit_off" }, 409);
      await ensureAcceptSchema(sh.db);
      if (b.action === "mirror_pending") {
        // {limit, after?}: read only, ascending seq > after, within MAX_BYTES of bodies; more: rows remain
        const after = b.after === undefined || b.after === null ? 0 : Number(b.after);
        if (!Number.isSafeInteger(after) || after < 0) return json({ error: "bad_request", hint: "after: a receipt number" }, 400);
        const limit = Math.min(2000, Math.max(1, Math.floor(Number(b.limit) || 200)));
        const r = await store.mirrorPending(limit, after, MAX_BYTES);
        return json({ ok: true, more: r.more, files: r.files });
      }
      // {seqs, mirror_sha, already?, lagSeconds?}: those receipts' bytes are on main in mirror_sha (mirror_state 'done');
      // idempotent, never a credit, a state or points: {ok, updated}
      const seqs = Array.isArray(b.seqs) && b.seqs.length >= 1 && b.seqs.length <= 2000 && b.seqs.every((x: unknown) => Number.isSafeInteger(x) && (x as number) > 0)
        ? (b.seqs as number[]) : null;
      if (b.action === "mirror_requeue") {
        // Never infer the identity from the current row: an old report must not mutate a newer acceptance.
        const acceptances = Array.isArray(b.acceptances) && seqs && b.acceptances.length === seqs.length &&
          b.acceptances.every((x: MirrorAcceptance, i: number) => x && x.seq === seqs[i] &&
            (x.claim === null || (typeof x.claim === "string" && x.claim.length <= 128)) &&
            (x.hzKeyId === null || (typeof x.hzKeyId === "string" && x.hzKeyId.length <= 128)) &&
            (x.hzSeq === null || Number.isSafeInteger(x.hzSeq)) &&
            typeof x.acceptedAt === "string" && x.acceptedAt.length > 0 && x.acceptedAt.length <= 40)
          ? b.acceptances as MirrorAcceptance[] : null;
        if (!acceptances) return json({ error: "bad_request", hint: "acceptances: echo each mirror_pending acceptance in seqs order" }, 400);
        if (!seqs || typeof b.reason !== "string" || !b.reason.trim() || b.reason.length > 240) return json({ error: "bad_request", hint: "seqs: 1-2000 receipt numbers; reason: 1-240 characters" }, 400);
        const updated = await store.mirrorRequeue(acceptances, b.reason.trim(), now);
        console.log({ event: "accept_mirror_requeued", files: seqs.length, updated, reason: b.reason.trim() });
        return json({ ok: true, updated });
      }
      if (!seqs || typeof b.mirror_sha !== "string" || !/^[0-9a-f]{40}$/.test(b.mirror_sha)) return json({ error: "bad_request", hint: "seqs: 1-2000 receipt numbers; mirror_sha: 40 hex" }, 400);
      const updated = await store.mirrored(seqs, b.mirror_sha, now);
      const lag = b.lagSeconds && typeof b.lagSeconds === "object" ? b.lagSeconds as Record<string, unknown> : null;
      console.log({ event: "accept_mirrored", files: seqs.length, updated, sha: b.mirror_sha, already: b.already === true,
        lag: lag ? { min: Number(lag.min), median: Number(lag.median), max: Number(lag.max), n: Number(lag.n) } : null });
      return json({ ok: true, updated });
    }
    case "pr_ledger_put": {
      // the PR ledger bridge (lib/acceptshadow.ts prLedgerPut): per path the earliest pull request that may still land it, pushed from where
      // the writer Postgres is reachable, with the lanes' OIDC identity (checked above); only while the accept is on
      const a = await acceptEnv(), sh = a?.acceptShadowEnv();
      if (!sh) {
        // (Codex + Neon review of c12 9c9cae7, P1: with the accept off, an invalidate got the 404 accept_shadow_disabled
        // without touching the ledger, and a sender took it for an acknowledgement: the ledger stayed as it was, and a
        // seed of before it still on the wire could land once the accept was on again. Now an invalidate, and the probe
        // that reads the epoch it must see exceeded, are honored whatever the switches, on the D1 binding alone
        // (acceptHoldsEnv): the 200 answer shows the new epoch (seeded false), the only acknowledgement a sender takes
        // (r18: a 404 never is). A chunk, or any bad body, is still the 404: nothing lands while the accept is off.
        // Without the binding there is no ledger: the 404, unacknowledged)
        const h = a?.acceptHoldsEnv() ?? null;
        const offPut = h ? parsePrLedgerPut(b, now, text) : null;
        if (!h || !offPut || offPut.chunk !== null) return json({ error: "accept_shadow_disabled" }, 404);
        await store.init();   // (main_sync, for mainSha)
        const r = await prLedgerPut(h.db, offPut, now);
        if ("error" in r) return json(r, 409);
        console.log({ event: "pr_ledger_put_off", invalidate: offPut.invalidate, epoch: r.epoch, seeded: r.seeded });
        return json({ ok: true, ...r });
      }
      const put = parsePrLedgerPut(b, now, text);   // (text: the exact spelling of "contract", contract 12)
      if (!put) return json({ error: "bad_request", hint: `contract 12 (lib/acceptshadow.ts PR_LEDGER_CONTRACT): {probe: true} alone, {invalidate: true, reason: ^[a-z][a-z0-9-]{0,39}$, contract: 12} alone, or {gen, part, parts, seed, base_gen, final, through_at, from_at, rows, epoch, contract: 12} and no other field: contract the integer 12 (written 12), epoch the answer's epoch (an integer >= 0), gen 1..2^53-1, 0 <= part < parts, final == (part == parts - 1), base_gen an integer >= 0 on every chunk (a seed's: the doneGen it replaces), through_at ISO (not 5 min ahead of now) on the final chunk and null on any other, from_at ISO on a seed's final chunk (not after its through_at) and null on any other; rows: 0-${PR_LEDGER_MAX_ROWS} of exactly {path, filing_at: ISO or null, pr: integer > 0 or null (both null or both set), merged: boolean (true only with a filing), blob: 40 lowercase hex or null (set only when merged)}, each path once` }, 400);
      await store.init();   // (main_sync, for mainSha)
      // (mainSha: the site's main while usable, contract 9's 30 min, whatever the door's own window)
      const r = await prLedgerPut(sh.db, put, now);
      // (409: stale_epoch, stale_gen, seed_required, gen_in_flight, base_gen or out_of_order: nothing written)
      if ("error" in r) return json(r, 409);
      return json({ ok: true, ...r });
    }
    case "recheck": {
      // a runner's re-check of files the checking server accepted (lib/acceptshadow.ts acceptRecheck): a mismatch sets
      // the kill switch (D1 sub_meta 'accept_kill') and raises the ALERT; never a credit
      const sh = (await acceptEnv())?.acceptShadowEnv();
      if (!sh) return json({ error: "accept_shadow_disabled" }, 404);
      const items = Array.isArray(b.results) && b.results.length >= 1 && b.results.length <= 200
        && b.results.every((x: unknown) => x && typeof x === "object" && Number.isSafeInteger((x as { seq?: unknown }).seq) && (x as { seq: number }).seq > 0
          && typeof (x as { match?: unknown }).match === "boolean")
        ? (b.results as { seq: number; match: boolean; detail?: unknown }[]).map((x) => ({ seq: x.seq, match: x.match, detail: typeof x.detail === "string" ? x.detail : "" })) : null;
      if (!items) return json({ error: "bad_request", hint: "results: 1-200 of {seq, match: boolean, detail?}" }, 400);
      await store.init();
      const r = await acceptRecheck(sh.db, items, now);
      const bad = items.filter((x) => !x.match);
      if (bad.length) console.error(`ALERT accept kill switch set: runner re-check mismatch on receipt(s) ${bad.map((x) => x.seq).join(", ")} (D1 sub_meta 'accept_kill'; no accept write or mirror until an operator removes it)`);
      return json({ ok: true, killed: r.killed, results: r.results });
    }
    case "path_reserve": {
      // (the final reservation of each path a publisher is about to push: lib/acceptshadow.ts PATH_RESERVE_*)
      const body = parsePathReserve(b);
      if (!body) return json({ error: "bad_request", hint: "holder: 1-120 [A-Za-z0-9:#@+,._-]; items: 1-200 distinct {path, seq?}; ttl: 300-3600" }, 400);
      const a = await acceptEnv();
      const h = a?.acceptHoldsEnv() ?? null;
      const allOk = () => Object.fromEntries(body.items.map((it) => [it.path, { ok: true }]));
      // (no submissions binding: no receipt can be credited at acceptance; nothing to reserve against)
      if (!h) return json({ ok: true, required: false, reserved: false, results: allOk() });
      await store.init();
      const required = h.credit || h.kill || (await acceptUnmirroredExist(h.db));
      // (every accept switch off and no credited row unmirrored: nothing written, as before; the shadow records leases, so
      // its rows show the receipts a live credit would have refused 'path_reserved')
      if (!required && !a?.acceptShadowEnv()) return json({ ok: true, required: false, reserved: false, results: allOk() });
      const r = await pathReserve(h.db, body, now);
      const lost = Object.entries(r.results).filter(([, v]) => !v.ok);
      if (lost.length) console.log({ event: "path_reserve_held", holder: body.holder, lost: lost.slice(0, 20) });
      return json({ ok: true, required, reserved: true, until: r.until, results: r.results });
    }
    case "accept_summary": {
      // the shadow's accuracy (read only): agreement with the real outcomes, of would_credit and of would_credit_sans_ledger
      // (sansLedger: the PR ledger's reasons left out), disagreements by reason, the mirror's lag
      const sh = (await acceptEnv())?.acceptShadowEnv();
      if (!sh) return json({ error: "accept_shadow_disabled" }, 404);
      await store.init();
      // (days: the window of rows read, 1-90, default 7: never all history)
      const days = b.days === undefined ? 7 : Number(b.days);
      if (!Number.isSafeInteger(days) || days < 1 || days > 90) return json({ error: "bad_request", hint: "days: 1-90" }, 400);
      return json({ ok: true, kill: sh.kill ? "OMA_ACCEPT_KILL" : await acceptKillRecord(sh.db), ...(await acceptSummary(sh.db, now, days * 86_400_000)) });
    }
    case "accept_red_alert_drill": {
      // (the RED ALERT path tested in shadow: one forced alert, nothing credited, nothing else written)
      const sh = (await acceptEnv())?.acceptShadowEnv();
      if (!sh) return json({ error: "accept_shadow_disabled" }, 404);
      if (!Number.isSafeInteger(b.seq) || (b.seq as number) < 1) return json({ error: "bad_request", hint: "seq: a receipt's seq" }, 400);
      await store.init();
      return json({ ok: true, ...(await acceptRedAlertDrill(sh.db, b.seq as number, now)) });
    }
    default:
      return json({ error: "bad_request", hint: "action: claim | renew | report | credit | owed | release | blockers | main_state | main_sync | main_invalidate | purge_candidates | purge_confirm | accept | mirrored | mirror_requeue | mirror_pending | pr_ledger_put | recheck | accept_summary | accept_red_alert_drill | path_reserve" }, 400);
  }
}
export const GET = guarded(get);
export const POST = guarded(post);
