/**
 * The accept lane's admission, decided by the SITE (Julian's decision, 19 Dec 2026): for an accept sent with a lane key
 * (lib/acceptlane.ts, tools/accept_lane.py: no git clone on hz1), the site computes `admit` and `envOnMain` itself, from
 * data it trusts, and ignores whatever admit or envOnMain the lane sends. The lane key is the weakest credential on the
 * path: a lane that could assert admit "ok" could admit anything that has a valid receipt. The GitHub lanes' accepts
 * (OIDC) are unchanged: they still send the admit of tools/site_batch.sh accept_admit, run on their own clone.
 *
 * The data, all the site's own:
 *  - the receipt, signed by hz1 (lib/hzreceipt.ts, verified here with the accept's pinned keys): its env_commit
 *  - main_sync: the commit of main the index describes (the index commit), and main_files: the index's files
 *  - main_sync_hist (lib/submitstore.ts, migration 0010): every commit the index published (the newest MAIN_HIST_KEEP),
 *    when it was first published, and the facts of its tree the GitHub lanes' sync sent (tools/main_sync.py facts,
 *    lib/mainindex.ts MainFacts): the land audit stop, the proof rules' blobs, the review flags. Emptied whenever main
 *    may have been rewritten or rolled back (a full load's first chunk, an invalidation: lib/submitstore.ts mainSync,
 *    mainInvalidate; review r7 P2), so every row is a commit of the published commit's own line: a commit a rewrite
 *    dropped is never taken for an ancestor
 *
 * envOnMain: the receipt's signed env_commit is the index commit, or a commit main_sync_hist recorded no later than the
 * index commit (main only moves forward, so a commit the index published before is an ancestor of it) and no longer ago
 * than ACCEPT_ENV_WINDOW_MS. Then the file carries envOnMain {env: env_commit, main: the index commit}, and admitAt, the
 * index commit the admission was decided at (whatever the outcome; null when none), in place of whatever the lane sent:
 * the accept's own statement requires main_sync to hold EXACTLY that commit in its transaction (lib/acceptshadow.ts
 * env_commit_unknown and admit_stale; review r7 P2: never env_commit itself instead, whose facts were not the ones
 * checked): an index that moved meanwhile refuses it, never credits it. Unknown or too old: deferred.
 * replaces (the pre-state, lib/acceptshadow.ts pre_state_unknown/pre_state_changed): the site's too, the path's blob on
 * the index commit (null: a new file), whatever the lane sent; none when there is no index commit.
 *
 * admit: the landing rules tools/site_batch.sh accept_admit applies (the rules plan() applies before a landing), each
 * ported where the site can evaluate it from its own data, against the index commit, in accept_admit's order. A code:
 *   ok                    admitted
 *   receipt_refused       DEFERRED  the receipt does not verify here (the accept refuses it on its own reason too)
 *   no_env_commit                   the receipt has no env_commit
 *   index_unknown         DEFERRED  no index commit (none published, a sync in progress, the index invalidated)
 *   already_on_main                 the path is on the index commit (main_files), checked first for EVERY path, as
 *                                   tools/site_batch.sh rejects before any landing rule ("already on main": a statement
 *                                   or reduction in any version, a proof with this very blob; review r7 P1)
 *   headers_unverifiable  DEFERRED  (proofs/, a replacement: the path is on the index commit with another blob) the
 *                                   header rule (a replacement keeps every "-- Credit:" and "-- Source:" line of main's
 *                                   file: tools/prooflen.py --check-headers) needs main's file content, which the site
 *                                   does not hold (main_files keeps blob ids only). NOT PORTED: a replacement is never
 *                                   admitted from the lane; it goes back to the queue and the GitHub lanes land it under
 *                                   plan()'s check
 *   land_stop                       the land audit's stop (.github/land-audit-stop) is on the index commit
 *   land_stop_unknown     DEFERRED  the index commit's land-stop fact was not sent (or not read) by the sync, or the
 *                                   commit has no main_sync_hist row yet (published before migration 0010)
 *   env_unknown           DEFERRED  env_commit is not the index commit, nor recorded in main_sync_hist no later than it
 *                                   within the window
 *   proof_rules_changed             (proofs/) tools/lint.py or tools/large_proofs.txt differ between env_commit and the
 *                                   index commit (their blobs, as main_sync_hist recorded them)
 *   rules_unknown         DEFERRED  (proofs/) either commit's rule blobs were not recorded
 *   flagged_in_review               (proofs/, a new proof) its statement id is flagged in review on the index commit
 *   flags_unknown         DEFERRED  (proofs/, a new proof) the index commit's review flags were not recorded
 * Deferred and refused alike: the file is not credited at acceptance; the accept never marks or rejects anything, and the
 * lane gives a file not credited back to the queue (report "defer", no mark: tools/accept_lane.py), so it is claimed
 * again (by the lane or the GitHub lanes) and decided then. A code other than ok is recorded with the row's refuse
 * reasons as "not_admitted" and "admit:<code>" (lib/acceptshadow.ts), and counted per code by acceptSummary.
 * The prerequisites' blobs, the index's freshness and every other refuse reason stay the accept's own (ACCEPT_UPSERT).
 *
 * Types only are imported, so node --test runs it.
 */
import type { D1Like } from "@/lib/submitstore";
import type { AcceptFile } from "@/lib/acceptshadow";
import type { ReceiptCheck, ReceiptExpect } from "@/lib/hzreceipt";

/** env_commit's oldest first publish taken (the lane's checks take minutes; a later claim checks again at a new commit). */
export const ACCEPT_ENV_WINDOW_MS = 6 * 3600_000;
/** The codes that mean "cannot be decided now" (DEFERRED above), as opposed to a check that fails. */
export const ADMIT_DEFERRED = ["receipt_refused", "index_unknown", "land_stop_unknown", "env_unknown", "rules_unknown", "headers_unverifiable", "flags_unknown"] as const;
export type AdmitCode = "ok" | "no_env_commit" | "already_on_main" | "land_stop" | "proof_rules_changed" | "flagged_in_review" | (typeof ADMIT_DEFERRED)[number];

const HEX40 = /^[0-9a-f]{40}$/;
type HistRow = { commit_sha: string; first_at: string; land_stop: number | null; rules: string | null; flagged: string | null };
type Verify = (receipt: unknown, expect: ReceiptExpect, now: Date) => Promise<ReceiptCheck>;
export type LaneAdmission = { files: AcceptFile[]; codes: Record<string, number>; main: string | null };

/**
 * Each lane file with the site's admit and envOnMain in place of the lane's (whatever it sent): read in ONE D1 batch (the
 * index record, the history rows of the index commit and of every env_commit, the files' paths in the index). A read
 * that fails: every file index_unknown (deferred).
 */
export async function laneAdmit(db: D1Like, files: AcceptFile[], now: Date, verify: Verify, windowMs = ACCEPT_ENV_WINDOW_MS, claim: string | null = null): Promise<LaneAdmission> {
  const envs = new Map<number, string | null>(), blobs = new Map<number, string | null>(), refused = new Set<number>();
  for (const f of files) {
    const rc = await verify(f.receipt, { seq: f.seq, path: f.path, sha256: f.sha256, claim, gitBlob: f.gitBlob }, now);
    if (!rc.ok) { refused.add(f.seq); envs.set(f.seq, null); continue; }
    const e = rc.record.env_commit, b = rc.record.git_blob;
    envs.set(f.seq, typeof e === "string" && HEX40.test(e) ? e : null);
    blobs.set(f.seq, typeof b === "string" && HEX40.test(b) ? b : null);
  }
  let main: string | null = null;
  // (onMain: each file's path on the index commit, with its blob there)
  const hist = new Map<string, HistRow>(), onMain = new Map<string, string>();
  try {
    const want = [...new Set([...envs.values()].filter((x): x is string => !!x))];
    const res = (await db.batch([
      db.prepare("SELECT commit_sha, pending FROM main_sync WHERE k = 1"),
      // (the index commit's row and every env_commit's, by primary key)
      db.prepare(`SELECT commit_sha, first_at, land_stop, rules, flagged FROM main_sync_hist
         WHERE commit_sha IN (SELECT value FROM json_each(?1)) OR commit_sha = (SELECT commit_sha FROM main_sync WHERE k = 1)`).bind(JSON.stringify(want)),
      db.prepare(`SELECT path, blob FROM main_files WHERE path IN (SELECT value FROM json_each(?1))
         AND load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)`).bind(JSON.stringify(files.map((f) => f.path))),
    ])) as { results?: Record<string, unknown>[] }[];
    const m = res[0]?.results?.[0] as { commit_sha?: string; pending?: string | null } | undefined;
    if (m && typeof m.commit_sha === "string" && HEX40.test(m.commit_sha) && !m.pending) main = m.commit_sha;
    for (const r of (res[1]?.results ?? []) as HistRow[]) hist.set(r.commit_sha, r);
    for (const r of (res[2]?.results ?? []) as { path: string; blob: string }[]) onMain.set(r.path, r.blob);
  } catch { main = null; }
  const mh = main ? hist.get(main) : undefined;
  const codes: Record<string, number> = {};
  const out = files.map((f) => {
    const env = envs.get(f.seq) ?? null;
    const eh = env ? hist.get(env) : undefined;
    // (envOnMain decided on its own, whatever the admit code: the accept's env_commit_unknown then says only that)
    const envOk = !!env && !!main && (env === main ||
      (!!eh && !!mh && Date.parse(eh.first_at) <= Date.parse(mh.first_at) && Date.parse(eh.first_at) >= now.getTime() - windowMs));
    const code = ((): AdmitCode => {
      if (refused.has(f.seq)) return "receipt_refused";
      if (!env) return "no_env_commit";
      if (!main) return "index_unknown";
      // on main already, checked first for every path (tools/site_batch.sh rejects it before any landing rule): a
      // statement or a reduction in any version, a proof with this very blob; a proof with another blob is a
      // replacement, whose header rule the site cannot check
      const mb = onMain.get(f.path);
      if (mb !== undefined) return !f.path.startsWith("proofs/") || mb === (blobs.get(f.seq) ?? null) ? "already_on_main" : "headers_unverifiable";
      // (no history row for the index commit yet, as right after migration 0010: its facts unknown too)
      if (!mh || mh.land_stop === null || mh.land_stop === undefined) return "land_stop_unknown";
      if (Number(mh.land_stop) !== 0) return "land_stop";
      if (!envOk) return "env_unknown";
      if (!f.path.startsWith("proofs/")) return "ok";
      if (env !== main) {
        if (!eh?.rules || !mh.rules) return "rules_unknown";
        if (eh.rules !== mh.rules) return "proof_rules_changed";
      }
      let flagged: unknown = null;
      try { flagged = mh.flagged === null ? null : JSON.parse(mh.flagged); } catch { flagged = null; }
      if (!Array.isArray(flagged)) return "flags_unknown";
      return flagged.includes(f.path.slice("proofs/".length, -".lean".length)) ? "flagged_in_review" : "ok";
    })();
    codes[code] = (codes[code] ?? 0) + 1;
    // (the lane's own admit, envOnMain, admitAt and replacesBlob are dropped here, whatever they were; admitAt: the
    // commit decided at, exactly; replaces: the path's blob there)
    return {
      ...f, admit: code, envOnMain: envOk && env && main ? { env, main } : null, admitAt: main,
      replaces: main ? { declared: true, blob: onMain.get(f.path) ?? null } : { declared: false, blob: null },
    };
  });
  return { files: out, codes, main };
}
