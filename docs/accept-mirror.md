# Accept mirror (tools/accept_mirror.sh)

Status: OFF by default (`SITE_ACCEPT_MIRROR` unset or not `1`). Go-live order: `docs/accept-live-runbook.md` (on `claude/accept-live-r1`).

With credit at hz1 acceptance, the site credits a file once the checking server accepts it with a signed receipt. The
file then waits in the site's queue as state `accepted`, `mirror_state = 'pending'`. The mirror puts these files on main
in a few large commits, up to `ACCEPT_MIRROR_MAX` (2000) files each, instead of one push per claim. It reports each file
back with the queue's `mirrored` action (the site then sets `mirror_state = 'done'`).

Mirroring never changes credit or points and never rewrites the receipt chain. It copies bytes the site has already
decided on and reports where they are.

## Already-proved requeue and credit

An exact-parent recheck hit is never landed. The mirror calls `mirror_requeue` with
`already_proved:<detail>`; the site returns the matching acceptance to state `queued`, clears its
pending mirror state and accept reservation, restores one attempt (minimum zero), and stores the
queue reason `already proved: <detail>`. A live-lane skip mark sends it to the normal GitHub lanes
instead of immediately repeating the same acceptance.

The report echoes the acceptance identity from `mirror_pending` (claim, signed hz1 key/counter and
acceptance time). All comparisons and writes share one D1 transaction. A duplicate report, a report
for an older acceptance of the same seq, or a report after a completed mirror changes nothing.
The reason and identity are saved in `$BC/mirror.already-proved.jsonl`. Reports use `queue_api`'s three
attempts with 5/10-second backoff. Failure keeps the row out of the landing, resets the cursor and
exits 5; the next pass retries the saved report for that exact identity, even if main changed again.
A newer acceptance must receive its own recheck. A successful report removes the row from mirror pending.

**Credit on this main stays governed by acceptance, not mirroring.** `acceptCreditStmts` sets
`credit = 'owed'` and `landed_at` at acceptance, before bytes land. There is no automatic revocation
policy (`lib/acceptshadow.ts` explicitly forbids one). Requeue preserves `credit`, `credit_due`,
`landed_at`, `landed_sha`, the credit audit (`sub_accept_double`) and any points already granted.
The existing `owed()` and `credit()` state gates select only `accepted`/`landed`, and the verdict gate
refuses queued rows: after requeue an unpaid credit label remains stored but is no longer swept or
finalized while queued. Already-granted credit is not clawed back; credit already in flight may have
been granted before the transition. Any later claim/landing follows main's existing behavior.
The other team must decide whether a different policy is wanted; this port adds none of the
credit-final-at-mirror changes.

## Known issues

From the ON-fix r2 reviews (fresh Codex LGTM, Neon LGTM; no content, wrong-skip or OFF P1):
- (liveness, Codex) the merger-cadence hold's start time is per LIVE, so a main that keeps moving can prolong it.
  Fix: persist the first cadence-only hold time across LIVE changes and passes, and expire it after a bounded
  interval; lost-push recovery stays fail-closed.
- (P2, Codex) `credit_owed` in the summary (lib/submitstore.ts ~2978) still counts requeued/rejected rows whose
  preserved `credit='owed'` label `owed()` excludes; separate those labels from the payable backlog.

## Go-live preconditions

The mirror now binds `acceptance.hzSeq` to the signed record counter and `acceptance.hzKeyId` to its key.
The site queue seq may differ (for example, site `88023`, hz1 `1712`): the signed `client_batch_id` must
belong to the persisted acceptance claim, using `lib/hzreceipt.ts`'s batch naming rules. The existing
same-counter form remains supported. New proofs pass the site's `flagged_on LIVE` gate against both
`content/open_review.json` and `content/community_review.json`; flagged or unreadable review data holds
them pending. The signed `expires` is checked during planning and again after all waits and the site
kill-switch check, immediately before each push. Expired/malformed expiry requeues with `receipt expired`;
any surviving rows receive a rebuilt commit. Completed landings are recovered before these decisions.

Before enabling credit or the mirror:

- Deploy `laneAdmit` and the r7 `main_sync_hist` resets.
- Verify there are **0 pre-laneAdmit `mirror_pending` rows**; deploying admission does not revalidate old accepts.
- Never roll the Worker back to a pre-laneAdmit site while credit/lane keys are enabled.
- Keep `main` protected. For any force-push, rewrite or rollback, set `OMA_ACCEPT_KILL=1`, reconcile pending rows
  whose signed `env_commit` left main, and only then re-enable acceptance/mirroring. History resets alone do not
  reconcile already accepted rows.

## Queue actions (app/api/queue; batch-pr.yml's OIDC token on main, like every lane action)

Implemented in `app/api/queue/route.ts` (`lib/submitstore.ts` `mirrorPending`, `mirrored`, `mirrorRequeue`). All three actions answer only
while `OMA_ACCEPT_CREDIT` is `1` and the kill switch is off.

`mirror_pending {limit, after?}` (read only) returns:

```json
{"ok": true, "more": false,
 "files": [{"seq": 1, "path": "proofs/x.lean", "sha256": "<hex64>", "gitBlob": "<hex40>", "content": "<the file>",
            "acceptedAt": "2026-12-18T20:00:00.000Z", "envCommit": "<hex40 or null>",
            "acceptance": {"seq": 1, "claim": "<claim or null>", "hzKeyId": "<key or null>", "hzSeq": 12,
                           "acceptedAt": "2026-12-18T20:00:00.000Z"},
            "receipt": {"record": "<canonical JSON string>", "sig": "<base64>", "key_id": "<id>"}}]}
```

- Rows are accepted receipts with `mirror_state = 'pending'`, in ascending `seq` order, with `seq > after`.
- The site returns at most `limit` rows (`limit` is capped at 2000; default 200) and stays within its own byte cap.
  `more: true` means more rows remain. A row whose body cannot be served yet ends the page there (`more: true`), so a
  page can be empty while `more` is true; the tool then stops this round and the next run tries again.
- `envCommit` is the receipt's environment commit; the tool takes the one inside the signed record first.
- `content` is served the same way as a claim's `content`, from the files' bucket.
- `git_blob` is accepted as a synonym of `gitBlob`.

`mirrored {seqs, mirror_sha, already?, lagSeconds}` returns `{ok, updated}`. It records that the bytes of those
receipts are on main in `mirror_sha` (40 hex) and sets `mirror_state = 'done'` and `mirror_at`. `seqs` holds 1 to 2000
receipt numbers, so `ACCEPT_MIRROR_MAX` is capped at 2000. It is idempotent (only rows still `pending` in state
`accepted` change; `updated` counts them) and never credits.

- `already: true` means the files were on main before the mirror ran. `mirror_sha` is then main's tip at the time it
  looked.
- `lagSeconds` is `{min, median, max, n}`: the time in seconds from `accepted_at` until the file was on main.

`mirror_requeue {seqs, acceptances, reason}` returns `{ok, updated}`. Echo each `acceptance` object
in `seqs` order (1–2000 rows); do not reconstruct identities from current rows. `reason` is a nonempty
string of at most 240 characters. Legacy nullable identity fields are compared exactly too.
Only matching `accepted`/`pending` rows change. Authentication is identical to `mirrored`:
`batch-pr.yml` OIDC is allowed; an accept-lane bearer key alone cannot call either action.

**Kill switch.** The site refuses all three actions with HTTP 409:

- `accept_killed` when `OMA_ACCEPT_KILL` is `1` or the D1 kill row (`sub_meta 'accept_kill'`, set by a re-check
  mismatch) is present;
- `accept_credit_off` when `OMA_ACCEPT_CREDIT` (or `OMA_ACCEPT_SHADOW`) is not `1`.

The tool also treats HTTP 403 or 423 with any of these errors as a refusal (for older or future sites):

- `accept_killed`
- `accept_off`
- `accept_credit_off`
- `accept_disabled`
- `mirror_disabled`
- `mirror_off`

HTTP 404 (a site without the actions) counts as a refusal too. The tool then stops at once, pushes nothing and exits 0.
It asks `mirror_pending` again right before every push, so a switch thrown during a run also stops it.

## What one round does

0. **Before anything.** With `SITE_ACCEPT_MIRROR=1`, the pinned keys are mandatory. Without `ACCEPT_MIRROR_KEYS`, or
   with no usable key in it, the tool exits 1 before any call to the site or GitHub (and the job's first step fails).
   - A key is taken only when its id is the first 16 hex characters of the sha256 of the raw key.
   - A test key id (`hz1-test*`, or any id containing `test`) is never taken. There is no switch for test keys.
1. **Read.** It reads pages of `ACCEPT_MIRROR_PAGE` (200) rows after a cursor, up to `ACCEPT_MIRROR_MAX` rows
   (2000 at most, the most `mirrored` takes) and `ACCEPT_MIRROR_MB` (64) MB of content. A first row over the byte cap is
   taken alone.
   - The cursor (`$BC/mirror.cursor`, kept for the whole job) moves past every row read, stuck ones included, so rows
     that stay pending (mismatches, conflicts) never starve the later ones. It goes back to 0 at the end of the queue,
     so stuck rows are looked at again once per pass. A run goes back to 0 at most once, and only when it started past
     the first row, so rows stuck at the head of the queue are read once a run, not every other round.
   - The cursor is saved only once the round is done. A round that the run's deadline (`ACCEPT_MIRROR_DEADLINE`)
     stops before its push (the deadline itself, a push gap that runs past it, or less than 60 s left for the site's
   check before the push) ends the run and keeps the cursor,
     so the next pass reads those rows again; so does a round that fails or is stopped.
   - The byte cap reached at the first row of a later page takes nothing of that page and keeps the cursor past the
     rows read (it never goes back to 0 there).
   - An empty page with `more: true` (a row the site cannot serve yet) ends the round and keeps the cursor.
2. **Check.** It checks every row against the bytes served. The receipt record's counter must match
   `acceptance.hzSeq`, with the key and claim binding above; `path`, `verdict == "accepted"`,
   `sha256` and `git_blob` must match. The row's own `sha256` and `gitBlob` must match too. The Ed25519 signature over
   the record's exact bytes must verify under a pinned key.
   - The Land-audit commit is the record's `snapshot_commit // env_commit` (then the row's `envCommit`). It must be 40
     hex. Otherwise the row is skipped, so no commitless `Land-audit:` line can trip a false land-audit stop.
   - The fields are read with a `\x1f` separator and a closing `END` field: an empty or missing field (a null record,
     an empty path) never shifts the others.
   - Any mismatch is logged and the file stays pending. It is never mirrored.
3. **Compare with main.** It fetches only main's tip and trees into a blob-less clone (`--depth=1 --filter=blob:none`
   on every fetch).
   No checkout is made. The already-proved recheck reads its four rule/data files from the exact parent, and incumbent proof blobs only when a length comparison is needed. The comparison and the commit are made once per commit of
   main: the waits for the merger's turn and the push gap fetch again and reuse them while main has not moved.
   - **Recover completed landings first:** bounded first-parent history, a bot mirror commit's exact
     `Mirrored:` trailer and its changed-to-signed-blob tree entry recover the original landing SHA,
     even after later deletion, replacement, rule edits or expiry. Incomplete history/trees hold any
     proposed requeue inconclusively. This also precedes saved requeue retries.
   - **Check the accepted basis (`basis_on_live`):** before adding a file or reporting previously unconfirmed identical bytes on
     main, the signed record's `env_commit` must be a proven ancestor of fetched main (`LIVE`) according to GitHub compare (see Running). Compare watched trees with
     one `diff-tree -r --no-renames --name-only` per distinct env and LIVE, using NUL-separated paths,
     with `GIT_NO_LAZY_FETCH=1`, then match each row's paths in Bash:
     - the root's `content/proposals/<root>.json` and `content/physics/problems/<root>.json`;
     - the whole filename-derived statement/reduction prerequisite chain to the root (at most 32 hops), **union**
       the signed record's `prereqs`: hz1's array of `{path, blob, module}` objects (module is ignored), or the
       site's `{path: blob}` map. Each path must be a safe relative `statements/` or `reductions/` `.lean` path,
       following the site's `PRE_RE` directory rules (up to eight nested directories, no `..` anywhere); each blob
       must be 40 lowercase hex characters. Valid paths are deduplicated, including extra/transitive imports and
       colliding module spellings. Missing/null prerequisites, malformed objects/blobs, string arrays, absolute
       paths and other file kinds hold the row. An empty array or map cannot remove the structural chain;
     - changed statement/reduction paths whose module matches a watched prerequisite, including colliders added
       after acceptance. Use `check.sh`'s filename mapping (non-ASCII-alphanumeric characters become `_`, with
       `OMAStatements.S_` or `OMAReductions.R_`). Normalization is per Unicode character, even under `LC_ALL=C`:
       `demo—id.R1.lean`, `demo-id.R1.lean` and `demo_id.R1.lean` name the same module. Like the checker, only
       top-level library files supply these modules. These matches come from the same per-env diff,
       without reading any additional trees or blobs;
     - `tools/lint.py`, `tools/landing_recheck.py`, `tools/prooflen.py` and `data/twins.json` for every file kind, and `tools/large_proofs.txt` for proofs;
     - `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, `data/placeholders.json`;
     - `tools/check.sh`, `tools/oma_guard.lean`, `tools/oma_audit.lean`, `tools/oma_stage.lean`,
       `tools/step-disproofs-enabled`, and `tools/proof_checkout.py`.
     Additions, removals and mode changes count. Empty catalogue output, empty/self/cyclic or overlong prerequisite
     chains, and helper/tree-read errors hold inconclusively. No checker or catalogue blob is fetched/read.
     The check runs again after main moves. A confirmed completed push is reported without rechecking later rules.
   - **Changed basis:** after proving env→LIVE ancestry and ruling out an earlier landing, a watched tree
     difference calls `mirror_requeue` with `basis changed: <path>` (the first changed watched path).
     The exact acceptance and reason are persisted for retry, releasing the path reservation on success.
     The `basis_changed` diagnostic in `$BC/mirror.skip` never prevents retrying that report or checking a
     newer acceptance. Unknown ancestry/landing history and unconfirmed identical bytes stay pending;
     a known completed landing is never requeued.
   - **Already-proved recheck:** before each new landing plan, stage `tools/lint.py`,
     `tools/landing_recheck.py`, `tools/prooflen.py` and the existing `data/twins.json` from the exact
     `LIVE` parent. Reuse lint's twin and reduction/step ancestry rules and prooflen's 5% plus
     20-character shortening rule. Exact-path tree queries identify incumbents; only length checks
     fetch incumbent bytes. Missing/unreadable inputs hold. Identical already-present bytes keep
     the existing recovery/report path; shorter replacements keep the existing conflict policy.
     A changed LIVE rebuilds the plan and reruns the check. Hits use the identity-bound requeue above.
   - **Batch additions:** compare every candidate's watched paths/modules with the **whole batch's additions**,
     including when the candidate's own bytes are already on main. Hold affected dependents and rebuild the
     add/report lists before writing the commit. For example, a proof of `demo-id` cannot land or be reported
     alongside a new `statements/demo_id.lean`. These provisional batch holds are retryable, not skip-listed;
     if the collider lands, the next pass checks its actual env→LIVE change.
   - **Inconclusive basis:** non-ancestry, missing/unfetchable commits, compare API failures, an unproved env,
     Git errors, malformed prerequisites, fetch timeouts, truncated fetches and exhausted budgets all hold the
     row as `basis_unchecked` for this pass. **Holds never expire into skips**, regardless of age or repetition.
     Full-cap compare failures (`$BC/mirror.compare-failed`) and full tree-fetch failures (`$BC/mirror.basis-failed`)
     only lower scheduling priority within this job; they never make a row ineligible. The workflow does not
     restore/save these files or hold state across jobs.
     Keep `$BC`/workspace across passes for the cursor, compare results, job-local scheduling/skip state and successfully fetched
     env trees; start a new job with a fresh `$BC` and use only one mirror writer per workspace.
     Each enabled run emits one summary line, including runs with no holds:
     `accept-mirror: held_over_24h=<count> oldest_held_h=<hours>`. It covers distinct basis-held rows observed
     in that run, deduplicated across rounds and retries; a later successful basis check removes the hold.
     Ages come from the row's `acceptedAt`, not first observation. The count uses ages strictly over 24 hours;
     oldest age is rounded down to whole hours (0 with no known age). Invalid/missing/future dates contribute
     no age. LtS can alert on these metrics without changing retry eligibility.
   - **Same blob already on main:** reported with `already: true`, and no commit is made for it.
   - **Other bytes on main:** this is a `mirror_conflict`. The tool logs it, adds a warning annotation with provenance when available (usually unknown in a depth-1 workspace), and leaves the file pending. It is not looked at again in this job (`$BC/mirror.skip`). The
     other files still go ahead. Looking up that commit shares one budget for the whole run, `ACCEPT_MIRROR_ORIGIN_S`
     (120 s; each look at most 60 s, never past the deadline); once it is spent, the conflicts left are still noted and
     warned about, with "not looked up".
   - **Main's bytes came from a merged pull request** (for example a shorter proof accepted over a PR-merged one): a
     `mirror_conflict_pr_merged`, with the pull request's number. The site's path barrier should have refused that
     accept. That barrier (merged PRs stay a path barrier until main_sync passes the merge) is live P1-2 of the
     shadow-accept review, fixed site-side on `claude/shadow-accept-r2`. Until then, these rows need the site's
     decision; the mirror never retries them in the job.
   - **Two pending receipts for one path with different bytes:** only the lower `seq` is mirrored.
4. **Commit.** It builds one commit on main as fetched, using a temporary index (read-tree, update-index,
   `write-tree --missing-ok`, every step with `GIT_NO_LAZY_FETCH=1`, as `tools/batch_lib.sh`). Without `--missing-ok`,
   write-tree fetched each of main's ~156k existing blobs one at a time. The commit has:
   - the subject `[site] <n> files (claim m<time><rand>)`;
   - the github-actions[bot] identity;
   - one `Mirrored: <seq> <path> <sha256>` line per file;
   - one `Land-audit: leanfast <path> <commit>` line per file, so `tools/land_audit.py` audits the file, because no
     stock check ran.

   The commit has no `Receipt:` line. Because of that, `site_commits` (which requires `claim c<digits>`) and
   `tools/site_split.sh` never treat it as a landing to credit.
5. **Push.** The push follows the same etiquette as the landings, using the `tools/batch_lib.sh` helpers:
   - the merger's turn: `merger_yield_for` first, then `merger_push_ok` again after the site's kill-switch check (which
     can take minutes), and the push's timeout from it. Every wait for the merger (both checks) is capped together at
     `SITE_LAND_YIELD_CAP` (600) seconds from the first, or 90 waits; past that it pushes as outside any turn;
   - the push gap (`gap_wait_for`, `BATCH_PUSH_GAP`, `BATCH_PUSH_STAMP`);
   - `--force-with-lease` on main as fetched.

   If main moved or the server failed, it fetches main again, rebuilds the commit and retries with backoff, up to
   `ACCEPT_MIRROR_TRIES` (6) times. A push whose answer was lost counts as done when its SHA is main's tip (`ls-remote`), or the bounded first-parent history contains this mirror's commit and its exact message/trailers, with the receipt blobs still present in both that commit and LIVE. Missing history, a page boundary before the landing, malformed metadata, or blob mismatches hold without another push. The same history detects merger turns beneath site landings. A
   refusal a retry cannot change (a protected branch, a declined push or a missing permission) stops the run. Nothing
   of a round (its files, a lost push) is carried into the next round.
6. **Report.** It sends `mirrored` and logs the mirror lag (min, median and max). If a report fails, the files are on
   main: the tool adds a warning, sets the cursor back to 0, runs no more rounds and exits 5. The next pass finds them
   on main and reports them with `already: true`.

The tool pushes nothing while `.github/publisher-lanes` is `use` on main, or while `.github/land-audit-stop` is on main.
In both cases it exits 3. It reads both right after each fetch of main, and first at the start of each round: while one
is on, it reads no row of the queue, checks no signature and plans nothing. A switch edited on main after the job started (its blob in neither the clone nor the job's
checkout) is fetched once; if that fails, the tool pushes nothing (fail closed).

## Running

- In `batch-pr.yml`, the `lane=mirror` input runs the `accept_mirror` job, only when `SITE_ACCEPT_MIRROR=1`.
- The repository variable `ACCEPT_MIRROR_KEYS` (hz1's production public keys, `{key_id: base64}`) must be set, or the
  job fails at its first step.
- Only the **mirror lane** clones with `--depth 1 --single-branch --branch main --filter=blob:none --no-checkout`,
  capped at 7 minutes with one retry. Every main fetch also specifies `--depth=1 --filter=blob:none` and noop
  negotiation. Other lanes retain their existing clones and history requirements.
- Ancestry uses `GET /repos/{owner}/{repo}/compare/{env}...{LIVE}?per_page=1&page=2`, once per distinct pair in the job.
  The repository is `GITHUB_REPOSITORY` (including when this is a fork), falling back to the GitHub HTTPS origin;
  the API base is `GITHUB_API_URL` or `https://api.github.com`. The job already supplies `github.token` as `GH_TOKEN`.
  Curl reads its authorization header from stdin (`--header @-`), never argv; curlrc, redirects and retries are disabled.
  The response must be one JSON object with a recognized status, a 40-hex merge base and an integer `behind_by`.
  For BASE=env and HEAD=LIVE:

  | Status | Meaning / action |
  | --- | --- |
  | `ahead` | LIVE is ahead of env. Prove ancestry only if merge base equals env and `behind_by == 0`. |
  | `identical` | Prove ancestry only if env equals LIVE, merge base equals env and `behind_by == 0`. |
  | `behind` / `diverged` | Hold. No basis skip, even if their trees differ. |
  | Error / inconsistent response | Hold inconclusively: includes 404, 422, 5xx, rate limits, malformed JSON and timeouts. |

  Live unauthenticated page-2 verification (2026-12-23; two calls on `lefttosolve2/open-math-agents`):
  both main tips came from `git ls-remote`. Comparing
  `11dc9368b821928b1d287eeaf420b73d29994fc9...fbf7b86662b392f9e25f15614b92048089863085`
  returned HTTP 200 (24,172 bytes, 0.754 s):
  `{"status":"ahead","merge_base_commit":{"sha":"11dc9368b821928b1d287eeaf420b73d29994fc9"},"behind_by":0,"ahead_by":24}`.
  The earlier tip compared to itself also returned HTTP 200 (20,088 bytes, 0.776 s), with
  `status:"identical"`, the same merge base, `behind_by:0`, `ahead_by:0`.
  Page 2 omitted `files`; the ahead response still contained one commit (page 2 need not be empty).

  Only proven ancestry **plus a watched-path tree difference** permits `basis_changed` in `mirror.skip`.
  Results (including failures) are cached in `$BC/mirror.compare/<owner>/<repo>/<env>:<LIVE>` across rounds and
  script invocations within the job. A different LIVE is a different cache key; a new job starts fresh. When LIVE moves,
  one comparison of oldLIVE to newLIVE transfers all cached proven env ancestries if it validates
  `ahead`/`identical` with merge base oldLIVE. Watched trees still compare each env against newLIVE.
  Any inconclusive/non-ancestral transition falls back to per-env comparisons within the same budget. An attempt
  is recorded inconclusive before curl so an interrupted process cannot repeat it on restart. Budget deferrals do
  not issue a request or populate the cache. Unproved envs consume no tree-fetch budget.
  HTTP 403/429 stops further uncached API calls for the pass and persists a job-local cooldown in
  `$BC/mirror.api-until`. `Retry-After` (seconds or HTTP date) and `x-ratelimit-reset` are honored using
  the later time; absent usable headers, wait 60 seconds. One line logs the stop. Cached proven envs
  remain proven; remaining unproven envs hold. A later invocation can retry rate-limited pairs after
  that time; ordinary failures retain their existing pair cache.
  There is no deepening or date-based ancestry inference. Recovery and merger cadence share history cached per LIVE.
  Recovery starts with `GET /repos/{owner}/{repo}/commits?sha=LIVE&per_page=100`, then requests the missing
  first parent as `sha` until every pending signed env is covered or the chain reaches a root.
  Each call takes at most 10 pages within the existing API budget; a later call resumes from the cached tail,
  including after a budget stop or API failure. `mirror_history.py` follows explicit first-parent links,
  excluding merged side branches regardless of API list order; `complete` is true only at a root.
  Incomplete history is positive evidence only. An absent lost landing is treated as unlanded only if the
  first-parent chain reaches its attempted parent, or LIVE still equals that parent; otherwise hold. A branch-heavy
  page that truncates early without finding a merger also holds.

  Env trees already present in the workspace are reused with lazy fetch disabled; otherwise fetch only that env:
  `git -c fetch.negotiationAlgorithm=noop fetch --depth=1 --filter=blob:none --no-write-fetch-head origin <env>`.
  Every Git operation, including the switch's lazy
  fetch, inherits one authorization header. Git's own URL matcher compares scopes in config order; an earlier less-specific header
  can remain active until an empty reset. Every matching scope is reset before installing GH_TOKEN, or the
  workspace authorization when GH_TOKEN is unset. With no matching scoped header, the credential uses
  `http.<origin-url>.extraheader`, never the unscoped key. Non-HTTP origins do not undergo HTTP URL matching.
  Credentials use `GIT_CONFIG_COUNT/KEY/VALUE`, never argv. Tests use real Git HTTP requests and `GIT_TRACE_CURL`
  to count Authorization headers, including mixed unscoped/scoped configurations.

  Each new round or changed LIVE gets a fresh network budget of `max(120, 90 + 5 + ACCEPT_MIRROR_ENV_S)` seconds
  (**155 seconds** by default). All compare and bounded-history requests together share 90 seconds, at most 30 seconds per request,
  charged to the same allowance. A full env-tree attempt remains reserved. The run deadline caps every attempt, with 65 seconds reserved
  for the final site check and push. Compare and tree recovery use two tiers, without any acceptance-age cutoff:

  1. Envs without a compare- or tree-failure marker in this job.
  2. Envs with either failure marker in this job.

  Within each tier, process oldest acceptance first. An env shared by multiple valid rows uses their oldest
  acceptance date; equal dates use commit-id order. Missing, invalid, pre-2000 or over a day in the future
  acceptance dates use the current time for scheduling only. The job-local `$BC/mirror.compare-failed` set
  records non-proven comparisons (including `behind`, `diverged`, API errors and timeouts) only after an attempt
  with the full 30-second cap. It carries priority across LIVE changes and passes, clears an env when ancestry
  is proven (including cached proofs), and never skips a row. Budget skips and budget/deadline-shortened attempts
  do not demote an env. The job-local `$BC/mirror.basis-failed` set
  carries failures across passes, clears an env when its tree is fetched or found locally, and is never a
  skip list or cross-job cache. A timeout (exit 124 or 137) counts as a full failure only when its cap is at
  least the configured per-env allowance. A timeout truncated by remaining budget or deadline keeps its
  existing tier; a non-timeout failure counts even on a shorter cap. Deferred envs keep their priority too.
  Each tree fetch gets `ACCEPT_MIRROR_ENV_S` (default **60 seconds**, configurable 1–3600), capped at the
  remaining budget. There is no per-env division or artificial 5-second floor. Cached proven comparisons with locally available trees remain usable after budget exhaustion,
  including the identity case (which also needs a validated API result). Fetches use `timeout -k 5`; a killed env fetch's workspace
  `shallow.lock` is recovered after the fetch exits and before the next `fetch_main`, including after a restart.
  The workspace must be exclusive to this serial mirror, with no concurrent Git writers.

  Changed-path lists are computed once per distinct env/LIVE, never once per row or watched path; immutable tree
  and signed-row watched-path caches survive LIVE retries. Watch-list helpers use Bash path operations and direct
  output capture without per-row/per-hop subprocesses. Invalid budget knob values use their defaults.
- Inside a run, the tool is called every 5 minutes. Exit 3 (a switch) and exit 5 (a failed report) wait the same 5
  minutes as exit 0, so the job never restarts (and clones) in a tight loop.
- When that variable is 1, the loop's shard 0 starts the job. After that, each run starts its own next run.
- History audit of the mirror call path:
  - `basis_scan`'s `rev-list --first-parent` and per-env `merge-base --is-ancestor`, graph counts, committer-date
    reads, shallow-window fetches and boundary continuation: removed; compare is the only ancestry authority.
  - Lost-push `merge-base --is-ancestor`: replaced by the same budgeted, cached compare request.
  - `conflict_origin`'s path-filtered `log -1 --first-parent`: diagnostic only; bounded by the workspace's shallow
    LIVE boundary, with lazy fetch disabled. A shallow-boundary result reports unknown provenance, never a PR attribution.
  - `batch_lib.sh`'s `merger_group` (`log --first-parent -n 200`): replaced only in the mirror with a raw LIVE
    commit-metadata read, recognizing its two parents and PR subject even at the shallow boundary (`log %P` hides them).
  - `gap_wait_for` (`log --since=1.hour.ago`): advisory cadence read bounded by the depth-1 LIVE boundary.
    Historical merger groups and other lanes' older landings may be invisible; the mirror retains its persisted
    own-push timestamp and existing wait caps. These helpers never authorize acceptance or fetch history.
    Other lanes still use the shared history readers.
  - The new commit's `C^` check: reads its single local parent to enforce `parent == LIVE`, not a history walk.
  - Other history consumers in `batch_lib.sh` (open-batch maps, shared lists, fast replay, prior-landings/credit
    helpers) are definitions only on this path: the mirror does not call them. No `describe` or `~N` lookup runs here.
- Tests: `bash tests/test_accept_mirror.sh`; without loopback, `bash tests/test_accept_mirror.sh --offline`
  exercises the fake compare API, job cache, token transport, budgets, deadlines and depth-1 workspace clone,
  plus full-script planning/reporting for negative comparisons, lost-push compare errors and fair scheduling
  across moving LIVE tips. The flow tests replace only API transport, using signed receipts and real local Git pushes.
