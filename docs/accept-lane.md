# The accept lane on the checking box (DRAFT, off by default)

Status: branch `claude/hz-accept-lane-r7` (r6 + the site-side admission below; r3: r2 + the review of 53a5922 + Julian's box answers Q3/Q6/Q7/Q8, rebased onto
`claude/shadow-accept-r2`), for review. Nothing is
installed, deployed or switched on. Every switch is off: the site refuses every bearer token until the Worker secret
`OMA_ACCEPT_LANE_KEYS` holds a key, and `tools/accept_lane.py` exits at once unless `ACCEPT_LANE_ENABLED=1`.

**Rebase note.** r6 is r3 (LGTM on the lane side) rebased onto `claude/shadow-accept-r2` (a29ee11), whose site rules
apply to the lane's accepts unchanged: the accept never compares snapshot_commit; `env_commit` must be the index's commit
(`main_sync`, what `main_state` answers) or attested by the caller as its ancestor (`envOnMain`); every prereq blob must
equal `main_files`; a file is credited only with `admit: "ok"` (the caller's landing rules on it now: tools/site_batch.sh
`accept_admit`), else `not_admitted`; the holds and the r7 PR ledger (`pr_ledger_paths`/`pr_ledger_state`) as there. The
lane sends neither `envOnMain` nor `admit` (it has no clone).

**Admission (r7, Julian's decision).** For a lane accept (bearer key, not OIDC) the site decides `admit` and
`envOnMain` itself, from data it trusts, and ignores whatever the lane sends for them: a stolen lane key cannot admit a
file, and hz1 needs no git. `lib/acceptadmit.ts` (`laneAdmit`, called from `app/api/queue/route.ts` case "accept")
verifies each receipt, then reads in one D1 batch `main_sync` (the index's commit), `main_sync_hist` (per main commit:
when the index first and last held it, and the facts below) and `main_files`:

- `envOnMain` is `{env, main}` only when the receipt's signed `env_commit` is the index's commit, or a commit
  `main_sync_hist` recorded no later than the index's commit and no earlier than `ACCEPT_ENV_WINDOW_MS` (6 h) ago.
  Otherwise the file is deferred (`admit:env_unknown`, and the accept's own `env_commit_unknown`): no mark, no
  rejection, retried later. The accept is pinned to the commit the admission was decided at: the site sets the file's
  `admitAt` to exactly the index commit it read (shadow stack s1: r8's `pinMain` folded into shadow-accept r3's
  `admitAt`; whatever the lane sent is ignored, as is its `replacesBlob`: the site sets the pre-state from `main_files`
  at that commit). The accept's own statement requires `main_sync` to hold exactly that commit (`admit_stale`, and
  `env_commit_unknown` unless `envOnMain` names it), never `env_commit` instead (r8).
  `main_sync_hist` is emptied by a full load's first chunk and by `main_invalidate` (main rewritten or rolled back), so
  a commit a rewrite dropped is never taken for an ancestor of the index's commit (r8).
- `admit` is the GitHub lanes' `tools/site_batch.sh accept_admit`, evaluated against the index's commit (the claim's
  START for the GitHub lanes):

| check (site_batch.sh) | lane accept, site side | code when it fails | when the site cannot tell |
|---|---|---|---|
| receipt signed and valid | `verifyReceipt`, as the accept | `receipt_refused` (deferred) | — |
| not on main already ("already on main", checked first for every path) | `main_files` of the index's commit: a statement or reduction in any version, a proof with this blob | `already_on_main` | — |
| land audit stop (`land_stop_at`) | `main_sync_hist.land_stop` of the index's commit | `land_stop` | `land_stop_unknown` (deferred) |
| proof rules unchanged since env (`proof_rules`) | `main_sync_hist.rules` of env and of the index's commit | `proof_rules_changed` | `rules_unknown` (deferred) |
| statement not flagged in review (`flags_of`) | `main_sync_hist.flagged` of the index's commit | `flagged_in_review` | `flags_unknown` (deferred) |
| a replacement keeps main's `-- Credit:`/`-- Source:` lines | NOT PORTED: the site has no file contents of main | — | `headers_unverifiable` (deferred: every proof replacing a file on main) |

  Also `index_unknown` (deferred: no commit loaded, a load pending, or the read failed) and `no_env_commit` (the record
  has none). "Deferred" codes (`ADMIT_DEFERRED`) are the site not knowing yet; the others are a rule failing now. Either
  way nothing is rejected for admission. Every code but `ok` is logged in the shadow row as `not_admitted` plus `admit:<code>` and counted per
  code in `accept_summary`'s `notAdmitted` (rows, would credit, would credit but for the ledger); the route logs
  `queue_lane_admit` with the codes. `tools/accept_lane.py` reports every file not credited `defer` (no mark), so a
  deferred file is retried; it never sees a rejection for admission.
- The facts come from the GitHub lanes' `tools/main_sync.py` (OIDC), which adds `facts: {landStop, rules, flagged}` to a
  sync's last chunk (or a chunk of its own after it when the last has no room), read from the commit's tree with
  nothing fetched (flagged only when both review blobs are in the clone, and within 5,000 ids and 200,000 bytes of
  JSON, `MAIN_FLAGGED_MAX_BYTES`, which the site checks again: past it, unknown, and new proofs defer `flags_unknown`). The site stores them in `main_sync_hist` (migration `0010_main_sync_hist.sql`, the newest
  `MAIN_HIST_KEEP` 500 commits by `first_at`). Until a sync carries them, every lane accept is deferred
  `land_stop_unknown`: nothing is credited through the lane, as before r7.
- The GitHub lanes' accepts (OIDC) are unchanged: their `admit` and `envOnMain` are still taken as sent.

## Modes

The site decides the mode and its gate enforces it; the lane reads it from `main_state`'s `acceptMode`.

| | shadow (`OMA_ACCEPT_SHADOW=1`, credit off) | live (`OMA_ACCEPT_CREDIT=1`) | off (neither) |
|---|---|---|---|
| claim | one sample: min(`ACCEPT_LANE_SHADOW_FILES` 10, room) every `ACCEPT_LANE_SHADOW_INTERVAL` (600 s), one slot; site cap `OMA_ACCEPT_LANE_SHADOW_FILES` (20, ≤ 50) | min(200, room, `ACCEPT_LANE_MAX_FILES`), one claim in flight (`ACCEPT_LANE_INFLIGHT` clamped to 1 in code); site cap `OMA_ACCEPT_LANE_MAX_FILES` (200) | refused (404) |
| accept | records `would_credit` (logged: "N would credit (shadow)"), credits nothing | credits signed, verified receipts | refused (404) |
| give-back | released at once: `defer` with `retryAt` ≤ now + 60 s, no `slow`/`runnerFault` mark | `defer` with `retryAt` > now + 60 s and ≤ now + 6 h, marks allowed; or released at once with `laneSkip` (the bound) | released at once (as shadow) |
| rejected | never | signed rejections reported (below) | never |
| re-check bound | each receipt sent to hz1 at most once (`ACCEPT_LANE_SHADOW_MAX_CHECKS` 1), then `laneSkip` | at most `ACCEPT_LANE_MAX_CHECKS` (3); retryAt doubles each time; then `laneSkip` | — |
| claim size | `ACCEPT_LANE_SHADOW_FILES` (10), never more (`strictN`) | min(200, room), never more | — |

**New paths only (`ACCEPT_LANE_NEW_PATHS=1`, off by default).** The lane's claim then carries `newPaths: true`, and the
site's claim query (lib/submitstore.ts `claim`, the submission's own tests) leaves out every submission with an
outstanding (queued or claimed) file whose path is on main in the site's index (`main_files` at `main_sync.load_gen`,
by primary key), and claims nothing while no index is published. Such a file can never be credited at acceptance
(`path_on_main`: `already_on_main`, or a replacement, `headers_unverifiable`), so the lane stops claiming files only to
give them back. Whole submissions as always: a statement never leaves without the proofs filed with it, nor a proof
without its statement; a submission with any file on main stays with the GitHub lanes (or becomes claimable here once
the already-on-main purge has ended its identical files). Fair share, turns and every other rule are unchanged; without
`newPaths` the claim's SQL is exactly as before. The site echoes `newPaths: true`; a site that does not (older) is
logged by the lane and the claim goes on.

**Why shadow costs hz1 almost nothing.** The GitHub lanes already call `accept_shadow` on their own receipts, so the
accept lane only needs to exercise its own path: about 10 files every 10 minutes (~60/h, ~12% of hz1's ~520/h
ceiling at the most, and only while there is room), each sent to hz1 once ever. It never delays a file: everything it
claims goes straight back to the queue.

**Release: a defer with retryAt now, not the `release` action.** `release` on POST /api/queue is a maintainer's
*quarantine* release (`releaseQuarantine`), nothing to do with a claim, and stays out of the lane's scope. A defer
needs a `retryAt` (parseResults drops one without it); with `retryAt` ≤ now the file is claimable again at once
(`rowClaimable`: `retry_at IS NULL OR retry_at <= now`). Why it is safe (lib/submitstore.ts `deferStmts`): the claim's
attempt is given back (`attempts - 1`), no keep, lapse or backstop clock starts, and only the claim that holds the
file can defer it (`claim = ? AND state = 'claimed'`). The gate allows it only while credit is off (shadow, or the
accept turned off), and forbids `slow`/`runnerFault` then, so shadow writes no second-try count. Side effects: the
row's `reason` becomes the lane's ("accept lane: …"), and a `sub_needs_local` mark would be cleared, but a lane claim
is `noLocal`, so it never holds a marked file. In live an immediate release is refused unless it carries `laneSkip`
(below): the lane's other give-backs wait at least 60 s and at most 6 h, so a lane key can neither churn a file nor
park it.

**retryAt is set when the report is sent (r3).** A give-back keeps only its delay until the `report` call, which sets
`retryAt` = now + delay. r2 set it when the give-back was built: a prerequisite defer is built before the batch, so
any batch over ~14 minutes turned a 900 s defer into one ≤ 60 s away by the time it was sent, the site refused it
(403) and the lane exited. `tests/test_accept_lane.sh` case 14 raises the site's floor to 590 s against a 600 s retry
and a 12 s batch: accepted now, refused with r2's rule.

**The bound and the site's skip mark (Julian Q1/Q4, r3).** The lane counts how many times it has sent each receipt to
hz1, in `$STATE_DIRECTORY/checks.json` (receipt numbers and times only, 0600, entries older than 7 days dropped),
**per mode** (key `<mode>:<seq>`: a shadow sample's check never counts against live's bound; an entry of an older state
file, without a mode, is read as shadow's). In
live each re-check's retryAt doubles (900 s, 1800 s, 3600 s). Once a receipt reaches the bound (after its last check,
or when claimed past it) the lane gives it back released at once with `laneSkip: true`, and the site marks it in
`sub_lane_skip2` (D1, migration 0008; only for a file the reporting claim holds) **for the mode it was given up in**
(`mode` live, or shadow for shadow and off; primary key seq + mode). Lane claims (`noLocal`, `hzl` ids) then leave out
every submission with a marked queued or claimed file: a live claim only live marks, so a shadow sample's marks never
carry into live (every sampled file is marked in shadow); a shadow claim both. So:

- the GitHub lanes take the file at once (r2 parked it ~5.8 h in live, blocking them);
- the shadow sample never fills with stuck files (r2 re-claimed them every 10 minutes);
- the mark is on the site, so it does not expire with the lane's 7-day count or depend on the box's state dir.

The site accepts `laneSkip` only on a `defer` ≤ 60 s away (403 otherwise), in both modes. A rejected file in live is
reported (terminal), so it is not re-claimed. Migrations: 0007 is af4eeec's `sub_lane_skip` (no mode; 0009 on r3), left as it
was in case it ran on a D1 (`CREATE TABLE IF NOT EXISTS` would keep that table, and live claims would then fail on
`ls.mode`); 0008 (0010 on r3) creates `sub_lane_skip2` (with `mode`), moves any 0007 marks into it as **shadow** marks (a live claim
retries those receipts, never skips one wrongly; this works for either shape of 0007) and drops `sub_lane_skip`.
D1 `migrations/submissions/` is one sequence after main's 0001: 0002 `sub_accept`, 0003 `pr_ledger`, 0004
`sub_lane_rate`, 0005 `sub_accept_fill`, 0006 `pr_ledger_put`, 0007 `sub_lane_skip`, 0008 `sub_lane_skip2` (0007 and 0008
were 0009 and 0010 on r3; 0008 runs after 0007). The table is also in `lib/submitstore.ts` SCHEMA and
`lib/acceptlane.ts` LANE_SKIP_TABLE, `CREATE TABLE IF NOT EXISTS sub_lane_skip2`.

## What it does (one cycle)

1. **Room (Julian Q6).** Through the **public HTTPS gateway** (`LEANFAST_URL`), with the lane's own gateway key
   `lts-hzlane-1` (`tools/leanfast.py`, the same signing as `tools/site_batch_remote.sh`). `GET /v1/health` is unsigned
   liveness only (`{ok, queued, running, workers, version}`): logged as `hz1 busy N% (running r/w, queued q)`, never
   used for sizing; a failed health call changes nothing. The size comes from the signed `GET /v1/capacity`: its
   top-level `room` (= `limit_queued_all - queued_all`), with the key's own `key.room` as an extra cap; claim size
   min(200, that, `ACCEPT_LANE_MAX_FILES`). No answer or no room figure: nothing claimed. No room: wait
   `ACCEPT_LANE_IDLE_SECONDS`.
2. **Mode and claim.** `main_state` (main's commit, sent as `oma_commit`, and `acceptMode`; Julian Q3: hz1 takes any
   main ancestor up to 7 days old and syncs to a newer one in seconds), then `claim` with id
   `c<UTC YYYYmmddHHMMSS>hzl<8 hex>`: the site's claim-time form, so `holdBlocked` applies the filing-order holds to the
   lane's files, with letters a GitHub lane's id (`c<14 digits><digits>`) never has; the site refuses a lane key any
   other id, so it can never replay or report on a GitHub lane's claim. The site forces `noLocal`.
3. **Check.** The bytes stay in memory and must hash to the claim's git blob; a proof whose prerequisite is in the
   same claim, or a receipt past the bound, is not sent. One `POST /v1/batches` (`id` `s<seq>`, looked up in the map
   built when sending and never parsed back (Julian Q8: hz1's own seq, its result counter, is unique and increasing,
   used only as the events cursor `after`/`next_after`, never as a count); `order` = receipt ms × 1000 + the file's
   place in the claim, no arithmetic on seq; `client_batch_id`
   `<claim>-p1`, retried with the same id); the bytes are dropped once it is sent. Events polled until every file has a
   result or `ACCEPT_LANE_WAIT_MAX` (2400 s); the site claim renewed every 600 s, the batch every lease / 3
   (verified safe at hz1's p99 of 1,780 s).
4. **Verify here.** Every receipt against the pinned keys (`ACCEPT_LANE_RECEIPT_KEYS`): canonical record, production
   key id (`hz1-test*` refused), Ed25519 over the exact bytes, v 1, alg ed25519, not expired, verdict, seq, path, sha256
   and git_blob. Refused: never sent, given back.
5. **Accept, in chunks.** `accept` calls of at most `ACCEPT_LANE_ACCEPT_CHUNK_BYTES` (256 KiB) and 100 files each, since
   the site reads 512 KB of a body at most (r1 sent one call: 200 receipts could pass the cap, a 413, and every file
   deferred).
6. **Give back** everything not credited (`report`, in parts of at most 200 rows and `ACCEPT_LANE_ACCEPT_CHUNK_BYTES`,
   as the accept calls: a rejection carries its signed receipt, so 200 could pass the 512 KB cap), as in the table. A
   `laneSkip` row never carries `slow`/`runnerFault`. A report the site refuses for its
   mode (the mode changed since `main_state`, or the accept was turned off mid-claim) is sent again without
   rejections, then in the other mode's form; while the accept is off the site still takes the lane's `renew` and
   `report`, so an in-flight claim is never stranded.

### Rejections in live (Julian Q4)

Live needs them on, or rejected submitters sit in limbo; they turn on with live and are off in shadow:

- **A signed checker rejection** (verdict `rejected`, its receipt verified here against the pinned keys, a reason
  present): reported `outcome: "rejected"` with its `receipt`, reason `checking server: <the server's reason>`.
  Terminal on the site, as a GitHub lane's rejection. Site gate: only in live, not while the kill switch is on, and
  `OMA_ACCEPT_LANE_REJECT="0"` switches it off (the lane then gives rejections back). Lane side:
  `ACCEPT_LANE_REJECT=auto` (default; `defer` gives them back).
- **The site verifies every lane rejection itself (r3, `laneRejections`).** Before a lane's `rejected` row is
  written, the site checks its receipt with `verifyReceipt` against the pinned `OMA_HZ1_RECEIPT_KEYS` (test keys
  refused) and requires: the file held by this claim, the receipt's seq, path and sha256 the queued receipt's, verdict
  `rejected`, and its git_blob the queued one. Any failure (unsigned, bad signature, unknown key, another file's
  receipt, another verdict, another blob, not held) turns the row into a `defer` 900 s away with reason `accept lane:
  rejection receipt refused at the site (<why>)`, never a rejection; logged `queue_lane_rejection_refused`. A stolen
  lane key can therefore neither credit nor reject anything the checker did not sign.
- **A rejection without a valid signature** on the box: given back (`defer`, delayed), never reported.
- **A Lean timeout** on the server (timeout phase lean, ≥ 1500 s): `defer` with `slow` (the site counts it in
  `sub_slow` and shows "waiting for a check alone"; the GitHub lanes' second-try rule takes it from there).
- **A check that ran with no verdict** (fault in compile, not a server/gateway error): `defer` with `runnerFault`.
- **hz1 could not sync main** (verdict `fault` with `GitHub compare unavailable`, when it syncs to a newer
  `oma_commit`, Julian Q3; a rejection quoting that text stays a rejection): never a verdict. Plain `defer` (no
  mark), not counted as a check for the bound (no check ran). Bounded both ways, so a compare outage cannot have live
  sweep the queue: a slot backs off after a batch with sync faults (`ACCEPT_LANE_SYNC_BACKOFF` 60 s, doubling per
  batch in a row on that slot, at most `ACCEPT_LANE_SYNC_BACKOFF_MAX` 900 s; in shadow never sooner than the sample
  interval; back to 0 only after that slot's own batch without one: **per slot**, so with 2 slots the other slot's
  clean batch never resets it), and each receipt gets at most `ACCEPT_LANE_MAX_SYNC_FAULTS` (3) of them per mode
  (`$STATE_DIRECTORY/syncs.json`, keyed as checks.json), then it is released at once with `laneSkip` for the GitHub
  lanes.
- **No verdict in time, the server took no batch, a server-side error**: plain `defer`.
All defers are bounded by the re-check bound above.

### Held: a re-check mismatch the site may not hold yet

Julian Ibarz + Codex on 0f1a254 (P1): when a GitHub lane's recheck outbox was lost and both the site's kill row and
the lost tag failed to write, this lane, which read the site's gate only, held nothing. Now a GitHub lane writes a
**pending-recheck obligation first**, the moment it finds a mismatch, before the send, the upload, the kill row or the
lost tag (`tools/site_batch.sh recheck_pending_mark`): a tag `refs/tags/oma-recheck-lost/<run>-<attempt>-<job>-p<seq>`
in the lost tags' form. The lane lists `ACCEPT_LANE_RECHECK_REF/*` (default `refs/tags/oma-recheck-lost/*`) in
`ACCEPT_LANE_RECHECK_REMOTE` (default `https://github.com/lefttosolve2/open-math-agents.git`) with `git ls-remote`
(no proxy, no credential helper, no redirect followed, `ACCEPT_LANE_RECHECK_TIMEOUT`, 30 s) before every claim and
again before every `accept`. Any tag (a pending obligation, a lost outbox, a raw one not retired yet): nothing is
claimed (logged `held, nothing claimed: ...`, counted as `recheck_held` in the status file), or the checked files go
back as defers instead of being sent to `accept`; the lane waits `ACCEPT_LANE_IDLE_SECONDS` and reads again. Fail
closed: no `git`, a listing that fails or times out, or a line that is not a ref holds the same way. The tags go only
once the site confirmed the mismatch (its kill switch is set then): the GitHub lanes pull them, send their mismatches
first and delete them (`recheck_outbox_send`). Not a stop: the lane goes on by itself once no tag is left.

### Stops

- SIGTERM/SIGINT: the claim's files are given back **first** (a 429/5xx retried within `ACCEPT_LANE_STOP_BUDGET`,
  90 s), then the server batch is cancelled; exit 0. `TimeoutStopSec=180` covers a long poll (≤ 30 s), the give-back
  and the cancel.
- The kill switch (`accept_killed`, `accept_credit_off`, `accept_shadow_disabled`): files given back, exit 0, systemd
  leaves it down. On the site (r3) the kill is `OMA_ACCEPT_KILL` **or** the D1 row (`sub_meta` `accept_kill`, read
  fail-closed: unreadable counts as killed); either one closes the lane's `main_state`, `claim` and `accept` (503
  `accept_killed`) and its rejections, while `renew` and `report` give-backs stay open so an in-flight claim is never
  stranded.
- The site refusing the key (401): exit 2, no restart. Any other refusal (403: an action, outcome or claim id refused):
  exit 3, restarted by the unit (`Restart=on-failure`, 300 s apart, at most 4 starts an hour, then down). A report the
  site still refuses after reshaping is logged and left to the claim's lease (no exit).

### Logs

Ids, paths, hashes, counts and HTTP statuses only: never a token, a file's text, or the server's reasons. **Every 429
from the site** is logged on its own line, `site 429 rate_limited #<count> (action <a>, retry_after <s> s)`, and
counted as `site_429` in the status file (`ACCEPT_LANE_STATUS_FILE`, with credited, given back, rejected,
would_accept, busy %, mode).

## The site credential (lib/acceptlane.ts, app/api/queue/route.ts)

- Worker **secret** `OMA_ACCEPT_LANE_KEYS` (`wrangler secret put`; not declared in cloudflare.config.ts, so a deploy
  keeps it): JSON `{"<key name>": "<sha256 hex of the token>"}`. Absent or `{}`: off.
- A request with `Authorization: Bearer <token>` and no `oidc` in its body takes the lane path; a body with `oidc` is
  checked exactly as today. The token's hash is compared with every configured hash with no early exit. Unknown,
  malformed or none configured: today's `401 {"error": "unauthorized"}`.
- Scope: `claim` (with `strictN`: never more than `n` files; a submission larger than `n` is left out of the claim's
  window in SQL, so 200 oversized ones ahead never leave it empty, and out of the starvation guard's rows, so an
  oversized starved one never hides a starved one that fits; and without submissions marked in `sub_lane_skip2`
  for its mode), `renew`, `report` (as in the table; never `landed`/`fault`, never
  `keep`/`needsLocal`/`slowPassed`),
  `accept`, `main_state` (read only, with `acceptMode`), each with a lane claim id. Everything else 403
  (`lane_action_refused`, `lane_outcome_refused`, `lane_claim_refused`); with the accept off, everything but
  `renew`/`report` 404.
- Rate limit per key in D1 (`sub_lane_rate`, migration 0004): `OMA_ACCEPT_LANE_RPM` (default 30) a minute, then `429
  rate_limited`; fails closed. Only a later window resets the count (`excluded.w > w`): a request with an earlier
  clock counts in the current window and never rolls it back.
- Logged with the key name and mode (`queue_lane`, `queue_lane_refused`, `queue_lane_throttled`). Revoke: remove the
  entry from the secret.

## Trust: the site credits only signed receipts

A stolen lane key can only forward receipts the checker already signed, for credit or (in live) for rejection: the
site verifies both. On `claude/shadow-accept-r1` (unchanged here):

- `lib/acceptenv.ts:44-46`: the keys come only from `OMA_HZ1_RECEIPT_KEYS`; test keys only with `OMA_HZ1_RECEIPT_TEST`.
- `lib/hzreceipt.ts:54` a test key id is dropped unless allowed; a production key is kept only if its id is the first
  16 hex of sha256 of the key. `:102` the record must be in canonical form (integers only, sorted keys); `:103` the
  key id must be pinned; `:105` the record's own key_id must match; `:111` Ed25519 over the record's exact UTF-8 bytes;
  `:119` the record's seq, path and sha256 must be the file's.
- `lib/acceptshadow.ts:215` every file is verified with those keys; `:233` a refused receipt adds its reason (so
  `would_credit` is 0); `:160-163` the file must be held by this claim and its path, sha256 and git blob must be the
  queued receipt's (`sub_receipts`).
- `lib/submitstore.ts:37-38` (`ACCEPT_CREDITABLE`) credit needs `would_credit = 1`, `sig_ok = 1` and a key id not
  starting `hz1-test`; `:2380` the only `state = 'accepted'` write is guarded by it.
- `app/api/queue/route.ts` (accept): the lane's request reaches the same `acceptShadow` call with the same `verify`.

`tests/acceptlane.test.mjs` ("trust") sends, with the lane key and credit on: a good receipt (credited), a forged
signature, a record edited after signing, another seq's receipt, a key not pinned, a pinned key id signed by another
key, a receipt for other bytes, no receipt, and a test-key receipt: only the good one is credited.

## Install on the checking box (Julian's call, after review)

Pinned commit: the head of `claude/hz-accept-lane-r6` named in the review message (rebased onto shadow-accept-r2). Only two files run:
`tools/accept_lane.py` and `tools/leanfast.py` (Python 3.10+, standard library; `cryptography` is used if installed,
else a built-in Ed25519 verifier).

```sh
# 1. the user and the code at the pinned commit (no other checkout on the box is used)
useradd --system --home-dir /opt/lts-lane --shell /usr/sbin/nologin ltslane
install -d -o root -g root -m 0755 /opt/lts-lane
git -C /tmp clone --no-checkout --filter=blob:none https://github.com/GuillaumeBAUD-coder/open-math-agents lts-lane-src
git -C /tmp/lts-lane-src checkout <PINNED_SHA> -- tools/accept_lane.py tools/leanfast.py
test "$(git -C /tmp/lts-lane-src rev-parse <PINNED_SHA>^{commit})" = <PINNED_SHA>
install -o root -g root -m 0644 /tmp/lts-lane-src/tools/accept_lane.py /tmp/lts-lane-src/tools/leanfast.py /opt/lts-lane/
sha256sum /opt/lts-lane/*.py    # (compare with the review message)

# 2. the keys, typed or pasted without echo (bash `read -rs`), never on a command line, in chat or in a log; in hz1's
#    existing /etc/lts (root:root 0755, left as it is: it holds the verdict key and the HF tokens), as 0400 ltslane files
( umask 077; IFS= read -rs k && printf '%s\n' "$k" > /etc/lts/site-lane.key; unset k )      # the site token, then Enter
( umask 077; IFS= read -rs k && printf '%s\n' "$k" > /etc/lts/lts-hzlane-1.key; unset k )   # the HMAC secret of gateway key lts-hzlane-1 (Julian Q7; made on hz1)
chown ltslane:ltslane /etc/lts/site-lane.key /etc/lts/lts-hzlane-1.key
chmod 0400 /etc/lts/site-lane.key /etc/lts/lts-hzlane-1.key
```

The site token: generated on a trusted machine (`openssl rand -base64 48 | tr '+/' '-_' | tr -d '='`); its hash
(`printf %s "$TOKEN" | sha256sum`) goes into the secret `{"hz1-lane-1": "<hex>"}` (`npx wrangler secret put
OMA_ACCEPT_LANE_KEYS`, owner). The token itself only into `/etc/lts/site-lane.key`.

`/etc/lts/accept-lane.env` (root:root 0644, no secret in it):

```sh
ACCEPT_LANE_ENABLED=1
ACCEPT_LANE_SITE=https://lefttosolve.com
ACCEPT_LANE_SITE_KEY_FILE=/etc/lts/site-lane.key
LEANFAST_URL=https://157-180-12-53.sslip.io
LEANFAST_KEY_ID=lts-hzlane-1
LEANFAST_SECRET_FILE=/etc/lts/lts-hzlane-1.key
ACCEPT_LANE_RECEIPT_KEYS={"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="}
# (one claim in flight: tools/accept_lane.py clamps ACCEPT_LANE_INFLIGHT to 1 whatever this says)
ACCEPT_LANE_INFLIGHT=1
ACCEPT_LANE_SHADOW_FILES=10
ACCEPT_LANE_SHADOW_INTERVAL=600
ACCEPT_LANE_REJECT=auto
ACCEPT_LANE_STATUS_FILE=/run/lts-lane/status.json
# (optional: claim only submissions with no file already on main; off unless "1")
# ACCEPT_LANE_NEW_PATHS=1
# (the pending-recheck obligations; these are the defaults: the lane holds while a tag is there or the listing fails)
# ACCEPT_LANE_RECHECK_REMOTE=https://github.com/lefttosolve2/open-math-agents.git
# ACCEPT_LANE_RECHECK_REF=refs/tags/oma-recheck-lost
```

`/etc/systemd/system/lts-accept-lane.service` (Julian's unit for hz1, box review of 310860f, as given; check with
`systemd-analyze verify` before the first start). The paths in `InaccessiblePaths` without a leading `-` exist on hz1,
so a wrong one fails the start instead of being skipped; `-` only on paths that may be absent. `IPAddressAllow`:
the resolver, hz1 and Cloudflare's ranges as of 2026-12-19 (re-check at install; if they change, site calls fail
closed). Exit 2 stays down (`RestartPreventExitStatus=2`); exit 3 and crashes restart 300 s later, at most 4 times an
hour; the give-back first on stop (`TimeoutStopSec=180`). **The pending-recheck obligations on hz1 (above):** the lane
gets no GitHub egress. A root timer on hz1 runs every 60 s
`git ls-remote https://github.com/lefttosolve2/open-math-agents 'refs/tags/oma-recheck-lost/*'` (hz1's existing egress)
and writes `/var/lib/lts-recheck/hold.json` = `{"checked_at": <epoch seconds>, "ok": true|false, "tags": [<ref>...]}`
atomically, readable by the lane's user. The lane runs with `ACCEPT_LANE_RECHECK_FILE=/var/lib/lts-recheck/hold.json`
and `ReadOnlyPaths=/var/lib/lts-recheck`; `IPAddressAllow` is unchanged. With that variable set the lane never runs git;
it holds (nothing claimed, logged every cycle) when the file is missing, unreadable, over 64 KB or malformed, `ok` is not
true, `tags` is not an empty list, or `checked_at` is older than 180 s or more than 60 s ahead: fail closed, never a claim
without a fresh read. Without the variable (other deployments) the lane lists the tags with git itself.

```ini
[Unit]
Description=Left to Solve accept lane (claim -> check on the gateway -> accept)
After=network-online.target
Wants=network-online.target
StartLimitIntervalSec=3600
StartLimitBurst=4

[Service]
Type=simple
User=ltslane
Group=ltslane
EnvironmentFile=/etc/lts/accept-lane.env
ExecStart=/usr/bin/python3 -I /opt/lts-lane/accept_lane.py
Restart=on-failure
RestartSec=300
RestartPreventExitStatus=2
TimeoutStopSec=180
StateDirectory=lts-lane
StateDirectoryMode=0700
RuntimeDirectory=lts-lane
RuntimeDirectoryMode=0700
UMask=0077
LimitCORE=0
MemoryMax=1G
MemorySwapMax=0
CPUQuota=50%
Nice=10
TasksMax=32
IOSchedulingClass=best-effort
IOSchedulingPriority=7
NoNewPrivileges=yes
CapabilityBoundingSet=
AmbientCapabilities=
RestrictSUIDSGID=yes
PrivateUsers=yes
RemoveIPC=yes
LockPersonality=yes
RestrictRealtime=yes
RestrictNamespaces=yes
SystemCallArchitectures=native
SystemCallFilter=@system-service
SystemCallFilter=~@privileged @resources @mount @debug @cpu-emulation @obsolete @raw-io @reboot @swap @module @clock
SystemCallErrorNumber=EPERM
MemoryDenyWriteExecute=yes
ProtectSystem=strict
ProtectHome=yes
PrivateTmp=yes
PrivateDevices=yes
DevicePolicy=closed
ProtectKernelTunables=yes
ProtectKernelModules=yes
ProtectKernelLogs=yes
ProtectControlGroups=yes
ProtectClock=yes
ProtectHostname=yes
ProtectProc=invisible
ProcSubset=pid
InaccessiblePaths=/srv/lts
InaccessiblePaths=/etc/lts/verdict-ed25519.key
InaccessiblePaths=/etc/lts/hf-input-token
InaccessiblePaths=/etc/lts/hf-output-token
InaccessiblePaths=-/etc/lts/github-token
InaccessiblePaths=/var/lib/leanfast
InaccessiblePaths=-/run/leanfast
InaccessiblePaths=/opt/leanfast
InaccessiblePaths=/opt/lts-hf
InaccessiblePaths=/var/log/caddy
InaccessiblePaths=-/etc/leanfast
InaccessiblePaths=-/var/backups
RestrictAddressFamilies=AF_INET AF_INET6
IPAddressDeny=any
IPAddressAllow=127.0.0.53/32 157.180.12.53/32
IPAddressAllow=173.245.48.0/20 103.21.244.0/22 103.22.200.0/22 103.31.4.0/22 141.101.64.0/18 108.162.192.0/18
IPAddressAllow=190.93.240.0/20 188.114.96.0/20 197.234.240.0/22 198.41.128.0/17 162.158.0.0/15 104.16.0.0/13
IPAddressAllow=104.24.0.0/14 172.64.0.0/13 131.0.72.0/22
IPAddressAllow=2400:cb00::/32 2606:4700::/32 2803:f800::/32 2405:b500::/32 2405:8100::/32 2a06:98c0::/29 2c0f:f248::/32

[Install]
WantedBy=multi-user.target
```

`/srv/lts/oma.git` and parts of `/srv/lts/state` are world-readable on hz1, so the unit's `InaccessiblePaths` is the
only fence there: keep it as given. On the gateway (Julian Q7), `lts-hzlane-1` is a key of its own
with no read grant on any other key's batches; its secret never leaves hz1 (`/etc/lts/lts-hzlane-1.key`, ltslane,
0400) and the lane never logs the key name or the secret. The lane opens no local port and talks
only to the site and the public gateway.

Shadow first: the site with `OMA_ACCEPT_SHADOW=1`, `OMA_ACCEPT_CREDIT=0`, then
`systemctl enable --now lts-accept-lane`; watch `journalctl -u lts-accept-lane` (busy %, per claim: credited / given
back / rejected) and the site's `accept_summary`. Stop: `systemctl disable --now lts-accept-lane` (files given back);
revoke: remove the key from `OMA_ACCEPT_LANE_KEYS`.

## Tests

- `node --experimental-strip-types --no-warnings --test tests/acceptlane.test.mjs`: keys, constant-time match, scope,
  rate limit, the route (401 unchanged, 403 out of scope with nothing written, in-scope actions), the trust rule.
- `bash tests/test_accept_lane.sh`: the lane against `tests/mock_site.py` and `tests/mock_leanfast.py`. No
  `cryptography` needed: the mock signs with `tests/ed25519_ref.py` (pure Python, RFC 8032 vector checked) and the lane
  verifies with its built-in verifier (`ACCEPT_LANE_ED25519=ref`); case 0 compares with `cryptography` when installed.
  Cases: live loop (snapshot != env still sent), rejections (reported, switched off, unsigned), timeout, refused
  receipts, kill switch / accept off / off mid-claim, refused key and claim ids, config, SIGTERM (give-back first, 429
  retried), prerequisite in the claim, shadow sample + bound + marks + n cap, chunked accept vs the 413, 429 log
  lines, live bound -> laneSkip mark, slow batch (retryAt at send time), exit codes 3/2; case 18: the sync back-off
  (one slot: 8 s doubling to 16 s; per slot as a sequence), check and sync counts per mode (case 10 too: shadow's
  checks never use live's bound); case 19: a 3xx from the site or the gateway is never followed (no Authorization or
  X-LF-* header at the Location, `tests/mock_site.py` redirect/leak.log; no proxy from the environment); case 20: one
  claim in flight whatever `ACCEPT_LANE_INFLIGHT` says.
- `tests/acceptlane.test.mjs` (r3): the D1 kill switch closing claim/main_state/accept, site-verified rejections
  (signed, unsigned, bad signature, wrong file, wrong verdict, unknown key, other blob, test key, not held), the skip
  mark (only held files, laneSkip only immediate, migrations 0007 + 0008 = the schema, a D1 where af4eeec's 0007 ran
  still works after 0008, lane claims skip marked submissions and respect n while a GitHub claim still takes them,
  strictN in the starvation guard too).

## Open questions

- Marks are never cleared: a file the lane gave up on stays with the GitHub lanes. If a marked file should come back
  to the lane (e.g. after an hz1 fix), delete its `sub_lane_skip2` row(s).
