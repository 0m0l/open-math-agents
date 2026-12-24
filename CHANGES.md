# Phase C1f: no per-review head fetch (switch default off)

- Switch (trusted, on main): `.github/merger-intake-head` = `skip <expiry epoch>`. Missing, other or expired: today's
  path. With it on, an intake review whose offer goes to the sole publisher (`.github/merger-publisher use`) skips
  `git fetch refs/pull/<n>/head` (`tools/verdict_one.sh`) when the intake's evidence is complete in its checkout
  (`tools/merger_intake.sh intake_head_evidence`): the record's blob object is there and the checked file hashes to it.
  It then writes `intake-evidence` (`<head>\t<path>\t<blob>`). Otherwise it fetches as before.
- `tools/writer_admission.py inspect` (`checked_request`) accepts that (head, path, blob) only when the head commit is
  not in the checkout, the evidence names exactly this head and path, the blob object is there and `git hash-object` of
  the linted file is that blob. When inspect refuses, `tools/publisher_offer.sh` fetches the head and inspects again
  from the head's own tree (a moved head then defers the offer, exit 75).
- Unchanged: the publisher's ONE batched head fetch per turn (`writer_publish.py checkout_inputs`: the 2-parent merge
  needs the head commit, and GitHub's merged status needs the head as an ancestor of main), its live head/open/draft
  guards (a force-push invalidates a row even with identical bytes), and wave 2a's live-tree lint rules.
- `[site]` rows only: with `OMA_SITE_BLOB_URL` (https, one `{blob}`; optional `OMA_SITE_BLOB_TOKEN`), the publisher reads
  a row's missing blobs from the site's object store (R2) and keeps each only when its bytes hash to the blob id;
  anything else uses the staging-tag fetch as before. `[batch]` and PR rows always fetch (their commits need the head).
  No redirect is followed (any 3xx falls back to the staging tag, so the bearer token never leaves that address), and
  each read has one deadline (10 s, cut to the turn's 30 s) enforced while it runs: a timer shuts the connection down,
  so a store that trickles bytes cannot hold the publisher.
- Rollback: delete `.github/merger-intake-head` (or let it expire) and unset `OMA_SITE_BLOB_URL`. Offers already stored
  are unaffected (the publisher fetches their heads either way).

# Phase C1b: real bulk credit (switches default off)

- `tools/writer_credit.py` (the durable writer's credit pass) follows `OMA_CREDIT_BATCH`. Off: unchanged (one
  `credit.sh` per row, claim 32, one acknowledgement statement per credit). On: the claimed rows go chunk by chunk, 30 at
  a time: prepare (`credit.sh` `CREDIT_PREPARE`: the same ownership and merged-source checks, nothing sent), send
  (`credit_batch.iter_submit`: one call to `/api/verdict/batch`, per-item answers; `batch_disabled` falls back to the
  single endpoint item by item), acknowledge (one statement per chunk, `unnest(ARRAY[...]) ... acknowledge_credit`, or
  one per item on the single fallback, as each answer comes), over one persistent psql session, then the next chunk.
  A refusal, an owed item, a missing index or a transport error is a failed try. Every GitHub read, preparation and
  site call ends within 90 s of the start (timeouts cut to it), and no chunk starts unless the longest so far still fits
  (callers kill the pass at 130 s). A lost psql session is reopened once per pass.
  Preparation ends at a reserve point that leaves the send and its acknowledgement their time (90 s less 10 + 5 s, or
  20 + 5 s once the server's batch switch is known off): the items ready then are sent, and a row still preparing is
  stopped (its process group killed) and counts as a failed try. A row without its merged file read in bulk (the slow
  GitHub path) gets at most 25 s, and the rows that have it are prepared first, so a slow GitHub still settles part of
  every pass instead of none.
- The GitHub inputs come in bulk, 100 rows per GraphQL query: the pull request and its file (as before) and now the
  merged file itself (the blob at `<merge>:<path>`, kept only when it hashes to its id). `credit.sh` takes it as
  `CREDIT_SOURCE_FILE`/`CREDIT_SOURCE_BLOB` instead of the REST read of the merge commit, and `ledger_entry.py` reads it
  from the work directory instead of raw.githubusercontent.com: a prepared row reads nothing from GitHub.
- Retry order across passes (round 7) is the store's, `supabase/pending-review/037_credit_queue.sql`: the claim comes
  in queue order (`claim_credit_queue`: claim_credit itself, ordered by each row's place, its next_attempt_at before
  the claim). Rows that read nothing from GitHub go first, then at most 30 that do (at most 4 of them REST fallbacks),
  in that order. A row the pass did not start (not prepared, or prepared and not sent) is released: due at once, in its
  place (`release_credit`). A failed try goes behind: due after min(5 min x 2^tries, 6 h) (`defer_credit`). New rows
  queue behind older due retries (FIFO by place). Nothing is kept in the merger's root, so the order survives a
  handover. After 6 failed tries, or 24 h after the first, each failed try logs `ALERT writer credit <id> ...`, and
  `credit-unresolved` in the root lists every such row (from `unresolved_credits`, every pass). Rows are never dropped.
  Without 037 (the four functions), `OMA_CREDIT_BATCH=1` runs the per-row path, exactly as with the switch off.
- Round 8: GitHub is read only for the rows a pass can start: the first 40 rows of the claim (the 30 slots and a
  margin), then 100 more at a time only while fewer than 40 of the rows read need a read (1 GraphQL query a pass when
  every read fails, instead of 4). A released row keeps its place (`credit.place`) but is claimed again only after a
  60 s cooldown (`release_credit`), so passes no longer re-read the same unstarted rows every 20 s. The 4 oldest rows
  that need a read go ahead of the fast rows, so the oldest slow row starts under any fast load, and a claimed row
  placed over 2 h ago logs one `ALERT writer credit: <n> claimed rows placed over 2 h ago ...` line a pass. The queue
  is used only when this role has EXECUTE on all four functions (`has_function_privilege`); otherwise the per-row path,
  with one stderr line. 037 grants the four functions to every role that can run `claim_credit`.
- Claim size: `OMA_WRITER_CREDIT_CLAIM` (1-500, read only with the bulk switch on); 32 with the bulk switch off, 400
  with it on (14 chunks of 30, well inside the lease and the 130 s; below the store's own cap of 500, `publisher_limits.credit_claim_batch`; 4 GraphQL
  input reads of 100). The store still caps it at 32 unless the sole publisher is in use (035 `effective_limits`).
- `OMA_MERGED_SOURCE_TRUST` (Worker variable, off unless `1`; `lib/mergedsource.ts`, `lib/mergedtrust.ts`): a credit
  whose merged file came with an authenticated caller (credit workflow OIDC, or a site landing's D1 receipt) and hashes
  to its blob id skips the raw.githubusercontent.com read. One credit in 100 is still read from GitHub and compared; a
  mismatch writes `credit:merged-source-trust-off:v1` in DESK_KV and the same record in the SUBMISSIONS database (table
  `merged_source_trust`, made on first use), and every isolate reads both: either one turns trust off everywhere within
  minutes, until an operator deletes both, so one store's lost writes cannot leave isolates trusting. It logs
  `ALERT merged-source trust turned off ...` (Workers Logs keep 1% of requests: the KV key and the D1 row are the
  durable alert), and that credit uses GitHub's copy. Either store unreadable, unbound or slower than 5 s: not trusted;
  `trust.on()` failing or not answering within 2 s: not trusted for that credit. Reads and writes are shared through
  `lib/edgecache.ts` `joinFlight` (age cap; a flight that died with its request is run again), and a trip wins over a
  read already under way.
  Subrequests: at most one KV read and two D1 calls (schema, select) per isolate per minute and, on a trip, up to 5 KV
  and 10 D1 calls (retried with backoff, through `waitUntil`; each failure logs an ALERT, and a later credit tries again,
  at most a round a minute, until both are stored): 18 more shared calls at most, within the headroom below. A trip,
  seen or made, keeps the isolate off for its life.
  `OMA_MERGED_SOURCE_TRUST` is declared in `cloudflare.config.ts` ("0"), since the hourly deploy replaces dashboard values.
- Rollback: unset `OMA_CREDIT_BATCH` on the merger (writer_credit returns to per-row credit.sh at 32), then
  optionally `037_credit_queue_rollback.sql` (deferred and cooling rows due at once, every credit kept; it locks
  `credit` first, ACCESS EXCLUSIVE from its first statement, so a pass deferring during the rollback cannot leave a row
  delayed and a session using `credit` beside it cannot deadlock with it), and
  `OMA_MERGED_SOURCE_TRUST` on the Worker. To re-enable trust after an audit trip, investigate, then delete the KV key
  and the D1 row (`DELETE FROM merged_source_trust`).

# Bulk verdict credit

Implemented `POST /api/verdict/batch` and opt-in client batching. Changes are left uncommitted in this worktree.

## Round 3 fixes

| Issue | Fix | Regression coverage |
| --- | --- | --- |
| A disabled batch server's single fallback could permanently refuse a child sent before its parent | Only in the opted-in client's `batch_disabled` fallback, classify `unknown_step` and `unknown_target` as `owed`, preserving the HTTP status and body. Other terminal refusals keep their existing classification. | `tests/test_credit_batch.py`: real HTTP-response parsing and CLI submission under `credit_retries.retry()`, with the parent's prior attempt forcing child-first order. For each error, the child remains in `pending()` with no `done` journal entry, the parent succeeds, and replay acknowledges the child. Shell tests check retry-file retention, unchanged default-off refusals, and site-lane persistence of `owed` (with other refusals and held states preserved). |
| CLI chunking forgot `batch_disabled`, repeatedly probing and obtaining unnecessary OIDC tokens | Stream all CLI chunks through one `iter_submit()` invocation, retaining the disabled flag until the run ends. Keep `submit()` as a list-returning wrapper and flush each result before advancing to the next chunk. | `tests/test_credit_batch.py`: a 61-item, three-chunk CLI run makes exactly one batch probe, 61 single calls and 62 token requests. Checks ordered acknowledgements, fresh per-request tokens, progress visible between chunks, and preservation of the first chunk after a later interruption. |

**Tests run (offline, no installs/downloads):**

- Before the fix, the expanded batch-client suite reproduced both issues: dependency errors were `refused` instead of `owed`, and three chunks made three batch probes. After the fix, `PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:$PATH" GIT_NO_LAZY_FETCH=1 python3 tests/test_credit_batch.py`: **17 passed**.
- Same PATH and `GIT_NO_LAZY_FETCH=1`, `python3 tests/test_credit_retries.py`: **18 passed**; `python3 tests/test_writer_credit.py`: **1 passed**.
- `GIT_NO_LAZY_FETCH=1 node --experimental-strip-types --test tests/verdict-batch.test.mjs tests/credit-batch-d1.test.mjs tests/credit-batch-store.test.mjs tests/verdictcaller.test.mjs`: **22 passed**, no failures or skips.
- `git diff --check`: **passed**. Unchanged-file comparison against starting HEAD for `tools/credit.sh`, `tools/credit_retries.py`, `tools/site_batch.sh`, `app/api/verdict/route.ts` and `supabase/migrations/034_verdict_batch.sql`: **passed**.

Default-off behavior is unchanged. Migration **034** is unchanged and has not been renumbered. No network calls, dependency installation, downloads, commit or push were performed.

## Round 2 fixes

| Blocker | Fix | Regression coverage |
| --- | --- | --- |
| RPC rejected rotated or hashed secrets | Migration 034 now uses the same authentication predicate as `oma_api` after 006/008: either plaintext key (`api_secret`, `api_secret_next`, minimum 32 characters), or a matching `api_secret_sha256` with a minimum-32-character supplied secret. Null, short, mismatched and revoked secrets remain rejected. | `tests/credit-batch.sql`: each configuration in isolation, both rotation secrets, promotion/revocation, and invalid/short secrets. New operations exercise both the outer guard and inner `oma_api`, not just cached receipts. |
| A co-staged child could be dropped as unknown | Batch-only `unknown_step` / `unknown_target` answers become HTTP 503 `step_not_registered_yet`. The preparation snapshot cannot establish a final absence while parents are being staged. This conservative rule also covers failed parent preparation/commit and avoids extra validation rounds. Genuinely unknown steps remain owed in batch mode; the single route's behavior is unchanged. | `tests/verdict-batch.test.mjs`: parent with a child proof and child reduction, either input order, raw-main 404, retry after parent commit, failed parent commit, and the unchanged single-route refusal. `tests/test_credit_batch.py` checks retryable classification. |
| Bulk drain bypassed GitHub load policy | Shared retry selection preserves the 30 baseline and five-receipt reservation. Expansion to 60 still requires a live control file, no `budget_low`, at least 24 acknowledgements, batched GitHub inputs, and success on every extra attempt. Recheck controls during the pass. Baseline groups flush every 10 attempts (or 30 seconds); extra attempts flush individually. `batch_inputs()` supplies `CREDIT_PR`, `CREDIT_FILES` and `MERGE_SHA` under exactly the single path's conditions, with the same pacing and REST fallback rules. | `tests/test_credit_retries.py`: caps 30/60, missing/expired controls, low budget, budget/expiry changes mid-pass, 23 vs. 24 successes, first extra failure, missing batched inputs, GraphQL input reuse, and five exact receipts inside the cap. Batch-client tests retain interruption/checkpoint coverage. |
| 500 items could exhaust Worker subrequests | HTTP route rejects more than **30** items before authentication/preparation; Python transport chunks at **30**. No extra dependency passes. The SQL RPC's separate 500-operation limit stays: those operations execute inside PostgreSQL, without Worker per-item fetches. | `tests/verdict-batch.test.mjs`: accepts 30, rejects 31 and 500 without writes. `tests/test_credit_batch.py`: 10,400 entries become 346 requests of 30 plus one of 20, retaining order and per-item acknowledgements. |
| Endpoint was live with the feature off | Server requires `OMA_CREDIT_BATCH=1`, default off, and otherwise returns HTTP 503 `{"error":"batch_disabled"}` before body parsing or any reads/writes. The opt-in client recognizes that response and sends the already-prepared payloads to the single endpoint with fresh authentication. Other HTTP failures, malformed or lost answers remain owed, without fallback. | `tests/verdict-batch.test.mjs`: unset/0/empty/invalid switch values and enabled mode. `tests/test_credit_batch.py`: disabled response, authenticated single fallback and status handling, no fallback on ambiguous errors, and real `credit.sh` integration with offline curl stubs. |

**Subrequest count used for the cap:** budget **21 per item plus 14 shared**, or **644 at 30 items**, counting the code's fetch, Cache API and binding calls conservatively. Per item: up to 11 submission-store initialization calls (one schema batch, four backfill calls, one column read, four possible column additions, one index write), one receipt read, one merged-source fetch, and two desk reads at up to four calls each (breaker cache read, optional probe marker write, RPC, and reset/delete or failure marker write). Initialization is normally shared, but charging it to every item also covers retries after initialization failures. The missing-step branch replaces the second desk read with at most three reduction-file calls (cache read, raw fetch, cache write), staying below this bound. Shared allowance: two JWKS fetch attempts and two desk commits at up to six calls each, including two cold D1 schema calls per desk. Staged writes make no per-item write RPC. This leaves 356 calls of headroom below 1,000; revisit the cap if these paths gain reads or validation passes.

**Known replay limitation:** a batch can commit while its response is lost. Replaying that credit through the single endpoint (including after disabling the server switch) can append duplicate verdict events: single writes do not consult batch receipts. Solution points still use the existing maximum rule. This is documented, not changed, because sharing receipt/deduplication rules with single writes would alter the required default-off behavior. Stay on the batch path for ambiguous retries when possible; only `batch_disabled` automatically triggers single fallback.

**Tests run (offline, no installs/downloads):**

- `node --experimental-strip-types --test tests/verdict-batch.test.mjs tests/credit-batch-d1.test.mjs tests/credit-batch-store.test.mjs tests/verdictcaller.test.mjs tests/ghoidc.test.mjs tests/mergedsource.test.mjs`: **34 passed**.
- `node --experimental-strip-types --test --test-skip-pattern='the production migration file' tests/deskd1.test.mjs`: **11 passed**. The excluded existing schema comparison needs `migrations/bio-desk/0001_bio_desk.sql`, absent from the sparse checkout.
- `tests/points-grandfather.test.mjs`: **blocked at import** by missing `data/utility.json`; no files fetched to fill the sparse checkout. In its combined run, the 11 runnable D1 tests passed.
- `PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:$PATH" python3 tests/test_credit_batch.py`: **13 passed**.
- Same PATH, `python3 tests/test_credit_retries.py`: **18 passed**; `python3 tests/test_writer_credit.py`: **1 passed**. GNU coreutils were already installed.
- `tests/credit-batch.sql`: expanded but **not run**; `psql`, `postgres`, and `initdb` are not installed. No service contact or migration application attempted.
- `bash -n tools/credit.sh tools/batch_pr.sh tools/site_batch.sh`, Python compilation and `git diff --check`: **passed**. `git diff --exit-code aa41c9f58c -- app/api/verdict/route.ts` also passed (single route identical to main). Socket-free shell integration is included in the batch-client suite; network/socket-dependent suites were not run.

**Rollback:** unset `OMA_CREDIT_BATCH` or set it to `0` in both server and client environments and restart/redeploy through the usual process. The single endpoint and retry policy remain available; checkpoints retain unconfirmed credits. Migration 034 and its receipts can remain installed and unused. No deployment, commit or push is part of these changes.

## API and storage

Request: `{"oidc":"<workflow token>","items":[<existing verdict payload without oidc>, ...]}`. Accepts 1–30 items when the server has `OMA_CREDIT_BATCH=1`; otherwise returns HTTP 503 `batch_disabled` before processing. Response: `{"results":[{"index":0,"status":200,"body":{"ok":true}}, ...]}` in input order. Envelope errors use HTTP 400/401; individual refusals and transient failures retain their own status and body.

- `app/api/verdict/batch/route.ts`: validates the envelope, verifies the existing trusted workflow identity, and calls the existing single handler for each item. Item tokens and maintainer headers cannot override the envelope identity. Receipt and fragment-URL workflow restrictions remain enforced.
- `lib/creditbatch.ts`: request-local token memoization and write staging, with at most 16 item preparations in flight. No staged acknowledgement reaches the caller before the store answers.
- `lib/ghoidc.ts`: reuses verified tokens only within that batch request. Ordinary token verification is unchanged.
- `lib/db.ts`: captures verdict/reduction/event writes only inside batch staging and commits one group per backing desk. Supabase and biology D1 stay separate. Missing, malformed, or lost store responses leave the affected items retryable.
- `lib/deskd1.ts`: uses one D1 transaction/batch for supported credit writes, deduplicates events on replay, and retains the maximum recorded points. Unsupported reductions remain retryable, matching the existing D1 limitation.
- `supabase/migrations/034_verdict_batch.sql`: adds an authenticated bulk RPC and private acknowledgement table. One PostgreSQL transaction contains per-item savepoints; identical successful operations are serialized and replay their durable results. Existing verdict functions enforce scoring and reduction rules. Failed items are not cached.

**Apply migration 034 before enabling the server and clients against Supabase.** It was not applied here. If unavailable, bulk writes fail retryably. Only an explicit server `batch_disabled` response permits single-call fallback. Children of a newly staged reduction may return `step_not_registered_yet` until the parent commits, and succeed on a later retry. This avoids granting credit against uncommitted parent state.

`app/api/verdict/route.ts` and `lib/ledger.ts` are unchanged. The independent KV ledger remains on its existing path; `credit.sh` still emits its usual ledger entry during preparation. KV does not offer transactions, and the new verdict endpoint does not rewrite that ledger.

## Clients

- `tools/credit.sh`: `OMA_CREDIT_BATCH=1` enables batch transport; default remains the original single endpoint. Internal `CREDIT_PREPARE=<file>` performs the same merge ownership, exact receipt, and source checks without sending credit. `credit.sh --batch INPUT.jsonl OUTPUT.jsonl` submits prepared items.
- `tools/credit_batch.py`: dependency-free transport. Input JSONL rows are `{id,item}`; output rows contain `{id,status,body,state}`, where state is `ok`, `refused`, or `owed`. Splits at 30 items, obtains one OIDC token per HTTP chunk, correlates indexed answers, and never acknowledges missing, malformed, or ambiguous results. A one-item request keeps the 15-second timeout; larger batches have a bounded timeout of up to 90 seconds at the current cap.
- `tools/credit_retries.py`: both transports use the existing 30 / guarded-60 per-run policy. The opt-in drain flushes every 10 baseline attempts or 30 seconds of preparation; extra attempts are individually acknowledged so the first failure stops the pass. Both transports reuse `batch_inputs()` under the same controls and reserve up to five exact receipts within the cap. The existing retry checkpoint format, attempt ordering, and exact head/merge verification remain intact. Exact receipts are cleared only on an explicit success; ordinary terminal refusals retain the existing completion behavior. Interruptions leave unacknowledged records pending.
- `tools/batch_pr.sh`: collects eligible per-file credits and then flushes; existing hold, review-flag, dry-run, and sweep-marker decisions remain intact.
- `tools/site_batch.sh`: collects eligible receipt credits in both landing and sweep paths, then updates only individually answered states. Held/withheld entries retain their states. Both shell flows clear stale response files before sending.

## Initial implementation tests

The command results below are historical; Round 2 validation is recorded separately above.

New coverage:

- `tests/verdict-batch.test.mjs`: real route and OIDC verification with offline dependencies; 30-item boundary, default-off server switch, co-staged parent/child retries, malformed envelopes, authentication, mixed outcomes, source checks, proof/disproof, reduction, statements, shorter proofs, receipt ownership, replay, and concurrent request isolation.
- `tests/credit-batch-d1.test.mjs`: real D1 SQL against in-memory SQLite; one transaction, replay/event deduplication, maximum points, mixed supported/unsupported operations, rollback and recovery.
- `tests/credit-batch-store.test.mjs`: real database dispatch/staging with offline transports; unchanged single RPC, bulk RPC, desk separation, and malformed/lost responses.
- `tests/test_credit_batch.py`: 10,400 items split into bounded calls; partial/malformed replies, exact receipts, interruptions, incremental retry progress, default-off behavior, and socket-free integration of both shell credit loops.
- `tests/credit-batch.sql`: PostgreSQL fixture for authentication, limits, mixed outcomes, and replay. Added for a scratch database; **not run**, because PostgreSQL tools are unavailable and service contact is prohibited.

Commands and results:

- `node --experimental-strip-types --test --test-skip-pattern='the production migration file' tests/verdict-batch.test.mjs tests/credit-batch-d1.test.mjs tests/credit-batch-store.test.mjs tests/verdictcaller.test.mjs tests/ghoidc.test.mjs tests/mergedsource.test.mjs tests/deskd1.test.mjs`: **43 passed**. The excluded existing test requires `migrations/bio-desk/0001_bio_desk.sql`, absent from this sparse checkout. The initial unfiltered existing-suite run had 29 passes and this one missing-file failure.
- `python3 tests/test_credit_retries.py` with installed GNU coreutils first on PATH: **14 passed**. An initial run with macOS `date` failed the existing merge-time fixture; GNU `date` resolved it.
- `python3 tests/test_credit_batch.py`: **10 passed**, including stale-acknowledgement rejection after a sender failure.
- `python3 tests/test_writer_credit.py`: **1 passed**.
- `bash tests/test_batch_pr.sh`: **all checks passed** on the compatibility rerun, using installed GNU coreutils and a temporary shim translating bare GNU `sed -i` to BSD `sed -i ''`. The initial run stopped at that existing GNU-only invocation; no test source was changed.
- `bash tests/test_site_batch.sh`: **blocked**; the sandbox rejects the mock server's localhost socket bind (`PermissionError: Operation not permitted`). Stopped the run after confirming this cause. The new socket-free tests exercise the changed credit functions directly.
- `bash -n tools/credit.sh tools/batch_pr.sh tools/site_batch.sh`, Python compilation, and `git diff --check`: **passed**.

No dependencies were installed; no application build was attempted without node_modules. No deployment, migration application, live credit drain, commit, or push was performed. An attempted read of the missing migration through this partial Git clone triggered an implicit lazy fetch; DNS blocked it, the command was stopped, and subsequent Git/test runs used `GIT_NO_LAZY_FETCH=1`. No external service was reached.

## Rollback

Unset `OMA_CREDIT_BATCH` or set `OMA_CREDIT_BATCH=0` in the merger/batch job environment and restart the affected workers. Unset/set `OMA_CREDIT_BATCH=0` in the server environment as well. Credits return to the existing single endpoint and retry policy; clients still opted in fall back only on the server’s explicit `batch_disabled` answer. Pending checkpoint rows remain valid. Migration 034 can remain installed and unused; rollback does not require dropping stored acknowledgements or changing the single endpoint.
