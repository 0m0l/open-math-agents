# Credit at hz1 acceptance (lib/acceptshadow.ts)

Status: on a branch (`claude/shadow-accept-r3`). Every switch is OFF by default (cloudflare.config.ts declares them
`"0"` / `"{}"`). Shadow only records; going live needs both the owner's and Julian's yes.

## Switches (Worker variables)

| Variable | Default | Meaning |
|---|---|---|
| `OMA_ACCEPT_SHADOW` | `"0"` | `"1"`: the queue's `accept` action records in `sub_accept` what crediting would decide. Nothing else changes. |
| `OMA_ACCEPT_CREDIT` | `"0"` | `"1"`: LIVE. A creditable file becomes `accepted` (final, credit owed, mirror pending). |
| `OMA_ACCEPT_KILL` | `"0"` | `"1"`: no accept write at all; the mirror's actions refuse (`accept_killed`). Same as the D1 row `sub_meta 'accept_kill'` a runner re-check mismatch writes. Credited rows stay credited. |
| `OMA_HZ1_RECEIPT_KEYS` | `"{}"` | JSON `key_id -> base64 raw Ed25519 public key`. `{}` trusts no key. |
| `OMA_HZ1_RECEIPT_TEST` | unset | `"1"`: test keys (`hz1-test*`) verify too. Shadow only, never credited, never declared. |

### hz1's production receipt key (public)

Live since 18 Dec 2026. `key_id` = first 16 hex digits of sha256 of the raw 32-byte public key (lowercase). Also served at
hz1's `GET /v1/receipt-key`. To trust it, set:

```
OMA_HZ1_RECEIPT_KEYS={"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="}
```

This is a public key only. `tests/hz1_prod_receipt.json` holds it with a real accepted receipt it signed (seq 10,
`proofs/mo-508253.lean`); `tests/hzreceipt.test.mjs` checks the receipt verifies with this value and is refused
(`unknown_key`) with the default `{}`. The test key `hz1-test-1` stays test-only and is never in a default key set.

Because the hourly deploy (`--force`) replaces dashboard variables, the value must be changed in cloudflare.config.ts
when the owner decides to trust the key.

### The receipt's seq is hz1's own (fix of 19 Dec 2026)

hz1's signed record carries hz1's OWN result counter as `seq` (its events cursor), never the site's receipt number: the
first shadow claim (c20261219161352381816038, 55 files) read `receipt_mismatch` on every row (record seq 1712..1719,
site receipts 88023..95018), and the POST body has no field hz1 signs back. `verifyReceipt` now takes a record whose seq
differs only with the claim making the call: its `client_batch_id` must be `<claim>-r<round>-p<part>` (the site lanes)
or `<claim>-p<part>` (the accept lane) for exactly that claim (no `-` in the claim id, so the prefix names one claim),
and its path, sha256 and (when the caller has one) git_blob must be the receipt's. Every other check is unchanged
(signature, key, version, alg, expiry; in SQL not_held, path/sha/blob against `sub_receipts`). Replay: a receipt made
for another claim never binds; within one claim it binds only to a receipt of the same path and bytes, and two such
receipts in one claim are held apart by `earlier_outstanding`/`path_landed` (the credit is per path).

## Shadow numbers

`sub_accept` per receipt: `would_credit`, `would_credit_sans_ledger` (the same with the PR ledger's reasons,
`earlier_pr` and `pr_ledger_unknown`, left out) and `refuse_reason` (ALL reasons, comma-joined). The view
`sub_accept_vs_outcome` adds the real outcome, `agree` and `agree_sans_ledger`. The queue's `accept_summary` reports
both agreements, disagreements by reason, the would-have-double-credited cases (`wouldDoubleCredit`, round 4) and the
mirror lag.

Round 2 (Julian's review of 08045ec, branch `claude/shadow-accept-r2`):

- **env_commit (S2).** Real receipts reuse a snapshot (`snapshot_commit` != `env_commit`, e.g. the production fixture:
  snapshot `dc69c68`, env `6a3b428`). The accept never compares `snapshot_commit` (stored only). `env_commit_unknown`
  unless `env_commit` is the index's commit (`main_sync.commit_sha`, what `main_state` answers) or the lane attests it
  is an ancestor of exactly that commit (`envOnMain: {env, main}`: tools/site_batch.sh reads `main_state`, read only,
  and runs `git merge-base --is-ancestor`); every prerequisite's blob must equal `main_files` now (`prereq_changed`).
  `prereq_unverifiable` now means only: the index has no commit loaded.
  A lane accept's `envOnMain` is the site's own: set only when `env_commit` is a commit `main_sync_hist` recorded
  (lib/acceptadmit.ts), else the file is deferred.
- **Bounded outcome fill (S1).** Each accept call fills the real outcome of at most 200 open rows, from a cursor
  (`sub_accept_fill`), so rows open for long never stall the rest.
- **Indexes (P1-8).** `sub_accept_mirror_pending` (rows credited, mirror pending); `accept_summary` counts every
  pending row and its oldest through it, and the lag of the newest 5000 mirrored rows.
- Migration `0005_sub_accept_fill.sql` (0004 is the hz-accept-lane branch's `0004_sub_lane_rate`).

## PR ledger bridge: contract 12 (pr-ingest r14 and r15, receiver first)

Contract 12 (`docs/pr-ledger-put.md` on Julian's `pr-ingest-r15`, `8c72779`; r14 `2a13517` introduced it; section 10
items 13-24 the receiver checklist, section 11 its 77 vectors, copied verbatim into `tests/pr_ledger_c12_vectors.jsonl`
and run through the route by `tests/acceptledger12.test.mjs`, with its `fresh`, `head`, `hold`, `raw` and `old` line
keys) is contract 11 plus:
- **item 13** every answer says `contract: 12` (`PR_LEDGER_CONTRACT`, lib/acceptshadow.ts);
- **item 14** every chunk and every invalidate must carry `"contract": 12`: the key is required and must be the
  integer 12, spelled `12` in the request's text (missing, `11`, `"12"`, `12.0`, `true`: 400, nothing written). An
  r12/r13 sender (contract 11) never sends it, so none of its requests lands even if it skipped its probe; an r10/r11
  sender is refused besides (no `from_at`). Probes keep their shape (`{"probe": true}`, any other key a 400);
- **item 15** an invalidate and a main reset (lib/submitstore.ts `ledgerMainReset`: a full load of the index of main,
  or `main_invalidate`) also set `from_at` NULL, so a seed an older Worker completes after them is never read with a
  stale coverage start;
- **item 16** a seeded head with `from_at` NULL reads UNKNOWN (`ledgerKnown`); it answers `seeded` and takes a delta,
  which never sets `from_at` (vectors 54-55; c11 answered it unseeded and refused the delta);
- **item 17** no column add fails on an existing column: migrations `0012` (epoch), `0015` (hz receipt ids), `0017`
  (from_at), `0018` (c12_gen) and `0020` (sub_accept's first decision, its view and index; the r2 review of 7d8c50f,
  P2) are no-ops; the columns are added only by the code, which checks first and ignores "duplicate column"
  (lib/acceptshadow.ts `ensurePrLedgerSchema` and `ensureAcceptSchema`, lib/submitstore.ts `ensureLedgerHead`); a
  fresh database gets them from the DDL. Either order of a migration and the Worker is safe;
- **item 18** vectors 1-66 pass against the route;
- **item 19** coverage bound to its writer (replaces r14's one-time rollout invalidation and its mark table, which a
  rollback then a re-upgrade, an older Worker still draining, or a backup restore could get past): the head's
  `c12_gen` is the `done_gen` of the last generation contract-12 code completed. A seed's final chunk sets it in the
  statement that advances `done_gen`; a delta's moves it on only while it already equals `done_gen` (the base it built
  on). Every reader (`ledgerKnown`: the accept's `ACCEPT_UPSERT` and `prLedgerRead`) requires it through the one
  predicate `ledgerSeededC12` (seeded and `c12_gen = done_gen`). A generation older code completes moves `done_gen`
  without it, so it reads UNKNOWN by construction until a contract-12 seed; the answer's `seeded` and a delta's
  acceptance stay the head's own (vectors 74-75: a delta on it is taken and reads unknown). A head from before
  contract 12 gets the column NULL at first use (runtime ADD COLUMN, "duplicate column" ignored): unknown, its epoch
  kept. The Worker does no rollout invalidation: nothing relies on one;
- **item 20** after a backup restore (D1 time travel or an export), whatever the Worker: stop every publisher
  (`.github/pr-ingest` `off`, no pr-ingest.yml run in flight), then invalidate (an invalidate put, or
  `tools/pr_ledger_c11_rollback.sql`) before anything reads it, and only then switch the ledger back on. A restore of
  older code's coverage reads unknown by itself, but a restored head may hold an older epoch that a chunk prepared
  since would match;
- **item 21** duplicate keys: the request's text is scanned strictly (`jsonTopKeys`): a key twice in any object,
  `contract` or any other (`"contract":12,"contract":1.2e1`, `"contract":11,"contract":12`, a second `gen` or
  `reason`, `"contr\u0061ct"` after `"contract"`), is a 400, since `JSON.parse` keeps the last; keys are compared
  decoded, so one escaped spelling of `contract` is that key (vectors 67-71);
- **item 22** the rollback SQL (`tools/pr_ledger_c11_rollback.sql`) creates the tables and the invalid head when
  missing (an upsert, epoch 1), invalidates only a head not already as it leaves it (a second run changes nothing),
  deletes only staged rows of a generation that is not complete, and only while the head is in that state, and names
  no contract-12 column (it runs on a database that never had contract 12);
- **item 23** a seed whose `from_at` is after its `through_at` is a 400 (vector 77);
- **item 24** a row's `pr` is any positive safe integer (above 999,999,999 too: section 8's synthetic holds); vectors
  1-77 pass against the route.

Rollout (r15, in this order): (1) `.github/pr-ingest` to `off` and a green off-mode run; (2) deploy the contract-12
Worker; confirm probes show contract 12 for 10 min (no invalidation by the Worker: older coverage reads UNKNOWN via
`c12_gen`, and the r15 sender reseeds); (3) apply 040 revision 9 and re-run its grants; (4) land r15 and dispatch.
0012, 0015, 0017, 0018 and 0020 need no applying (harmless in any order, any number of times).

## PR ledger bridge: contract 11 (pr-ingest r12, receiver first)

Contract 11 (`docs/pr-ledger-put.md` section 10 on Julian's `pr-ingest-r12`, `ccc130d`) changes the receiver in four
places (lib/acceptshadow.ts; tests/acceptledger12.test.mjs, formerly acceptledger11, runs each change; its vectors are now contract 12's):
- every answer says `contract: 11` (`PR_LEDGER_CONTRACT`). An r10/r11 sender checks for 10 in every answer, its probe's
  first, so it stops there; its chunks are refused besides (400: no `from_at`, and a seed's `base_gen` null);
- `from_at` is a required key on every chunk: an ISO time on a seed's final chunk (the coverage start, not after
  that chunk's `through_at`: equal is allowed, later is a 400), null on every other chunk;
- a seed's `base_gen` is the `doneGen` it replaces: part 0 on another base is 409 `base_gen` (after `stale_epoch` and
  `stale_gen`), also inside the write (the head's conditional upsert, and the empty head's INSERT only on base 0);
- the head keeps the last complete seed's `from_at` (column `from_at`, added at runtime; 0017 a no-op since contract 12); the
  accept reads `pr_ledger_unknown` while it is unset or for a receipt received before it. A head seeded without it
  (contract 10) is never read, answered `seeded: false`, and takes no delta.

Rollout, in this order: (1) deploy the Worker. Its first use of the ledger adds the column and, in the same batch,
invalidates every contract-10 coverage (epoch + 1, `seeded = 0`, no generation open, the staged rows dropped, reason
`contract-11`), acknowledged by the next probe; a head an older Worker seeds meanwhile (no `from_at`) is invalidated the
same way on the next first use. (2) (0017: a no-op since contract 12, see above.) (3) Then switch on the r12+ sender: its first seed (`base_gen` = the probe's
`doneGen`, the new epoch, `from_at`) makes the ledger readable again. Policy (20 Dec 2026): a closed PR holds nothing and
a reopened or released PR is filed anew at its reopen time; both are the sender's rows (a closed PR's paths sent with
`filing_at` null, the reopen's filing later than any receipt before it), so the receiver needs nothing for it.
r13 (`pr-ingest-r13`, `4d4dc7b`) leaves the wire unchanged and adds vectors 35-41 (41 in all, run verbatim) and section
10 items 7-12, all implemented above; the receiver's rollback (item 12): switch `.github/pr-ingest` to `off`, wait for
a green run in that mode, run `tools/pr_ledger_c11_rollback.sql` once (invalidates, deletes the staged rows, clears
`from_at`), then deploy the contract-10 Worker.

## PR ledger bridge (`pr_ledger_put`): Julian's contract 9 (pr-ingest r9)

The Worker cannot reach the writer Postgres. The PR ingester (`tools/pr_ledger.py` on Julian's `pr-ingest-r9`,
76441df, `.github/workflows/pr-ingest.yml`; the contract is his `docs/pr-ledger-put.md`, "contract 9") pushes per path
the earliest pull request that may still land it into D1: `pr_ledger_c9_rows` (path, filing_at, pr, merged, blob),
state in `pr_ledger_c9_head`, rows of a generation in flight in `pr_ledger_c9_stage` (migration
`0011_pr_ledger_c9.sql`, plus the head's `epoch` in `0012_pr_ledger_epoch.sql`, also created on first use). r8's `pr_ledger_head`/`pr_ledger_stage` (0009), `pr_ledger_paths`
and `pr_ledger_state` (0006) and `pr_ledger` (0003) are no longer read or written (no DROP): r8 rows carry no
`merged`/`blob`, r8's head cannot say "no generation open", and a head seeded under r8 must never vouch for rows without
contract 9's holds. The new head starts unseeded, so the accept reads `pr_ledger_unknown` until the first contract 9
seed completes.

**One release rule, applied by the site.** The sender never turns a hold into "free". Open PRs hold; closed PRs hold
until an operator releases them in the writer store (a reopen voids that release); a merged row (`merged: true`) holds
until the site's usable main has the path at exactly the row's `blob` (`blob` null: the merge deleted the path, and the
main lacks it).

```json
{"action": "pr_ledger_put", "oidc": "<pr-ingest.yml or batch-pr.yml OIDC token on main>",
 "gen": 1766102400000, "part": 0, "parts": 2, "seed": true, "base_gen": null, "final": false, "through_at": null,
 "epoch": 0,
 "rows": [{"path": "proofs/x.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 123, "merged": false, "blob": null},
          {"path": "proofs/m.lean", "filing_at": "2026-12-18T09:00:00.000Z", "pr": 124, "merged": true,
           "blob": "0123456789abcdef0123456789abcdef01234567"},
          {"path": "proofs/y.lean", "filing_at": null, "pr": null, "merged": false, "blob": null}]}
```

- Identity: `pr-ingest.yml@main` (this action ONLY: `verifyWorkflowToken`'s allowed list, lib/ghoidc.ts) or the lanes'
  `batch-pr.yml@main`. Every other action and route refuses a pr-ingest.yml token. 401 without one. 404 while shadow and
  credit are off.
- Probe: `{"probe": true}` and nothing else (beside `action`, `oidc`). Changes nothing; answers the state.
- Invalidate: `{"invalidate": true, "reason": "<^[a-z][a-z0-9-]{0,39}$>"}` and nothing else. One transaction:
  `epoch` + 1 (r5: every chunk prepared before it is refused `stale_epoch`, so a late seed never makes the ledger
  readable again), `seeded = false`, no generation open (its later chunks get 409 `out_of_order`, its staged rows are dropped); `gen`,
  `doneGen`, `through_at` and the rows are kept. Unknown until a later seed's final chunk. Idempotent. The sender sends
  it after any failed or unpublishable cycle.
- 400: any missing or other field than the nine (the eight and `epoch`, an integer >= 0: the answer's `epoch` the sender
  read before preparing the chunk; r5, an addition to contract 9 the sender must send) (beside `action` and `oidc`), wrong types, `final` != (`part ==
  parts-1`), `through_at` missing on the final chunk or set on another, more than 5 min ahead, `base_gen` set on a seed
  or not an integer >= 0 on a delta, bad rows (at most 2000, each path once, exactly `{path, filing_at, pr, merged,
  blob}`; `pr` null exactly when `filing_at` is; `merged` a boolean, true only with a filing; `blob` null or 40
  lowercase hex, set only when `merged`).
- 409 (nothing written). First, any chunk: `epoch` is not the site's: `stale_epoch`. Then in contract 9's order. Chunk 0: `gen` <= the site's gen: `stale_gen`; a delta while not seeded
  (never, or invalidated): `seed_required`; a delta while a generation is in flight (`gen != doneGen`):
  `gen_in_flight`; a delta whose `base_gen` is not `doneGen`: `base_gen`. A later chunk: no generation open, or another
  gen, part, seed, parts or base_gen than the one in flight: `out_of_order`. The same conditions guard the write itself
  (the head's conditional upsert, in the request's one batch): a request that lost a race is answered from the state it
  lost to and writes nothing. (r3 answered `seed_required` for a delta over a generation in flight: the same rule,
  contract 9's code now.)
- **Staged until final (r2 review P1-c; Julian, 19 Dec: compatible with contract 9):** a chunk's rows go to
  `pr_ledger_c9_stage`; the final chunk moves the generation's rows into `pr_ledger_c9_rows` in its own transaction and
  sets `doneGen` = gen, no generation open, and `through_at`: a seed's OWN claim (even an older one: a store reset is
  published as it is), a delta's max(old, its). A seed's final chunk sets `seeded`. Chunk 0 of a new generation drops
  what a generation cut short left staged. Contract 9 upserts at every chunk; since its reader reads unknown while
  `gen != doneGen`, no read can tell the two apart.
- Answer (every 200) `{ok, contract: 9, applied, throughAt, seeded, gen, doneGen, mainSha, epoch}`. `mainSha` is the commit the
  site's index of main describes while that main is **usable** (no sync pending, a 40-hex commit, confirmed within
  **30 min** and not after now, a missing or future `main_observed_at` never usable (r5: no 60 s tolerance); contract 9's `MAIN_USABLE`, whatever the Worker's own index window), else an
  explicit `null`. The sender only logs it.
- The accept reads it in its own D1 statement, after the signature (`ledgerKnown`, `ledgerFiling` in
  lib/acceptshadow.ts, the same SQL `prLedgerRead` runs): `pr_ledger_unknown` unless seeded, `gen == doneGen`,
  `through_at` set and at most 60 min old, `received_at` <= `through_at`, AND the site's main usable (above). Else
  `earlier_pr` when the path's row is a filing at or before the receipt was received: any row with a `filing_at`,
  except a merged row whose blob the usable main (`main_files` at `main_sync.load_gen`) has at the path (blob null: the
  main lacks the path).
- Tests: Julian's 13 vectors (section 11) are `tests/acceptledger9.test.mjs` (a real accept for each read). His r9 sender
  tests (`tests/test_pr_ledger.py`) were run with every FakeSite post and read also answered by this receiver and its
  reader (a local bridge, offline): no difference in any answer, 409, state, row or read.
- Migration numbers: D1 `migrations/submissions/` 0005, 0006, 0009 and 0011 here; 0010 is claude/hz-accept-lane-r7's
  `main_sync_hist`. Shadow stack s2 (shadow-accept r5 + hz-accept-lane r8) holds 0001-0013 in one gap-free sequence:
  r5's 0013 (pr_ledger_epoch) and 0014 (sub_accept_alert) are 0012 and 0013 there; 039/040 are Postgres (another directory and database).

## The final reservation of a path (the cross-lane race, P1 of 19 Dec 13:36Z)

The race: a pull request passed the accepted-hold check (the filing order, `?view=earliest`), the site then credited a
receipt of the same path at acceptance, and the pull request still published: two credit identities for one path. The
fix is one row per path, `sub_path_reserve` (migration `0014_sub_path_reserve.sql`, additive; `ACCEPT_SCHEMA` also
creates it on first use), shared by the accept and every publisher:

- **The accept** (live credit only) refuses `path_reserved` while another holder's publish lease on the path is live,
  in the same statement that decides the credit; credited, it writes the path's row `kind = 'accept'` in the same D1
  batch (one transaction; batches are serialized).
- **Every publisher**, right before its push (`tools/batch_pr.sh` single and group landings, `tools/verdict_one.sh`
  before `git_merge.sh` or the merge API, `tools/backlog_pass.sh` before its merge API call, `tools/site_batch.sh`
  direct landings, `tools/writer_publish.py`'s SolePublisher `final_check` and the durable writer), takes `kind = 'publish'` leases through POST `/api/queue`
  `{action: "path_reserve"}` (`tools/path_reserve.sh`). A path whose accepted receipt is not yet mirrored is refused:
  that path is held (not pushed, not rejected, tried again later), never dropped; nothing is revoked. A site receipt's
  own landing (`path#seq`) is never held by its own acceptance.
- **Ordering.** Whichever of the two writes the row first wins; the other sees it. Accept first: the publisher is
  refused. Lease first: the accept is refused `path_reserved` (the receipt stays `claimed` and lands the normal way).
- **Crash.** A lease is never released by a call. It blocks acceptance until its `expires_at` has passed AND main's
  index (`main_sync`) was observed after it: by then the push is on main (`path_on_main` refuses the accept: honoured)
  or it never happened (released). An accept row stops holding once its mirror is `done`. No path is stuck forever.
- **Switch** `.github/path-reserve` on main (`on` or `on <unix until>`): off, every publisher behaves as before and
  never asks the site; on, a publisher with no answer from the site holds (fails closed). **Turn it on, and apply
  migration 0014, before `OMA_ACCEPT_CREDIT=1`.** With every accept switch off the action answers all ok and writes
  nothing; in the shadow (holds on, credit off, nothing accepted unmirrored) leases are written and the shadow records
  `path_reserved` when contested, which changes no outcome.
- The action takes batch-pr.yml tokens and, for this action only, backlog.yml (the merger's).

## Round 4 (contract 9; Julian's answers of 19 Dec 2026)

- The PR ledger follows contract 9 (above). `path_on_main` is unchanged (Julian: kept as is for now).
- **Would-have-double-credited (go-live gate).** In the shadow, a row that would have been credited at acceptance (its
  first evaluation with `would_credit = 1`, `sub_accept_double.credit_at`) and THEN hits `path_on_main` (main got the
  path with other bytes: a later evaluation of the same receipt refuses it `path_on_main`, or, while its real outcome is
  open, the index of main holds the path with a blob that is not the row's) is recorded once in `sub_accept_double`
  (`double_at`, `double_why`: `path_on_main` or `main_other_bytes`) and counted by `accept_summary` as
  `wouldDoubleCredit` (the first 50 listed in `wouldDoubleCreditRows`). Go-live requires it 0, or each case explained.
  Conservative: another site receipt of the same path landing other bytes before the row's outcome counts too.
- **After go-live a credit is never revoked automatically.** A row credited at acceptance whose path main then holds
  with other bytes keeps its credit and stays on the normal landing path (the mirror sees a conflict), with a red
  ALERT for a person to decide (r5: the RED ALERT below). Nothing in the accept, the mirror actions, the ledger or the summary changes a credit, a queue state
  or points; the double-credit record is bookkeeping on shadow rows only (`mirror_state` NULL).

## Round 3 (Julian's review of claude/shadow-accept-r2 @ a29ee11)

- **The double-credit RED ALERT (Julian, 19 Dec 08:29Z: required before go-live; migration `0013_sub_accept_alert.sql`).**
  Raised, never acted on (no credit revoked, no point removed, the row stays on its normal path), as three things at
  once: a durable row in `sub_accept_alert` (one per receipt and kind), the counters `redAlerts` and `redAlertDrills`
  (and the first 50 in `redAlertRows`) in `accept_summary`, and one log line `ACCEPT_RED_ALERT {json}` per alert in the
  Worker's logs (grep the fixed prefix). Kinds, checked in every accept call: `would_double_credit` (shadow: a
  would-have-double-credited case recorded in that call, above), `credited_on_main` (live: a credited row whose mirror is
  pending while the index's main holds its path with other bytes), `credited_twice` (live: a receipt credited while
  another receipt of the same path is credited too). The drill: the queue's `accept_red_alert_drill {seq}` (the lanes'
  OIDC token, shadow or credit on) forces one `drill` alert (`forced`) for a shadow row, never a credited one, through
  the same row, counter and log line, and credits nothing.
- P1-a pre-state: the lane sends `replacesBlob` (null: a new file, absent at its env_commit; else the blob it replaces,
  `tools/site_batch.sh accept_pre_state`). The accept row's own statement compares it with `main_files` at the loaded
  generation: `pre_state_changed` (a path an earlier PR merged since, a predecessor replaced since), or
  `pre_state_unknown` when not sent.
- P1-b admission at the index's commit: `accept_admit` reads the landing rules (land stop, proof rules, headers, review
  flags, new vs replacement) at the commit `main_state` answered, sent as `admitAt`; the accept refuses `admit_stale`
  unless it is `main_sync.commit_sha` in the same statement. No index commit: `admit` is `no_index_commit`.
- `path_on_main` (found by the accept-mirror-r3 work): main (the site's index, `main_files` at the loaded generation)
  has the path with other bytes: a replacement is never credited at acceptance and stays on the normal landing path
  (`path_landed` counts site receipts only, so a shorter proof over a PR-merged file was credited and the mirror saw a
  conflict forever). Since r5 (r3 review P1-b) the same blob is refused too: any occupant of the path at the index's
  load_gen; a null git_blob is. Not a ledger reason.
- P1-c the ledger: staged rows and the stricter `seed_required` (above; contract 9 names it `gen_in_flight`).
- P1-d re-check mismatches: sent BEFORE the accept (their own call, from the runner's recheck outbox
  `<git dir>/oma-recheck-outbox.jsonl` or `SITE_RECHECK_OUTBOX`, 3 tries, dropped only on HTTP 200, sent again by every
  later landing step and run, in calls of at most 200; r5: the batch job uploads the outbox as the artifact
  `oma-recheck-outbox-<shard>` at its end and the next job pulls every such artifact into its outbox before anything
  else, deleting them once the site took their mismatches, since a hosted runner's disk is gone after the job; a listing
  or download that fails holds every acceptance); a run that saw a mismatch, or a runner whose outbox holds one (or cannot be read), sends
  no acceptance. Matches are sent AFTER the accept (their rows exist then).
- P2: the outcome fill's cursor counts open rows only (`sub_accept_open`); `mirror_pending` reads through
  `sub_accept_mirror_pending`; `accept_summary {days}` reads a window (default 7, at most 90) through `sub_accept_at`;
  the desk's taken view answers a receipt credited at acceptance whatever its age, author or cap (passed); the 60 s
  "none" kept by the holds' check is never kept once `OMA_ACCEPT_CREDIT` has been seen on (D1 `sub_meta
  'accept_credit_on'`, written by the first accept call with it on), and that call and every one for the next 75 s stay
  a shadow, so no isolate's "none" outlives the switch.

## Round 2, live P1s (Julian's review of 08045ec)

- P1-3 holds: the claim's hold and the earliest view's hold apply while credit is on, OR the kill switch is set, OR
  any row is `accepted` with mirror pending (one indexed read; a "none" answer cached 60 s). The documented rollback
  (CREDIT=0, KILL=1, SHADOW=0) keeps every accepted, unmirrored path held.
- P1-4 admission: the lane sends `admit` with each file (`tools/site_batch.sh accept_admit`: the proof rules unchanged
  since its env_commit, main's `-- Credit:`/`-- Source:` lines kept by a replacement, its statement not flagged in
  review, no land audit stop, all against the claim's START). Anything but `"ok"` (or no `admit`, an older lane) is
  refused `not_admitted`.
  For a lane accept (bearer key) the site computes `admit` and `envOnMain` itself and ignores the lane's
  (`lib/acceptadmit.ts`; docs/accept-lane.md "Admission (r7)"); the shadow row carries `admit:<code>`.
- P1-5: a proof whose statement was credited at acceptance waits for it (plan(): kept 15 min) instead of being
  rejected; `site_split.sh split_progress` counts a credited file as progress.
- P1-6 sampler: the checking server's result is kept aside (`v.<i>.hz.json`); a sampled file accepted here too is
  sent to the accept like any other; one the checker here rejects is a mismatch and keeps its place (never rejected
  for it); a timeout or runner fault here leaves the checking server's accept standing; landing-rule rejections
  (already on main, not shorter, headers, size) are not compared. A recheck is marked sent only on HTTP 200.
- P1-7: more than 100 prerequisites is refused `prereqs_too_many` (never truncated).
- Migrations: `0005_sub_accept_fill.sql` (round 2 shadow), `0006_pr_ledger_put.sql` (the r7 ledger). 0004, 0007 and
  0008 are the accept lane's (`0004_sub_lane_rate`, `0007_sub_lane_skip`, `0008_sub_lane_skip2`).

## Mirror actions (tools/accept_mirror.sh, docs/accept-mirror.md on `claude/accept-mirror-r1`)

- `mirror_pending {limit, after?}` (read only): `{ok, more, files: [{seq, path, sha256, gitBlob, content, acceptedAt,
  envCommit, receipt: {record, sig, key_id}}]}`, rows `accepted` with mirror pending, `seq > after`, ascending, at most
  `limit` (default 200, max 2000) and about 8 MB of bodies. A body the files' bucket cannot serve ends the page there
  (`more: true`); a row is never skipped.
- `mirrored {seqs, mirror_sha, already?, lagSeconds?}`: `{ok, updated}`. Sets `mirror_sha`, `mirror_state = 'done'`,
  `mirror_at` on rows still pending. Idempotent; never a credit, a state or points. The lag is logged.
- Both refuse with HTTP 409: `accept_killed` (kill switch: variable or D1 row) or `accept_credit_off`
  (`OMA_ACCEPT_CREDIT` off).

## Round 6 (Julian's P1s of 19 Dec 2026 13:36Z, branch `claude/accept-outbox-audit`)

- **Recheck outbox, no longer best-effort.** `tools/site_batch.sh recheck_outbox_pull` lists the artifacts page by page
  (`per_page=100`, until a page holds fewer than 100; a listing of more than one page is read twice and must agree; more
  than `RECHECK_LIST_PAGES`, default 20, fails closed): the 101st artifact is pulled. An artifact whose download or
  `unzip -p` fails, or that holds a line that is not a result, is NOT recovered: ALERT, every acceptance of the run held,
  never recorded as pulled (so never deleted once the outbox empties), pulled again by the next run. A permanently broken
  artifact therefore holds acceptance until an operator removes it. `.github/workflows/batch-pr.yml` uploads the outbox
  up to 3 times (30 s, then 90 s apart, `overwrite`); each try is `continue-on-error` so the later steps run as before,
  and when all 3 fail the job's last step fails the job with an error annotation and the seqs (log and step summary).
  Tests: `tests/test_site_batch_remote.sh` case 99h (99g adapted to the paged listing).
- **`ACCEPT_ALERT_TWICE` bounded.** Its join order is fixed (CROSS JOIN): the call's seqs, their receipts and queue rows
  by primary key, then only the receipts of the same path (`sub_receipts_path`). Before, without statistics SQLite
  started from `sub_queue_state (state = 'accepted')`: every accepted row ever, on each accept. No migration (the index
  is the store's own). Test: `tests/acceptshadow.test.mjs` checks the plan, with and without `ANALYZE`.
- **Exit criteria: the after-the-fact audit (`tools/accept_audit.py`, SELECTs in `tools/accept_audit.sql`).** The red
  alert alone is not a gate (Codex: no alert for a same-byte external landing, nor for a different-byte landing after the
  outcome fill). The audit reads, per path of an accepted row (live: credited at acceptance; shadow: would have been),
  the credits really recorded and the landings, and fails (exit 1) on any of: `multi_credit` (more than one credit
  identity on the path: receipts credited at acceptance or landed with a credit, merged pull requests in the PR ledger),
  `accepted_no_landing` (older than `--grace-hours`, default 24), `landing_other_bytes`, `external_same_bytes`. Read
  only (SELECTs only, a read-only connection), no network: run it on a SQLite copy of the D1 (`--sqlite`), or print the
  SELECTs (`--sql <check>`), run them with read-only D1 access and audit their JSON (`--d1-json`); the script's header
  says how. **Go-live exit criterion: the audit exits 0 over the trial's rows** (each violation explained by hand
  otherwise), in addition to `redAlerts` 0 and `wouldDoubleCredit` 0 or explained. Tests: `tests/acceptaudit.test.mjs`.
  Its PR side is the PR ledger (`pr_ledger_c9_rows`, one row per path), not the KV credit ledger (lib/ledger.ts).

## Round 7 (Julian's conditions of 19 Dec 2026 for path reservation in shadow; branch `claude/reserve-writers`)

- **Writers of a proof path on main, and where each reserves.** `tools/batch_pr.sh` (batch-pr.yml: single landing,
  group landing), `tools/site_batch.sh` (batch-pr.yml, its lanes and site-gate.yml, called from batch-pr.yml, whose
  OIDC `workflow_ref` is batch-pr.yml's), `tools/verdict_one.sh` (backlog.yml: before `tools/git_merge.sh` and the merge
  API), `tools/writer_publish.py` (backlog.yml, started by the merger), and now `tools/backlog_pass.sh` (backlog.yml: the
  merge API, right before each merge; held, left open with its label, when not reserved or unanswered; fail closed
  when the helper is missing). `tools/git_merge.sh` group pushes carry only requests its slots' `verdict_one.sh`
  reserved first (2700 s leases; a request lives at most its worker's 1200 s). Not proof writers:
  `tools/physics_merge.py` (only `evidence/physics/...` and `content/physics/results.json`), `tools/proposal_vote.py`
  (only `content/proposals/*.json`, `content/papers/*.md`), `tools/review_vote.py`, status-sync.yml (`data/catalog.json`),
  land-audit.yml (`.github/land-audit-stop`). rented-lane.yml pushes nothing. Not covered by code: a maintainer's merge
  by hand in GitHub's interface (verdict.yml credits it): do not merge proof pull requests by hand while the switch is on.
  Tests: `tests/test_backlog_pass_reserve.sh`.
- **The recheck outbox whose 3 uploads all failed is now recorded** (`tools/site_batch.sh --recheck-lost`, the batch
  job's ALERT step): first the site once more (on HTTP 200 the mismatches are on their rows and the kill switch, D1
  `sub_meta 'accept_kill'`, blocks every accept write until an operator removes it), else a tag
  `refs/tags/oma-recheck-lost/<run>-<attempt>-<shard>` holding the outbox (a parentless commit, one file), which every
  later run pulls (`SITE_RECHECK_LOST_REF`) like the artifacts: its mismatches go first and no acceptance is made while
  any is left; a tag that cannot be listed or read holds every acceptance; deleted once the site took them. The step
  still fails the job, and says which record holds the mismatches, or "NOT durable" when neither took them (then send
  them by hand). **Go-live gate: no tag under `refs/tags/oma-recheck-lost/`** (`git ls-remote origin
  'refs/tags/oma-recheck-lost/*'` prints nothing) **and no red "recheck outbox not uploaded" job since the last check.**
  Tests: `tests/test_site_batch_remote.sh` case 103i.
- **The outbox after the reviews of a4ebb677 and 984e3a7** (`tools/site_batch.sh`):
  - *Delivery is the answer, not HTTP 200.* A mismatch leaves the outbox (and an artifact or a lost tag is deleted) only
    when the site's answer is `ok: true`, has `{seq: <its seq>, ok: true}` in `results`, and says `killed: true`
    (`recheck_taken`). The route answers 200 with `ok: false` for a seq it does not know: that record stays, and
    acceptance stays held.
  - *Only well-formed results.* A positive integer `seq`, a boolean `match`, and a string `detail` when there is one
    (`recheck_valid`, as the route checks them). `{"seq": 60}` or `"match": "false"` never enters the outbox, is never
    sent and never goes into a tag. The lost step prints it as an ALERT for an operator.
  - *The lost tags are a hold that every acceptance checks.* `recheck_outbox_pending` lists
    `refs/tags/oma-recheck-lost/*` again on every call, never cached for the run. A tag, or a listing that fails, means
    no acceptance.
  - *Fail closed.* The ALERT step runs before the restarts. A lane is restarted only when that step was skipped or kept a
    durable record. When neither the site nor the tag took the mismatches, the records themselves are printed in the
    step's log (`ALERT recheck lost record: ...`), and the job fails without restarting.
  - *Every accepting lane.* The artifacts of all 6 site lanes (`site-0`..`site-5`) are pulled. The split's land job and
    the gate's workers (site-gate.yml) set the same outbox, artifacts and lost tags, and keep their own outbox with
    `--recheck-lost` before any restart.
  - *Retiring a tag the site can never take* (a seq it does not know, or `OMA_ACCEPT_SHADOW=0`, which answers 404 to
    every send). This is never automatic. An operator who has read the tag's file runs
    `RECHECK_RETIRE_CONFIRM=<tag> REPO=<owner/repo> GH_TOKEN=... SITE_RECHECK_LOST_REF=refs/tags/oma-recheck-lost bash tools/site_batch.sh --recheck-retire <tag> "<reason, 10+ characters>"`.
    The tag's commit is kept as `refs/tags/oma-recheck-retired/<name>`, with the reason and the time in its message (that
    record is never deleted), and only then is the lost tag deleted. The command prints what the tag held. An artifact
    that cannot be read is never deleted by the lanes: an operator deletes it by hand after reading it, and says so in
    the go-live notes.
  - Tests: `tests/test_site_batch_remote.sh` case 103i (9)-(14), `tests/test_recheck_outbox_workflows.py`.
- **The pending-recheck obligation, written first** (Julian Ibarz + Codex on 0f1a254, P1: when the kill row and the lost
  tag both failed to write, a fresh lane held nothing; the accept lane read the site's gate only). The moment a GitHub
  lane finds a mismatch it writes it to its outbox, then a tag `refs/tags/oma-recheck-lost/<run>-<attempt>-<job>-p<seq>`
  (the lost tags' form, its one file the mismatch), and only then sends it (`tools/site_batch.sh recheck_pending_mark`).
  Every GitHub lane holds on it as on a lost tag and its pull sends the mismatch first; the accept lane holds on it too
  (`tools/accept_lane.py recheck_hold`: before every claim and every `accept`; a listing that fails holds). It is deleted
  only once the site confirmed the mismatch (its kill switch is set then). A mark that cannot be written is an ALERT
  (that run holds anyway); the lost step now pushes the lost tag **before** it asks for the kill row, and its ALERT says
  how many obligations were kept. The go-live gate above (no tag under `refs/tags/oma-recheck-lost/`) covers them.
  Tests: `tests/test_site_batch_remote.sh` case 103j, `tests/test_accept_lane.sh` case 23.
