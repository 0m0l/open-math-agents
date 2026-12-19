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

## Shadow numbers

`sub_accept` per receipt: `would_credit`, `would_credit_sans_ledger` (the same with the PR ledger's reasons,
`earlier_pr` and `pr_ledger_unknown`, left out) and `refuse_reason` (ALL reasons, comma-joined). The view
`sub_accept_vs_outcome` adds the real outcome, `agree` and `agree_sans_ledger`. The queue's `accept_summary` reports
both agreements, disagreements by reason and the mirror lag.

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

## PR ledger bridge (`pr_ledger_put`): Julian's pr-ingest r8 contract

The Worker cannot reach the writer Postgres. The PR ingester (`tools/pr_ledger.py` on Julian's `pr-ingest-r8`,
`.github/workflows/pr-ingest.yml`; the contract is his `docs/pr-ledger-put.md`) pushes per path the earliest OPEN pull
request into D1 (`pr_ledger_paths`; state in `pr_ledger_head`, rows of a generation in flight in `pr_ledger_stage`:
migration `0009_pr_ledger_r8.sql`, also created on first use). `pr_ledger_state` (0006) and `pr_ledger` (0003) are unused.

```json
{"action": "pr_ledger_put", "oidc": "<pr-ingest.yml or batch-pr.yml OIDC token on main>",
 "gen": 1766102400000, "part": 0, "parts": 2, "seed": true, "base_gen": null, "final": false, "through_at": null,
 "rows": [{"path": "proofs/x.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 123},
          {"path": "proofs/y.lean", "filing_at": null, "pr": null}]}
```

- Identity: `pr-ingest.yml@main` (this action ONLY: `verifyWorkflowToken`'s allowed list, lib/ghoidc.ts) or the lanes'
  `batch-pr.yml@main`. Every other action and route refuses a pr-ingest.yml token. 401 without one. 404 while shadow and
  credit are off.
- Probe: `{"probe": true}` and nothing else. Changes nothing; answers the state.
- 400: any other field than the eight (beside `action` and `oidc`), wrong types, `final` != (`part == parts-1`),
  `through_at` missing on the final chunk or set on another, more than 5 min ahead, `base_gen` set on a seed or not an
  integer >= 0 on a delta, bad rows (at most 2000, each path once, exactly `{path, filing_at, pr}`, `pr` null exactly
  when `filing_at` is).
- 409 (nothing written), in this order: chunk 0 with `gen` <= the site's gen: `stale_gen`; a later chunk of another
  gen, part, seed, parts or base_gen than the one in flight: `out_of_order`; a delta before the site is seeded:
  `seed_required`; **a delta's chunk 0 while a generation is in flight (`gen != doneGen`): `seed_required`** (r2 review
  P1-c; stricter than r8's section 4, which the r8 sender meets: it seeds after any 409); a delta whose `base_gen` is not
  `doneGen`: `base_gen`.
- **Staged (r2 review P1-c):** a chunk's rows go to `pr_ledger_stage`; the final chunk moves the generation's rows into
  `pr_ledger_paths` in its own transaction, then a seed sets `seeded`, `through_at` = max(old, its through_at),
  `doneGen` = gen. Chunk 0 of a new generation drops what a generation cut short left staged. One `json_each` insert
  per chunk.
- Answer `{ok, applied, throughAt, seeded, gen, doneGen, mainSha}`. `mainSha` is the commit the site's index of main
  describes, only while usable (no sync pending, a 40-hex commit, observed within the index's max age and not ahead of
  now), else null: the ingester releases a merged PR's paths once its merge is in it.
- The accept reads it in its own D1 statement, after the signature: `pr_ledger_unknown` unless seeded, no generation
  in flight (`gen == doneGen`), `through_at` set and at most 60 min old, and `received_at` <= `through_at`; else
  `earlier_pr` when the path's open PR was filed at or before the receipt was received.
- Checked against r8 (fef77c27): r8's own sender tests (`tests/test_pr_ledger.py`) run with every FakeSite post also
  answered by this receiver (a local bridge, no network): no difference in any answer, 409, state or row.
- Migration numbers: D1 `migrations/submissions/` 0005, 0006 and 0009 here; claude/hz-accept-lane-r6 (e9c582d, built
  on a29ee11) holds 0002-0008 in one sequence (0007 sub_lane_skip, 0008 sub_lane_skip2), so 0009 is the next free;
  the accept lane's r7 took 0010 (main_sync_hist). Shadow stack s1 (this branch, shadow-accept r3 + hz-accept-lane r8)
  holds 0001-0010 in one gap-free sequence;
  039/040 are Postgres (another directory and database).

## Round 3 (Julian's review of claude/shadow-accept-r2 @ a29ee11)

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
  conflict forever). The same blob is not refused; a null git_blob is. Not a ledger reason.
- P1-c the ledger: staged rows and the stricter `seed_required` (above).
- P1-d re-check mismatches: sent BEFORE the accept (their own call, from the runner's recheck outbox
  `<git dir>/oma-recheck-outbox.jsonl` or `SITE_RECHECK_OUTBOX`, 3 tries, dropped only on HTTP 200, sent again by every
  later landing step and run); a run that saw a mismatch, or a runner whose outbox holds one (or cannot be read), sends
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
