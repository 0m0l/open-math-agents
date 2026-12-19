# Credit at hz1 acceptance (lib/acceptshadow.ts)

Status: on a branch (`claude/shadow-accept-r1`). Every switch is OFF by default (cloudflare.config.ts declares them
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

## PR ledger bridge (`pr_ledger_put`): Julian's r7 contract

The Worker cannot reach the writer Postgres. The PR ingester (`tools/pr_ledger.py` on Julian's `pr-ingest-r7`,
`.github/workflows/pr-ingest.yml`) pushes per path the earliest OPEN pull request into D1 (`pr_ledger_paths`, state in
`pr_ledger_state`; migration `0006_pr_ledger_put.sql`, also created on first use). The old `pr_ledger` (0003) is unused.

```json
{"action": "pr_ledger_put", "oidc": "<pr-ingest.yml or batch-pr.yml OIDC token on main>",
 "gen": 1766102400000, "part": 0, "parts": 2, "seed": true, "final": false, "through_at": "2026-12-18T21:00:00.000Z",
 "rows": [{"path": "proofs/x.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 123},
          {"path": "proofs/y.lean", "filing_at": null, "pr": null}]}
```

- Identity: `pr-ingest.yml@main` (this action ONLY: `verifyWorkflowToken`'s allowed list, lib/ghoidc.ts) or the lanes'
  `batch-pr.yml@main`. Every other action and route refuses a pr-ingest.yml token. 401 without one. 404 while shadow and
  credit are off.
- Probe: no `gen`/`part`/`parts`/`seed`, `rows: []`, `final: false`. Changes nothing; answers the state.
- A generation: `gen` integer, strictly increasing; chunks `part` 0..`parts`-1; `final` must equal `part == parts-1`
  (else 400). `seed: true` (the same on every chunk of a gen) carries every path ever recorded, with nulls.
  - Chunk 0 needs `gen` > the site's gen, else 409 `stale_gen`.
  - A later chunk needs the same gen, the next part, the same seed (and the same parts), else 409 `out_of_order`.
  - A delta (`seed: false`) before the site is seeded: 409 `seed_required`.
- Rows (at most 2000, each path once; `pr` null exactly when `filing_at` is) are upserted as sent: no through_at rule.
- The FINAL chunk only: a seed sets `seeded`; then `through_at` = max(old, its through_at). Earlier chunks' through_at
  is ignored.
- Answer `{ok, applied, throughAt, seeded, gen, mainSha?}`. `mainSha` is the commit the site's index of main describes
  (main_state's, no sync pending): the ingester releases a merged PR's paths once its merge is in it, else 45 min after
  the merge (review P1-2 is held on the ingester's side; the site no longer takes `merged_at`).
- The accept reads it in its own D1 statement, after the signature: `pr_ledger_unknown` unless seeded, `through_at`
  set and at most 60 min old, and `received_at` <= `through_at`; else `earlier_pr` when the path's open PR was filed at
  or before the receipt was received.
- Turn-on order: this branch (shadow-accept-r2) deployed, then Julian's migration 040 applied (writer Postgres,
  `supabase/pending-review/`; 039 untouched), then r7 landed on main, then `.github/pr-ingest` = `shadow`.
- Migration numbers: D1 `migrations/submissions/` 0005 and 0006 here; 0004, 0007 and 0008 are the accept lane's;
  039/040 are Postgres (another directory and database).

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
