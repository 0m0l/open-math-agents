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
- **Bounded outcome fill (S1).** Each accept call fills the real outcome of at most 200 open rows, from a cursor
  (`sub_accept_fill`), so rows open for long never stall the rest.
- **Indexes (P1-8).** `sub_accept_mirror_pending` (rows credited, mirror pending); `accept_summary` counts every
  pending row and its oldest through it, and the lag of the newest 5000 mirrored rows.
- Migration `0005_sub_accept_fill.sql` (0004 is the hz-accept-lane branch's `0004_sub_lane_rate`).

## PR ledger bridge (`pr_ledger_put`)

The Worker cannot reach the writer Postgres. The PR ingester (`tools/pr_ledger.py`, `.github/workflows/pr-ingest.yml`)
pushes the earliest OPEN pull request per path into D1: table `pr_ledger_g`, one complete GENERATION at a time
(migration `0006_pr_ledger_gen.sql`; also created on first use). The old `pr_ledger` table (0003) is no longer read.

```json
{"action": "pr_ledger_put", "oidc": "<pr-ingest.yml or batch-pr.yml OIDC token on main>", "through_at": "2026-12-18T21:00:00Z",
 "seed": {"gen": "2026-12-18T20:00:00Z", "final": false},
 "rows": [{"path": "proofs/x.lean", "filing_at": "2026-12-18T10:00:00Z", "pr": 123},
          {"path": "proofs/y.lean", "filing_at": null, "pr": null, "merged_at": "2026-12-18T20:55:00Z"}]}
```

- Identity: the PR ingester's `pr-ingest.yml@main` token (taken for this action ONLY: `verifyWorkflowToken`'s
  allowed list, lib/ghoidc.ts) or the lanes' `batch-pr.yml@main`. Every other action and route refuses a pr-ingest.yml
  token. 401 without one.
  404 while shadow and credit are off. 400 for a bad body; 409 `pr_ledger_not_seeded` (a delta before any complete
  seed) or `pr_ledger_seed_stale` (a seed whose `gen` is not above the complete one).
- Seed (review P1-1): a full sweep is sent as chunks with the same `seed.gen` (`[A-Za-z0-9_.:-]{1,64}`, compared as a
  string, so it must increase: an ISO time works) and `final: false`, then the last chunk with `final: true`. Until the
  final chunk lands, nothing of that generation is read and `through_at` does not move; the final chunk makes the
  generation current and sets `through_at`. Chunks and deltas each hold at most 2000 rows, each path once.
- Delta (no `seed`): refused before the first complete seed. Applied to the current generation (and to a seed still
  open, so a sweep running meanwhile misses nothing). `through_at` never decreases. A row replaces the path's row only
  when this put's `through_at` is later.
- `filing_at` null: no open pull request on that path now. `merged_at` (review P1-2): the PR merged at that time. The
  row stays a barrier (`pr_merged_unsynced`) until the site's index of main has passed the merge (`main_sync`: no sync
  pending, observed commit = commit, observed at least 60 s after `merged_at`); a later put cannot clear it earlier.
- Read inside the accept's own D1 statement (after the signature check): `pr_ledger_unknown` when no generation is
  complete, `through_at` is more than 60 min old, the receipt has no `received_at`, or `received_at` is later than
  `through_at` (freshness is not coverage); `earlier_pr` when an open PR on the path was filed at or before the receipt.
- Answer: `{ok, applied, throughAt, gen, seeded}`. `applied` counts rows actually changed.

## Round 2, live P1s (Julian's review of 08045ec)

- P1-3 holds: the claim's hold and the earliest view's hold apply while credit is on, OR the kill switch is set, OR
  any row is `accepted` with mirror pending (one indexed read; a "none" answer cached 60 s). The documented rollback
  (CREDIT=0, KILL=1, SHADOW=0) keeps every accepted, unmirrored path held.
- P1-4 admission: the lane sends `admit` with each file (`tools/site_batch.sh accept_admit`: the proof rules unchanged
  since its env_commit, main's `-- Credit:`/`-- Source:` lines kept by a replacement, its statement not flagged in
  review, no land audit stop, all against the claim's START). Anything but `"ok"` (or no `admit`, an older lane) is
  refused `not_admitted`.
- P1-5: a proof whose statement was credited at acceptance waits for it (plan(): kept 15 min) instead of being
  rejected; `site_split.sh split_progress` counts a credited file as progress.
- P1-6 sampler: the checking server's result is kept aside (`v.<i>.hz.json`); a sampled file accepted here too is
  sent to the accept like any other; one the checker here rejects is a mismatch and keeps its place (never rejected
  for it); a timeout or runner fault here leaves the checking server's accept standing; landing-rule rejections
  (already on main, not shorter, headers, size) are not compared. A recheck is marked sent only on HTTP 200.
- P1-7: more than 100 prerequisites is refused `prereqs_too_many` (never truncated).
- Migrations: `0005_sub_accept_fill.sql` (round 2 shadow), `0006_pr_ledger_gen.sql` (ledger generations). 0004 is
  left to the hz-accept-lane branch (`0004_sub_lane_rate`).

## Mirror actions (tools/accept_mirror.sh, docs/accept-mirror.md on `claude/accept-mirror-r1`)

- `mirror_pending {limit, after?}` (read only): `{ok, more, files: [{seq, path, sha256, gitBlob, content, acceptedAt,
  envCommit, receipt: {record, sig, key_id}}]}`, rows `accepted` with mirror pending, `seq > after`, ascending, at most
  `limit` (default 200, max 2000) and about 8 MB of bodies. A body the files' bucket cannot serve ends the page there
  (`more: true`); a row is never skipped.
- `mirrored {seqs, mirror_sha, already?, lagSeconds?}`: `{ok, updated}`. Sets `mirror_sha`, `mirror_state = 'done'`,
  `mirror_at` on rows still pending. Idempotent; never a credit, a state or points. The lag is logged.
- Both refuse with HTTP 409: `accept_killed` (kill switch: variable or D1 row) or `accept_credit_off`
  (`OMA_ACCEPT_CREDIT` off).
