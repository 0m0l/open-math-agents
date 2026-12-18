# Credit at hz1 acceptance (lib/acceptshadow.ts)

Status: every switch is OFF by default (cloudflare.config.ts declares them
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

## PR ledger bridge (`pr_ledger_put`)

The Worker cannot reach the writer Postgres (`merger_handoff.pr_ingest_pending`). A job that can pushes the earliest
OPEN pull request per path into D1 (table `pr_ledger`, migration `0003_pr_ledger.sql`; also created on first use).

```json
{"action": "pr_ledger_put", "oidc": "<batch-pr.yml OIDC token on main>", "through_at": "2026-12-18T21:00:00Z",
 "rows": [{"path": "proofs/x.lean", "filing_at": "2026-12-18T10:00:00Z", "pr": 123},
          {"path": "proofs/y.lean", "filing_at": null, "pr": null}]}
```

- Same OIDC identity check as every lane action (no new secret). 401 without it. 404 while shadow and credit are off.
- `through_at`: the sender's view of the ledger is complete through this time. Not more than 5 min ahead of now.
  Kept in `sub_meta 'pr_ledger_through'`, never decreasing.
- `rows`: at most 2000, each path once. `filing_at` null means no open pull request on that path now (a PR closed or
  merged). A row replaces the path's old one only when this put's `through_at` is later than the row's.
- The ledger is read as complete: a path with no row has no open pull request. The first put must carry every path with
  an open PR; later puts may carry only the paths that changed.
- Answer: `{ok, applied, throughAt}`.
- The accept reads it as unknown (`pr_ledger_unknown`, never credited) while `through_at` is unset or more than 60 min
  behind now; else `earlier_pr` when the path's open PR was filed at or before the receipt was received.

The sender is `tools/pr_ledger_push.py` (batch-pr.yml job `pr_ledger`, lane `ledger`, repository variable
`SITE_PR_LEDGER`): the complete set every 10 minutes, in chunks that keep the ledger unknown until the last one is in.
It needs the PR ingester to fill `merger_handoff.pr_ingest_pending` (empty on 18 Dec 2026: the ingester was not
running). Go-live order: `docs/accept-live-runbook.md`.

## Mirror actions (tools/accept_mirror.sh, docs/accept-mirror.md)

- `mirror_pending {limit, after?}` (read only): `{ok, more, files: [{seq, path, sha256, gitBlob, content, acceptedAt,
  envCommit, receipt: {record, sig, key_id}}]}`, rows `accepted` with mirror pending, `seq > after`, ascending, at most
  `limit` (default 200, max 2000) and about 8 MB of bodies. A body the files' bucket cannot serve ends the page there
  (`more: true`); a row is never skipped.
- `mirrored {seqs, mirror_sha, already?, lagSeconds?}`: `{ok, updated}`. Sets `mirror_sha`, `mirror_state = 'done'`,
  `mirror_at` on rows still pending. Idempotent; never a credit, a state or points. The lag is logged.
- Both refuse with HTTP 409: `accept_killed` (kill switch: variable or D1 row) or `accept_credit_off`
  (`OMA_ACCEPT_CREDIT` off).
