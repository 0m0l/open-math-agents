# GET /api/ledger-status

A public, read-only status page for reviewers: the PR ledger's seed state and read gate, the accept switches, the last
hour of accepts, and the allowlisted fields of two snapshots that GitHub jobs write. No auth, GET only,
`Cache-Control: public, max-age=30`, CORS `*` (the 503 too). Code: `app/api/ledger-status/route.ts`,
`lib/ledgerstatus.ts`. Test: `tests/ledgerstatus.test.mjs`.

**Cached 30 s by the Worker** (`cachedJSON("ledger-status:v1", 30, ...)`, as `/api/queue`: the isolate, then the data
centre's Cache API), under one key that ignores the URL: a query string (`?_=N`) does not bypass it. The D1 reads run at
most once per 30 s per data centre; `now` says when the answer was read.

It runs a few point SELECTs on D1 and never writes or creates anything. The **ledger state** (the head, `main_sync` and
the gate's answer) is **one statement**, so `ledger_known` and the interval it vouches for come from the same snapshot;
if that read fails, `ledger`, `main` and the interval are `null` and the gate answers `{known: false, reason:
"unreadable"}` (fail closed). `known` is never true without both `receipts_from` and `receipts_through`. Every other part
is its own read: a missing table or a read error makes **that part** `null`. Never shown: leases, claims, tokens, OIDC
data, addresses, the head's `op`, the kill row's detail, sync ids, any env value other than the switch booleans and the
Worker's version id, or any text a job stored (snapshots: allowlisted fields only, below).

**Meaning, not spelling.** Every string shown is either one of a fixed set or a strict time; nothing stored is
truncated and passed on. `ledger.invalid_reason` is one of the reasons the writers produce (`tools/pr_ledger.py`'s
invalidate reasons and the Worker's `contract-11`: `no-complete-sweep, not-caught-up, hidden, rewind-hold,
claim-before-coverage, no-usable-main, main-behind, main-not-descendant, main-unverified, main-rewound, deadline,
throttled, budget, store-unreadable, no-040, run-aborted, step-failed, publish-failed, epoch-rewound, refused,
contract-11`), any other value `"other"`. Every time (`ledger.*_at`, `main.synced_at` / `observed_at`, `switches.kill.at`,
`receipts_from` / `receipts_through`, the snapshots' times) is strict ISO 8601
(`YYYY-MM-DDTHH:MM[:SS[.fff]]` and `Z` or an offset) or `null`.

## Fields

| key | source | meaning |
| --- | --- | --- |
| `now` | | the Worker's clock (ISO) |
| `worker.contract` | `PR_LEDGER_CONTRACT` | the receiver's contract (12) |
| `worker.version_id` | version metadata binding `CF_VERSION_METADATA` | the deployed Worker version; `null` while no such binding is configured (none today) |
| `ledger` | `pr_ledger_c9_head` (k = 1) | the head's columns that exist: `epoch, gen, done_gen, c12_gen, seeded, next_part, gen_parts, gen_seed, gen_base, from_at, through_at, invalid_reason, invalid_at, updated_at`; plus `contract`, `seeded_c12` (seeded, `c12_gen` = `done_gen`) and `idle` (`gen` = `done_gen`, no part in flight). `null`: no head, or the ledger state unreadable |
| `ledger_known` | `ledgerKnown` (the accept's own SQL) | `{known, reason, receipts_from, receipts_through}`, see below |
| `switches.accept_shadow` / `accept_credit` / `accept_kill_env` | `OMA_ACCEPT_SHADOW` / `OMA_ACCEPT_CREDIT` / `OMA_ACCEPT_KILL` | booleans as the Worker reads them |
| `switches.kill` | `sub_meta` `accept_kill` | `{present, at}`; `null`: unreadable (the accept itself then treats it as killed) |
| `switches.path_reserve` | as `POST /api/queue {action: "path_reserve"}` reads it | `{required, active, unmirrored}`: required while CREDIT or KILL is on or a row credited at acceptance is not mirrored (`unmirrored`, unreadable counts as true); `active` (leases written) while required or SHADOW is on. `null`: no D1 binding |
| `would_credit_last_hour` | `sub_accept` by `accepted_at` (index `sub_accept_at`), `sub_accept_alert` (index `sub_accept_alert_at`) | `{since, accepted, would_credit, credited, would_double_credit_alerts}`: rows accepted in the last hour, those with `would_credit = 1`, those credited at acceptance (`mirror_state` set), and the hour's `would_double_credit` alerts (`null` if unreadable) |
| `sender` | `sub_meta` `sender_status` | the sender's snapshot, allowlisted fields only (below); `null`: none |
| `credit_check` | `sub_meta` `credit_check_last` | the last credit check, allowlisted fields only (below); `null`: none |
| `main` | `main_sync` (k = 1, the same read as `ledger`) | `{commit, synced_at, observed_at, loading, usable}`; `usable`: complete, observed within 30 min |

### `ledger_known`

The accept's read gate evaluated **now** with the very SQL the accept runs (`lib/acceptshadow.ts` `ledgerKnown`: seeded
by contract 12 with `c12_gen` = `done_gen`, no generation in flight, `through_at` within 60 min, `from_at` set, the
receipt received in `[from_at, through_at]`, the site's main usable within 30 min), for a receipt received at the head's
`through_at`, the latest one the ledger can vouch for. So `known: true` means a receipt received between
`receipts_from` and `receipts_through` reads known right now; a receipt received after `receipts_through` reads unknown
until the sender's next delta moves `through_at`.

`reason` is `ok` when known, else the first condition that fails, in the SQL's order: `no_head`, `not_seeded`,
`c12_gen_not_done_gen`, `gen_in_flight`, `no_through_at`, `through_at_stale`, `no_from_at`, `through_before_from`,
`main_unusable`; `unreadable` when a read failed; `closed` if the SQL says no while every condition read as met.

## Snapshots written by GitHub jobs

The Worker never writes these. A job stores each as JSON in D1 `sub_meta` (`INSERT ... ON CONFLICT (k) DO UPDATE SET
v = excluded.v`), with its own `updated_at`. The page shows **only the fields listed here** that the stored object has,
each reduced to its kind; every other field is dropped, and no stored text is ever shown:

| kind | shown as |
| --- | --- |
| time | a strict ISO 8601 string, else `null` |
| boolean | a JSON `true`/`false` only (`"false"` reads `null`) |
| integer / count | a safe integer (a count: non-negative; an array reads as its length), else `null` |
| code | one of the field's set (below); any other non-null value reads `"other"` |
| codes | an array of codes (at most 20), each as above |

Fields of both: `updated_at` (time), `red` (boolean), `error` (code), `errors` (codes). A job writes an error as one of
its codes, never an upstream message: a psql or HTTP error text, or a token-shaped string, reads `"other"`.

- credit check codes (`CREDIT_CHECK_ERROR_CODES`): `since_invalid, award_stats_unreadable, award_log_empty,
  award_log_unreadable, award_log_unmarked, award_log_incomplete, d1_unreadable, d1_rows_partial, d1_window_empty,
  input_off_shape`
- sender codes (`SENDER_ERROR_CODES`): `github_unreadable, no_finished_run, job_log_unreadable, exit_code_unknown,
  owed_doubts_unreadable, last_run_unreadable, writer_store_unreadable, writer_store_columns_missing`

(`tools/status_snapshot.py` stores exactly these codes, never text; docs/credit-check-cron.md says when each is written.
Any code makes the snapshot `red`.) A value that is not JSON reads `{"error": "unparsable"}`, one that is not an object `{"error":
"not_an_object"}`, one over 64,000 characters `{"error": "too_large", "chars": n}`.

`sender_status` (the PR ingest sender, from the writer database):

```json
{
  "updated_at": "ISO time of the snapshot",
  "rewind_hold": false,
  "caught_up_through": "ISO",
  "from_sweep": "ISO",
  "caught_up_sweep": "ISO",
  "last_run": { "at": "ISO", "exit_code": 0, "owed_doubts": [] }
}
```

Shown: `rewind_hold` (boolean), `caught_up_through`, `from_sweep`, `caught_up_sweep` (times), `last_run` `{at` (time),
`exit_code` (integer), `owed_doubts` (its count), `error` (code)`}`.

`credit_check_last` (`tools/credit_check.py`, which reads D1 and the credit store; "bad" as defined by the reviewers'
SQL: per receipt exactly one `new` award, and per path exactly one):

```json
{
  "updated_at": "ISO time of the run",
  "since": "ISO start of the window checked",
  "rows_checked": 0,
  "bad_count": 0,
  "bad": [ { "scope": "receipt | path", "path": "proofs/x.lean", "seq": 0, "expected": 1, "actual": 0 } ],
  "awards_last_hour": 0,
  "red": false,
  "error": null
}
```

Shown: `since` (time), `rows_checked`, `bad_count`, `awards_last_hour`, `notes` (counts). The `bad` rows themselves are
not shown (only `bad_count`); the job's own log has them.

`red` is true whenever `bad_count > 0` or any store read failed (`error` then says which): a failed read is never
reported as "0 bad". A missing award counts only once the receipt's landing and credit are no longer pending.
