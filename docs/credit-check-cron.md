# Credit check every 15 minutes

`.github/workflows/credit-check.yml` runs `tools/status_snapshot.py` every 15 minutes (and on `workflow_dispatch`, with
an optional `since`). It writes the two snapshots `GET /api/ledger-status` passes through
([ledger-status.md](ledger-status.md)): D1 `sub_meta` keys `credit_check_last` and `sender_status`.

## What it does

- **credit** — `tools/credit_check.py`'s own check (its `D1_SQL`, `awards_sql`, `load_awards`, `run_check`, imported,
  not changed) over `[since, now)`. D1 is read through the Cloudflare D1 HTTP API, and the award log
  (`public.oma_credit_awards`, 041) through `psql -1` in a `READ ONLY` transaction. "Bad" is the reviewers' definition:
  per receipt exactly one `new` award with its `receipt_seq`, and per path exactly one. A missing award counts only
  once the landing and the credit are no longer pending (`queued`/`claimed`, or landed/accepted with the credit not yet
  `ok`/`refused`, for example `owed` until the site lane's claim closes). Pending rows are not bad. **Red** means a bad
  or unknown row, or any failed read. When a read fails, `rows_checked` and `bad_count` are `null` and `error` names
  the read; a failed read is never written as "0 bad". `bad[]` is cut to stay under 60,000 characters, and
  `bad_count` keeps the full count. `awards_last_hour` counts the log's non-`shorter` awards created in the last hour.
- **sender** — reads `rewind_hold`, `caught_up_through`, `from_sweep` and `caught_up_sweep` from
  `merger_handoff.pr_ingest_ledger` (writer database, `READ ONLY`). It takes `last_run` from the newest
  `pr-ingest.yml` run on main whose `next` job has finished:
  - `at`: the ledger job's end time.
  - `exit_code`: the exit code that job prints (`PR ledger: next run in …s (exit 'N')`, or rc 6's own line).
  - `owed_doubts`: the invalidates `tools/pr_ledger.py` reports as unacknowledged at the end of the run
    (`ALERT PR ledger: the invalidate (<reason>) was not acknowledged`).
  
  A field that cannot be read is `null`, with a note in `error`.
- **The one write** — `INSERT INTO sub_meta (k, v) VALUES (?, ?) ON CONFLICT (k) DO UPDATE SET v = excluded.v`, only for
  those two keys. It runs even when the check is red, and then the job fails. Nothing else is written: no
  `sub_accept`, no award, no credit, no point.
- **Job summary** — a few lines you can paste into Discord: RED/GREEN, bad count, rows checked, pending count,
  awards in the last hour, the first bad rows, and the sender's line.

Exit codes of `tools/status_snapshot.py`: 0 green and written, 1 red and written, 3 the write failed.

## Secrets and variables

| name | kind | status |
| --- | --- | --- |
| `CLOUDFLARE_API_TOKEN` | secret | existing (deploy-cloudflare.yml; needs D1 read and write on `oma-submissions`) |
| `OMA_WRITER_PG_URL`, `OMA_WRITER_PG_CA_PEM` | secret, variable | existing (pr-ingest.yml) |
| `OMA_CREDIT_PG_URL` | secret | **new**: a read-only login on the credit store (the Supabase Postgres behind `lib/db.ts`) |
| `OMA_CREDIT_PG_CA_PEM` | variable | **new, optional**: that endpoint's root CA (Supabase's), PEM |
| `CREDIT_CHECK_SINCE` | variable | **new, optional**: a fixed window start (ISO UTC, for example the credit go-live); default is the last 24 h |

Until `OMA_CREDIT_PG_URL` is set, every run is red with `error: "credit store not configured"`. That is on purpose.

A read-only login for the credit store is for the owner to review and apply; it is not applied here. RLS is on for
`oma_credit_awards`, and without a policy a login other than the owner reads **zero rows**. The job refuses that case
(it is red with "the award log reads empty").

```sql
create role oma_credit_check login password '<generated>';
alter role oma_credit_check set default_transaction_read_only = on;
grant usage on schema public to oma_credit_check;
grant select on public.oma_credit_awards to oma_credit_check;
create policy oma_credit_check_read on public.oma_credit_awards for select to oma_credit_check using (true);
```

## Notes

- Each run reads all of `sub_accept`: the window's `COALESCE(...)` cannot use `sub_accept_at`. Expect about 96 full
  reads a day.
- In `sender_status`, `from_sweep` and `caught_up_sweep` are sweep **numbers** (bigint columns in 040), even though
  ledger-status.md's example shows them as ISO. They are stored as read. `sender_status` also has an `error` key, which
  is `null` or a note about what could not be read.
- Tests: `python3 -I tests/test_status_snapshot.py` (stubbed reads; no network, no database).
