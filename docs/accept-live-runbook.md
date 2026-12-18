# Credit at hz1 acceptance: go-live runbook

Status: everything below is OFF until its step is done. Nothing goes live without Julian's approval of this branch
(`claude/accept-live-r1`) and the owner's go. Background: `docs/accept-at-hz1.md` (the site side), `docs/accept-mirror.md`
(the mirror), `tools/pr_ledger_push.py` (the PR ledger sender).

Links used below:

- Actions variables: https://github.com/lefttosolve2/open-math-agents/settings/variables/actions
- Deploy workflow: https://github.com/lefttosolve2/open-math-agents/actions/workflows/deploy-cloudflare.yml
- batch-pr workflow: https://github.com/lefttosolve2/open-math-agents/actions/workflows/batch-pr.yml
- D1 database `oma-submissions` (id `6492f234-f041-4a5a-8e0b-9182b8819410`, account `53a1c594a629cbe458d0e0c26091eae3`):
  Cloudflare dashboard, Storage & Databases, D1, `oma-submissions`, Console.

## How the switches reach production

- **Worker variables** (`OMA_ACCEPT_*`, `OMA_HZ1_RECEIPT_KEYS`) are declared in `cloudflare.config.ts`. The deploy
  (`deploy-cloudflare.yml`, on every push to main that touches it, and hourly at :07) runs
  `npx vite build && npx cf deploy --mode production --force`. `--force` replaces any variable set in the dashboard, so
  **a variable is changed only by a commit to `cloudflare.config.ts` on main**, followed by a deploy (automatic, or
  "Run workflow" on the deploy workflow page). A dashboard edit lasts until the next deploy at most. Secrets are not
  touched by the deploy; none is needed here (the receipt key is public).
- **Lane variables** are GitHub Actions repository variables (link above), or
  `gh variable set NAME -R lefttosolve2/open-math-agents --body VALUE`. They take effect at the next job that reads them.
- **D1** changes (migrations, the kill row) are SQL on `oma-submissions`: the dashboard Console, or
  `npx wrangler d1 execute oma-submissions --remote --command "..."` / `--file ...` with `CLOUDFLARE_API_TOKEN`
  (D1: Edit) and `CLOUDFLARE_ACCOUNT_ID=53a1c594a629cbe458d0e0c26091eae3`.

| Switch | Where | Default | Meaning |
|---|---|---|---|
| `OMA_ACCEPT_SHADOW` | Worker (`cloudflare.config.ts`) | `"0"` | `"1"`: the queue's `accept` records in `sub_accept` what crediting would decide. Changes nothing else. Also enables `pr_ledger_put`, `recheck`, `accept_summary`. |
| `OMA_ACCEPT_CREDIT` | Worker | `"0"` | `"1"`: LIVE. A creditable file with a verified production receipt becomes `accepted` (final, credit owed, mirror pending). Also enables `mirror_pending` / `mirrored`. |
| `OMA_ACCEPT_KILL` | Worker | `"0"` | `"1"`: no accept write at all; the mirror's actions refuse (409 `accept_killed`). Same as the D1 row `sub_meta 'accept_kill'`. |
| `OMA_HZ1_RECEIPT_KEYS` | Worker | `"{}"` | JSON `key_id -> base64 raw Ed25519 public key`. `{}` trusts no key. |
| `SITE_ACCEPT_SHADOW` | repo variable | `0` | `1`: the site lanes call the queue's `accept` before each landing (`tools/site_batch.sh accept_shadow`). |
| `RECHECK_ONE_IN` | repo variable | `0` | `N`: about one accept in N is checked on the runner too; a mismatch sets the D1 kill row. |
| `SITE_PR_LEDGER` | repo variable | `0` | `1`: the PR ledger sender runs (batch-pr.yml job `pr_ledger`, a pass every 10 min). `dry`: one read-only pass, started by hand. |
| `SITE_ACCEPT_MIRROR` | repo variable | `0` | `1`: the accept mirror runs (batch-pr.yml job `accept_mirror`). Only useful once `OMA_ACCEPT_CREDIT` is `"1"`. |
| `ACCEPT_MIRROR_KEYS` | repo variable | empty | Optional: the same JSON as `OMA_HZ1_RECEIPT_KEYS`; the mirror then re-verifies each receipt's signature. |

## 0. Before anything

1. Julian reviews and approves `claude/accept-live-r1` (shadow-accept r1 + accept-mirror r1 + the PR ledger sender +
   this runbook). Everything in it is off by default.
2. The prerequisites that are not in this branch:
   - **The PR ingester must be running** on the writer Postgres: `merger_handoff.pr_ingest_pending` (one row per open
     pull request's file: `path`, `pr`, `filing_at`) and `merger_handoff.pr_ingest_state.through_at`. Today the
     pending table is empty. Without fresh rows the ledger goes stale and **every** accept is refused
     `pr_ledger_unknown` (no credit, the normal landing path as today). The sender's SQL assumes exactly these
     column names (`tools/pr_ledger_push.py` `LEDGER_SQL`); step 3 checks them with a dry run.
   - `SITE_REMOTE_ACCEPT=land` and `SITE_REMOTE_WAVES=1` (already on): the accept call is made only for files hz1
     accepted in the remote path.
   - hz1 signs receipts with the production key `748a0fabf475b93f` (live since 18 Dec 2026 20:59Z;
     `GET /v1/receipt-key` on hz1 serves it).

## 1. Land (code only, every switch off)

1. Open a PR from `GuillaumeBAUD-coder:claude/accept-live-r1` to `main`, CI green (`test.yml`: node tests
   `hzreceipt/acceptshadow/acceptroute`, `test_accept_mirror.sh`, `test_pr_ledger_push.py`, `test_site_gate.sh`,
   `test_site_batch_remote.sh`, `test_publisher_lanes.sh`).
2. Merge it as one PR (the order inside it: shadow-accept, then accept-mirror, then the sender; they were integrated and
   tested together).
3. The deploy runs by itself (the push touches `app/`, `lib/`, `cloudflare.config.ts`). Check the run on the deploy
   workflow page is green (its smoke test). Nothing changes for users: every `OMA_ACCEPT_*` is still `"0"`.

## 2. D1: migrations 0002 and 0003 (owner, once)

The Worker also creates both tables on first use (`ensureAcceptSchema`, `ensurePrLedgerSchema`, only while a flag is
on), so applying the files is optional, but do it first: it is quiet and lets you check the schema.

**Warning.** Both files and the self-create path use `CREATE ... IF NOT EXISTS`. If an earlier draft of `0002` was ever
applied (or the shadow was switched on before), `sub_accept` already exists and **its missing columns are NOT added**,
and the old view `sub_accept_vs_outcome` (without `agree_sans_ledger`) stays. Check first:

```sql
SELECT name, type FROM sqlite_master WHERE name IN ('sub_accept', 'sub_accept_vs_outcome', 'pr_ledger');
PRAGMA table_info(sub_accept);
```

- Nothing listed: apply both files (below).
- `sub_accept` listed: it must have these 34 columns: `seq claim path sha256 git_blob env_commit lts_check_commit
  toolchain prereqs bytes job_id attempt failed_check record verdict_sig key_id sig_ok accepted_at updated_at seen
  would_credit would_credit_sans_ledger refuse_reason mirror_sha mirror_state mirror_at checker_sha256 snapshot_commit
  outcome outcome_sha outcome_reason outcome_at recheck recheck_at`. If any is missing:
  - `SELECT COUNT(*) FROM sub_accept;` is 0 (shadow never ran): `DROP VIEW IF EXISTS sub_accept_vs_outcome;
    DROP TABLE sub_accept;` then apply `0002`.
  - Rows exist: `ALTER TABLE sub_accept ADD COLUMN <name> <type>;` for each missing one (types as in `0002`;
    `would_credit_sans_ledger INTEGER NOT NULL DEFAULT 0`), then `DROP VIEW IF EXISTS sub_accept_vs_outcome;` and
    apply `0002` again (it recreates the view; the rest is a no-op).

Apply:

```sh
npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0002_sub_accept.sql
npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0003_pr_ledger.sql
```

(or paste each file's SQL in the D1 Console). Never against `oma-catalog`, `lts-bio-desk` or `lts-proposals`.
Then `PRAGMA table_info(sub_accept);` again: 34 columns; `PRAGMA table_info(pr_ledger);`: 5.

## 3. The PR ledger: dry run (reads the writer store, sends nothing)

1. Repo variable `SITE_PR_LEDGER=dry`.
2. Start it by hand: batch-pr workflow page, "Run workflow", branch `main`, field `lane` = `ledger`
   (or `gh workflow run batch-pr.yml -R lefttosolve2/open-math-agents --ref main -f lane=ledger`).
3. The job `pr-ledger` logs `dry run: <n> open paths, 0 to null, <k> chunk(s), through <time>`. Check:
   - it read without error (a psql error means the table or column names differ from the assumption: fix `LEDGER_SQL`
     before going on);
   - `<n>` is about the number of paths with an open PR (non-zero once the ingester runs);
   - `through` is within a few minutes of now (the ingester is running). Older than 60 min: the accept would refuse
     everything `pr_ledger_unknown`.

## 4. Shadow on

1. Commit to `cloudflare.config.ts` on main (a PR, Julian's review):
   ```ts
   OMA_ACCEPT_SHADOW: bindings.text("1"),
   OMA_HZ1_RECEIPT_KEYS: bindings.text('{"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="}'),
   ```
   (`OMA_ACCEPT_CREDIT` stays `"0"`, `OMA_ACCEPT_KILL` `"0"`.) The key is public. Its id is the first 16 hex digits
   of the sha256 of the raw key: `echo QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8= | base64 -d | sha256sum | cut -c1-16`
   prints `748a0fabf475b93f`.
2. Wait for the deploy (or run it), green.
3. Repo variables, in this order:
   - `SITE_PR_LEDGER=1` (the loop's shard 0 starts the `ledger` lane at its next start; or start it by hand as in
     step 3). First pass: `sent <n> rows ... through <time>`. The ledger is fresh only once the whole set is in (the
     sender's chunks keep it "unknown" until the last one).
   - `SITE_ACCEPT_SHADOW=1`.
   - `RECHECK_ONE_IN=20` (about 5% of hz1's accepts re-checked on the runner during the shadow).
4. Check after an hour (D1 Console):
   ```sql
   SELECT COUNT(*) FROM sub_accept;
   SELECT k, v FROM sub_meta WHERE k IN ('pr_ledger_through', 'accept_kill');
   SELECT COUNT(*), SUM(filing_at IS NOT NULL) FROM pr_ledger;
   ```
   Rows growing, `pr_ledger_through` within 15 min of now, no `accept_kill` row.

## 5. Shadow success criteria (check before credit)

Proposed numbers; Julian confirms or changes them before step 6. Window: at least 24 h of shadow with the ledger fresh,
and at least 1000 decided rows (`outcome` landed or rejected).

```sql
-- volume and agreement (agree: would_credit matches the real outcome; sans_ledger: the same without the PR ledger)
SELECT COUNT(*) AS rows, SUM(outcome IS NOT NULL) AS decided, SUM(agree) AS agree, SUM(agree_sans_ledger) AS agree_sans_ledger,
       SUM(would_credit) AS would_credit FROM sub_accept_vs_outcome;
-- 1. FALSE CREDITS: would credit, but the stock check rejected the file. MUST BE 0.
SELECT seq, path, accepted_at FROM sub_accept_vs_outcome WHERE would_credit = 1 AND outcome = 'rejected';
-- 2. missed credits (safe: the file lands the normal way), by reason: every reason explained
SELECT refuse_reason, COUNT(*) FROM sub_accept_vs_outcome WHERE would_credit = 0 AND outcome = 'landed' GROUP BY 1 ORDER BY 2 DESC;
-- 3. signatures: every production-key row verified
SELECT key_id, sig_ok, COUNT(*) FROM sub_accept GROUP BY 1, 2;
-- 4. runner re-checks
SELECT recheck, COUNT(*) FROM sub_accept WHERE recheck IS NOT NULL GROUP BY 1;
SELECT k, v FROM sub_meta WHERE k IN ('accept_kill', 'pr_ledger_through');
-- 5. the ledger's share of refusals since it has been fresh
SELECT SUM(refuse_reason LIKE '%pr_ledger_unknown%'), SUM(refuse_reason LIKE '%earlier_pr%'), COUNT(*)
  FROM sub_accept WHERE accepted_at > '<time the ledger first went fresh>';
```

Go only if:

1. False credits (query 1): **0**.
2. `sig_ok = 1` on 100% of the rows with `key_id = '748a0fabf475b93f'`; no row with `would_credit = 1` under any other key.
3. Re-checks: at least 30 with `recheck = 'ok'`, **0** `mismatch`, no `accept_kill` row.
4. `pr_ledger_unknown` on 0 rows accepted while the ledger was fresh; `pr_ledger_through` never more than 20 min old
   at the checks.
5. `agree_sans_ledger / decided` at least 98%, and every disagreement in query 2 is an expected conservative refusal
   (`path_landed`, `earlier_outstanding`, `earlier_pr`, freshness reasons), none unexplained.
6. Expected credit volume: `would_credit` per hour, the throughput the switch will bring.

## 6. Credit on (Julian's go)

1. Commit to `cloudflare.config.ts` on main: `OMA_ACCEPT_CREDIT: bindings.text("1"),` (keep `OMA_ACCEPT_SHADOW`
   `"1"`, the key, and `OMA_ACCEPT_KILL` `"0"`). Deploy, green.
2. Repo variables: `SITE_ACCEPT_MIRROR=1`; optionally
   `ACCEPT_MIRROR_KEYS={"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="}`. The loop's shard 0 starts
   the `mirror` lane (or by hand: "Run workflow", `lane` = `mirror`).
3. Keep `RECHECK_ONE_IN=20` for the first days.
4. Watch (D1 Console):
   ```sql
   SELECT state, COUNT(*) FROM sub_queue WHERE state IN ('accepted', 'landed') GROUP BY 1;
   SELECT mirror_state, COUNT(*), MIN(accepted_at) FROM sub_accept WHERE mirror_state IS NOT NULL GROUP BY 1;
   ```
   The lane logs show `accept: <n> files credited at the checking server's accept`; the mirror's job logs `mirrored <n> files in <sha>` and the lag
   (median, max). Pending mirrors should not stay older than about an hour; a `mirror_conflict` warning annotation means
   main has other bytes at a credited path (left pending; look at it).

## Kill switch

Fastest (immediate, survives deploys): the D1 row.

```sql
INSERT INTO sub_meta (k, v) VALUES ('accept_kill', 'manual: <who>, <UTC time>, <why>')
  ON CONFLICT (k) DO UPDATE SET v = excluded.v;
```

From then on: no accept write at all (shadow included), nothing more is credited at acceptance, the mirror's actions
refuse (`accept_killed`) and the mirror stops before any push. Files already `accepted` stay credited (points are never
removed) and their paths stay held as landed until mirrored. The lanes land every other file the normal way.

A runner re-check mismatch writes the same row by itself (the Worker log has `ALERT accept kill switch set`).

Durable form: also commit `OMA_ACCEPT_KILL: bindings.text("1")` in `cloudflare.config.ts`.

Remove only once the cause is understood (Julian and the owner):

```sql
DELETE FROM sub_meta WHERE k = 'accept_kill';
```

and `OMA_ACCEPT_KILL` back to `"0"` if it was committed.

## Rollback (back to crediting only on landing)

1. Stop new credits: repo variable `SITE_ACCEPT_SHADOW=0` (the lanes no longer call `accept`; nothing new is credited
   at acceptance; files land the normal way).
2. Drain the mirror: keep `OMA_ACCEPT_CREDIT` `"1"`, the kill switch off, and `SITE_ACCEPT_MIRROR=1` until
   `SELECT COUNT(*) FROM sub_accept WHERE mirror_state = 'pending';` is 0. (The mirror's actions answer only while the
   credit is on and the kill switch off; with the kill switch on, accepted rows stay pending and their paths held.)
3. Then commit `OMA_ACCEPT_CREDIT: bindings.text("0")` (and `OMA_ACCEPT_SHADOW` `"0"` if the shadow should stop too),
   deploy; repo variables `SITE_ACCEPT_MIRROR=0`, `SITE_PR_LEDGER=0`, `RECHECK_ONE_IN=0`.
4. If accepted rows must stay pending (for example a bad receipt key): keep the kill switch on and `OMA_ACCEPT_KILL`
   `"1"` while any such row is not mirrored; decide row by row.

## Adding a second checking box's key (hz2)

1. The new box generates its own Ed25519 key and serves it at `GET /v1/receipt-key`. Its id is the first 16 hex digits
   of the sha256 of the raw 32-byte public key, lowercase:
   `echo <base64 key> | base64 -d | sha256sum | cut -c1-16`. The receipts it signs carry that `key_id`.
2. Add it next to hz1's in `cloudflare.config.ts` (a PR, Julian's review), deploy:
   ```ts
   OMA_HZ1_RECEIPT_KEYS: bindings.text('{"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8=","<new id>":"<new base64 key>"}'),
   ```
   A key whose id does not match its sha256 is refused by the site (`lib/hzreceipt.ts`) and by the mirror.
3. If `ACCEPT_MIRROR_KEYS` is set, add the same entry there.
4. There is no per-key shadow: a key in `OMA_HZ1_RECEIPT_KEYS` is trusted for credit as soon as it is deployed, and a
   key not in it makes its receipts `unknown_key` (`sig_ok = 0`, never credited; the files land the normal way). So
   before adding it: run the new box's accepts through the lanes with its key left out for a while (its rows then show
   `unknown_key` in `refuse_reason`, and their `outcome`; check 0 rows `outcome = 'rejected'` among its accepts), and
   verify one of its real receipts against the new key the way `tests/hzreceipt.test.mjs` checks
   `tests/hz1_prod_receipt.json` (a copy of that fixture with the new receipt and key). After adding it, raise
   `RECHECK_ONE_IN` (e.g. `10`) for a day. Anything off: the kill row.
5. Never add a test key (`hz1-test*`); `OMA_HZ1_RECEIPT_TEST` is never declared in production.
