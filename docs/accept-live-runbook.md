# Credit at hz1 acceptance: shadow → live runbook

Status (19 Dec 2026): SHADOW since 14:43Z (main 4422c7717: Worker `OMA_ACCEPT_SHADOW "1"`, `OMA_ACCEPT_CREDIT "0"`,
`OMA_ACCEPT_KILL "0"`). Since then main also has the path reservation (migration 0014, `tools/path_reserve.sh`, switch
off), the receipt seq fix (b42d56d6f: hz1 signs its OWN seq; a record binds by its claim's `client_batch_id`
`<claim>-r<n>-p<n>` / `<claim>-p<n>`) and `receipt_reused` (8fb28d818: one hz1 receipt, key_id + seq, credits at most one
site row; `sub_accept.hz_key_id`/`hz_seq`, migration 0015). **Every row accepted before the seq fix's deploy reads
`receipt_mismatch` / `sig_ok = 0`: criterion 3 is measured from that deploy (`--after`, below).** Nothing in this
file has been applied. **Live needs Julian's explicit go** (and the owner's, given
18 Dec: "credit at hz1 acceptance with signed receipts").

> **`OMA_ACCEPT_CREDIT "1"` is never flipped automatically** — not by a clean window, a scorecard, a script or a
> schedule. It is one commit to `cloudflare.config.ts`, made by a person, only once EVERY item of the
> [go gate](#go-gate-for-oma_accept_credit-1) below holds. Review of 19 Dec 21:07Z (Codex + Neon): shadow OK, live NO
> until then. Background: `docs/accept-at-hz1.md` (site side),
`docs/accept-mirror.md` (mirror), `docs/accept-lane.md` (hz1 accept lane), `lib/acceptshadow.ts`.

## Go gate for `OMA_ACCEPT_CREDIT "1"`

In this order (Julian, Discord 20 Dec 2026 07:54Z: the window is 1 clean shadow hour after the ledger's first full
scan and seed; the earlier 5 h, 24 h and 1,000-row windows are superseded). Each step checked by a person and written
down with its evidence; none implies another. `OMA_ACCEPT_CREDIT` stays `"0"` until step 3.

1. **The ledger's first full scan and seed**: the c11 receiver (site) and Julian's r11 sender, both on main and
   deployed, the ledger fully scanned and seeded by them (`@ledger_now`: `seeded = 1`, `no_gen_in_flight = 1`,
   `through_age_min` < 60). Main has contract 10 today (`lib/acceptshadow.ts` `PR_LEDGER_CONTRACT = 10`,
   `tools/pr_ledger.py` `CONTRACT = 10`): c11 is not on main yet. The shadow window starts at this seed.
2. **1 clean shadow hour after the first seed** (Julian's criteria 1-10 under
   [Preconditions](#0-preconditions-all-before-step-l1), over that hour): the scorecard clean over it
   (`tools/shadow_scorecard.sh <seed time>`, exit 0), no `accept_kill`, no real RED ALERT, 0 re-check mismatches.
3. **`OMA_ACCEPT_CREDIT "1"` only with the owner's own GO**, in writing (and Julian's, as the review asks), and only once
   all of these hold:
   - **the fix reviews passed** on the tree being deployed (among them the two outbox P1s: the re-check outbox fails
     closed, `tools/site_batch.sh` `recheck_outbox_list` / `recheck_outbox_take`, on main since 691bc30d7; and
     `ACCEPT_ALERT_TWICE` bounded, `lib/acceptshadow.ts`, through `sub_accept_credited_path`, `claude/live-prep-3`);
   - **`tools/credit_check.py` `bad` false on those rows**
     ([Credited exactly once](#credited-exactly-once-the-independent-credit-check)): over the same hour, from the award
     log (`041_credit_awards.sql`), every row `ok` (`bad` = 0), exit 0 (`--mode shadow` before the flip; a pending row
     is not clean: exit 3);
   - **path reservation ON** (L2): `.github/path-reserve` = `on` on main, `@path_reserve` showing `publish` leases, the
     queue still landing.

The scorecard alone can never pass this gate: it compares each row with its own outcome and does not see award rows.

Rules that hold at every step:

- **A credit is never revoked automatically.** A RED ALERT (`sub_accept_alert`, log line `ACCEPT_RED_ALERT`) is resolved
  by a person. No step below deletes a `sub_accept` row, changes an `accepted` state, or removes points.
- **Rollback always stops the producers first, then drains, then switches credit off** (L5 lists the steps): (1) stop
  every caller of `accept` (`SITE_ACCEPT_SHADOW=0`, stop the hz1 lane), (2) let the mirror drain every credited,
  unmirrored receipt (credit still on, kill off: the mirror is refused while killed or with credit off, and an
  unmirrored receipt is owed its credit), (3) `OMA_ACCEPT_CREDIT "0"` once `@mirror` shows no `pending`. The kill switch
  (D1 row `accept_kill`, then `OMA_ACCEPT_KILL "1"`) is the emergency stop only; after it the drain still has to happen.
- Worker variables change **only by a commit to `cloudflare.config.ts` on main**: `deploy-cloudflare.yml` runs on that
  push and hourly at :07 with `--force`, which overwrites any dashboard edit. The D1 kill row is the only switch that
  acts without a deploy.

Links:
- Repository variables: https://github.com/GuillaumeBAUD-coder/open-math-agents/settings/variables/actions
- Deploy: https://github.com/GuillaumeBAUD-coder/open-math-agents/actions/workflows/deploy-cloudflare.yml
- batch-pr (lanes, mirror): https://github.com/GuillaumeBAUD-coder/open-math-agents/actions/workflows/batch-pr.yml
- D1 `oma-submissions` (id `6492f234-f041-4a5a-8e0b-9182b8819410`): Cloudflare dashboard → Storage & Databases → D1 →
  oma-submissions → Console, or `npx wrangler d1 execute oma-submissions --remote --command "..."`. Never `oma-catalog`,
  `lts-bio-desk` or `lts-proposals`.

## Switches

| Switch | Where | Shadow value | Live value | Meaning |
|---|---|---|---|---|
| `OMA_ACCEPT_SHADOW` | Worker (`cloudflare.config.ts`) | `"1"` | `"1"` | the queue's `accept` records `sub_accept` |
| `OMA_ACCEPT_CREDIT` | Worker | `"0"` | **`"1"`** | a creditable file becomes `accepted` (final, credit `owed`, mirror `pending`) |
| `OMA_ACCEPT_KILL` | Worker | `"0"` | `"0"` | `"1"`: no accept write, mirror refused (409); credited rows stay credited |
| D1 `sub_meta 'accept_kill'` | D1 | absent | absent | same as `OMA_ACCEPT_KILL`, no deploy needed; written by a re-check mismatch |
| `OMA_HZ1_RECEIPT_KEYS` | Worker | `{"748a0fabf475b93f":…}` | same | trusted receipt keys |
| `SITE_ACCEPT_SHADOW` | repo variable | `1` | `1` | the GitHub lanes call `accept` (in live this is what credits) |
| `RECHECK_ONE_IN` | repo variable | `100` | `100` | about 1 accept in N re-checked on the runner; a mismatch writes the kill row |
| `.github/path-reserve` | file on main | absent (off) | **`on`** | publishers reserve each path before every push (`tools/path_reserve.sh`) |
| `SITE_ACCEPT_MIRROR` | repo variable | `0` | **`1`** | the mirror job (`tools/accept_mirror.sh`) puts credited files on main |
| `ACCEPT_MIRROR_KEYS` | repo variable | unset | **`{"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="}`** | mandatory for the mirror (it refuses to run without it) |
| hz1 lane `ACCEPT_LANE_ENABLED` | `/etc/lts/…` on hz1 | `1` | `1` | the lane follows the site's mode (`main_state` `acceptMode`) by itself |

## What the shadow already changes (credit off)

With `OMA_ACCEPT_CREDIT "0"` no path can award credit (review of 19 Dec 21:07Z: `lib/acceptadmit.ts`, `ACCEPT_UPSERT`'s
re-check in `lib/acceptshadow.ts`). The shadow still changes the queue's ORDER, and nothing else:
- **The hz1 lane's claim and give-back.** The lane claims receipts (`claimed`, a lease of up to an hour) and gives every
  one back when done (a `defer` released at once in shadow: `lib/acceptlane.ts`, `laneSkipMarks`, the `defer` rules,
  `LANE_IMMEDIATE_S`), so a receipt goes `queued` → `claimed` → `queued` and may be taken later than it would have been.
  If the lane (or hz1) dies holding a claim, those receipts stay `claimed` until the lease runs out, **up to 1 h**, then
  the site's lapse sweep puts them back (`lib/submitstore.ts`, `claim_until < now`).
- **The runner's re-check** (`RECHECK_ONE_IN` > 0): a sampled receipt the checker on the runner rejects (a checker
  reason) is a MISMATCH: `tools/site_batch.sh` `recheck_settle` keeps the file in its place for review with
  `keep_place … 7200` (**a 2 h delay**, never a rejection), and the site's `accept_recheck` writes the kill row
  `sub_meta 'accept_kill'` (`lib/acceptshadow.ts` `acceptRecheck`), which stops every accept write until a person
  clears it. The row keeps `recheck = 'mismatch'` for good: a later match or re-check never overwrites it.

## 0. Preconditions (all before step L1)

1. **Code on main** (each through review, CI `test.yml` green):
   - `claude/fixes-tonight` (pr-ledger-c10 receiver, accept-outbox-audit, accept-path-reservation with migration 0014 and
     `tools/path_reserve.sh`, publisher-backoff): on main. So are the seq fix and `receipt_reused`.
   - `claude/live-prep-2` (this file, `tools/shadow_scorecard.*`, the accept mirror r4 with the seq binding:
     `tools/accept_mirror.sh`, batch-pr.yml jobs `accept_mirror` and `red_alert_drill`, and the site's `mirror_pending`
     serving `claim`, `hzKeyId`, `hzSeq`). Nothing in it acts while `SITE_ACCEPT_MIRROR` is unset and no one dispatches
     `lane = drill`. Its site part deploys with it (deploy-cloudflare.yml runs on `lib/**`/`app/**` pushes): the mirror
     needs it, or every row signed with hz1's own seq is a MISMATCH (left pending, never mirrored).
   - Check: `git merge-tree --write-tree origin/main <branch>` clean before each merge; deploy run green afterwards.
2. **The PR ledger is seeded and fresh** (go gate 1: the c11 receiver and r11 sender deployed, then reseeded; main
   has contract 10 today): scorecard `@ledger_now` shows `seeded = 1`,
   `no_gen_in_flight = 1`, `through_age_min` < 60. Without it every accept refuses `pr_ledger_unknown`, so live would
   credit nothing (safe, but useless). The shadow window (exit criterion 1) is counted from the ledger's first full scan
   and seed.
3. **Shadow exit criteria met** (Julian, 19 Dec 00:26Z/05:37Z), measured with the scorecard (below) over the window:
   1. 1 h after the first seed: 1 clean shadow hour with the ledger seeded and fresh (Julian, 20 Dec 07:54Z; the earlier
      5 h, 24 h and 1,000-row windows no longer apply); breakdown by `refuse_reason` attached (`@volume`,
      `@by_refuse_reason`, `@by_reason`).
   2. 0 would-credit rows later rejected **for a checker reason** (`@false_credits` class `checker` = 0); every other
      class explained in writing (`@false_credit_rows`). Excluded: on main, not shorter, timeout. "Would credit" is the
      row's **first positive** decision (`first_would_credit`, migration 0020): in live the first evaluation that
      would credit credits at once, so a row eligible at any evaluation (first or later) and refused at a later one
      counts here (and as a disagreement in `@volume`).
   3. `sig_ok` = 100 % of rows with a receipt, counted from the seq fix's deploy (`--after <deploy time>`:
      `@receipt_binding`, `@signatures_after`): `receipt_mismatch` 0 there (`@receipt_mismatch_rows` lists any), and each
      `receipt_reused` row explained (`@receipt_reused_rows`: the row holding that hz1 receipt; refused, nothing credited).
      `@signatures` over the whole window still shows the pre-fix rows as `sig_ok = 0`: expected, not a failure.
   4. `RECHECK_ONE_IN=100` the whole window, 0 mismatches (`@recheck`, `@recheck_mismatches` by `recheck_at`, `@kill`
      empty).
   5. No `pr_ledger_unknown` in hours the ledger was seeded and fresh (`@ledger_unknown` against the sender's log).
   6. `sub_accept_double` with `double_at` set = 0, or each explained (`@double_credit`, by `double_at` / `credit_at`;
      `double_why = main_other_bytes_late`: a later landing put other bytes on main after the fill). Each one blocks live.
   7. Row counts and outcome-fill lag flat (`@row_counts`, `@fill_lag` against the baseline at the window start; its `landed` and `rejected` rows are the fill's lag).
   8. In shadow, `@queue_accepted` = 0 and `@alerts` shows only the drill.
   9. The after-the-fact audit (`tools/accept_audit.py`, docs/accept-at-hz1.md round 6) exits 0 over the window's rows
      (or each violation explained by hand). It reads the D1 tables, not the award rows: it does not replace 10.
   10. The independent credit check (`tools/credit_check.py`, [below](#credited-exactly-once-the-independent-credit-check))
       prints only `ok` rows over the window (exit 0). In shadow (`--mode shadow`) it checks the would-credit side against
       the real awards only (nothing made up), pull requests included.
   Note: "agreement" in `@volume` is per row. A receipt credited twice, a PR and a receipt both credited for one path, a
   landed receipt with no award, two credited receipts of one path all read as agreement there; only 10 catches them.
4. **Supabase `035_events_once.sql`** (duplicate-event guard for points; Julian 14:45Z: hold until before live). Owner,
   in order:
   1. count the duplicates:
      `select kind, problem_id, detail, count(*) from oma_events where kind in ('formalized','shorter') group by 1,2,3 having count(*)>1;`
   2. back them up: `create table oma_events_dup_bak_<date> as select e.* from oma_events e where e.kind in ('formalized','shorter') and exists (select 1 from oma_events d where d.kind = e.kind and d.problem_id = e.problem_id and d.detail = e.detail and d.id < e.id);`
   3. apply 035 **as one file, in one transaction** (`psql -1 -v ON_ERROR_STOP=1 -f supabase/migrations/035_events_once.sql`,
      or the Supabase CLI). It locks `oma_events` against writes, **deletes the duplicates first, then builds the unique
      index** (not CONCURRENTLY: a concurrent build cannot run in a transaction, and built before the delete it fails
      while duplicates exist), then replaces `oma_log`. Outside a transaction its `LOCK` fails and nothing changes.
   Check: `select indisvalid from pg_index where indexrelid = 'oma_events_once'::regclass;` → `t`, and the count in 1
   returns no row. Rollback: in 035's header (drop the index, re-run 017's `oma_log`; the copies are in the backup).
5. **hz1 limits stay at the shadow values until after L5** (the gateway key `lts-hzlane-1` at 20 open / 60 files per
   min, and on hz1 `ACCEPT_LANE_MAX_FILES` low, e.g. `10`, the shadow claim size). The lane follows the site's mode by itself, so it
   goes live the moment credit flips: raising its limits first would put it live at full rate at once. They are raised
   only in L7, after L5 has been stable.
6. **The [go gate](#go-gate-for-oma_accept_credit-1)**, all items, with the scorecard and the credit check attached.

## L1. D1 migrations 0014 (`sub_path_reserve`), 0015 (`sub_accept` receipt id), 0019 (credited-path index) — owner

```
npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0014_sub_path_reserve.sql
```
Additive (`CREATE TABLE IF NOT EXISTS`, empty table, no ALTER/DROP); the Worker would also create it on first use.
- Check: `SELECT name FROM sqlite_master WHERE name = 'sub_path_reserve';` one row; scorecard `@path_reserve` runs (no rows).
  (A read-only check on 19 Dec ~21:30Z found `sub_path_reserve` already present and empty in oma-submissions: the
  Worker created it on first use. Then 0014 is not needed.)
- Rollback: none needed (an empty table nothing reads while the switch is off). Never drop it once live.
- 0015 (`hz_key_id`, `hz_seq`, unique index `sub_accept_hz_receipt`): the accept already adds them on its first call with
  the code on main, so first check `SELECT hz_key_id, hz_seq FROM sub_accept LIMIT 0;` and
  `SELECT name FROM sqlite_master WHERE name = 'sub_accept_hz_receipt';`. Both work: skip 0015 (re-running it only fails
  "duplicate column name", harmlessly). Otherwise run it once (`--file migrations/submissions/0015_sub_accept_hz_receipt.sql`).
  `@receipt_binding` and `@receipt_reused_rows` need these columns (the scorecard skips them until then).
- 0019 (`sub_accept_credited_path`, a partial index on `sub_accept (path, seq) WHERE mirror_state IS NOT NULL`): the
  Worker creates it with the rest of the accept schema on first use per isolate; applying it by hand is optional
  (`--file migrations/submissions/0019_sub_accept_credited_path.sql`, additive, `IF NOT EXISTS`). `ACCEPT_ALERT_TWICE`
  reads a path's credited receipts through it.

## L2. Turn path reservation on (still shadow) — PR to main

Before: the deploy of main that has the site's `path_reserve` action is green (deploy-cloudflare.yml), and
`sub_path_reserve` exists (L1). Then commit a file `.github/path-reserve` containing exactly `on` (one line; `on <unix
time>` also reads on until that time, and anything else, or no file, reads off: `tools/path_reserve.sh`
`path_reserve_on`). From the next push of each publisher
(`tools/batch_pr.sh`, `tools/verdict_one.sh`, `tools/site_batch.sh`, `tools/writer_publish.py`) every push first
reserves its paths on the site, fail closed: no answer = the path is held (never rejected), tried again later.
It must be on **before** `OMA_ACCEPT_CREDIT` is `"1"` (the cross-lane race: a PR passes the accepted-hold check, a site
receipt of the same path is credited at acceptance, the PR still lands).
- Check (30-60 min): `@path_reserve` shows `publish` leases appearing; the queue keeps landing (`@queue_states`
  `landed` rising, the merger's and the lanes' pushes continue); Worker logs: `path_reserve_held` events ≈ 0 (nothing
  is credited yet, so nothing should be held); no `path reserve: ... no usable answer` streak in the lane logs.
- What it changes in shadow (credit off, nothing credited): every push of the merger (`tools/verdict_one.sh`, its
  refreshed `base/` checkout), the [batch] lanes (`tools/batch_pr.sh`), the site lanes / gate / split land job
  (`tools/site_batch.sh`) first POSTs `path_reserve` (the publisher's OIDC token: batch-pr.yml or backlog.yml on main),
  and the site writes one `publish` lease per path (`sub_path_reserve`, one D1 batch per push). Publishers never exclude
  each other (a lease is taken over), and only a receipt credited at acceptance can refuse a path, so in shadow every
  answer is ok: nothing is held for a reason. The cost is one site round trip per push (curl 30 s, up to 3 tries 3 s
  apart on 5xx/timeouts) and the D1 writes. `tools/writer_publish.py` is not running (no `.github/merger-publisher`).
- Risk: **fail closed**. While on, a push whose reservation gets no usable answer (site 5xx or down, no OIDC token, an
  unparsable answer, a lease shorter than 300 s) is not made: the merger holds the PR ("held: site receipt check busy",
  asked again ~60 s later), the [batch] and site lanes keep the files and retry after a pause. A site outage therefore
  stops every landing to main until it recovers or the switch is off; nothing is rejected or lost.
- Rollback: change the file to `off` (or delete it) on main; callers read it on the main they push onto, so it acts on
  the next push (the merger at its next base refresh). No D1 change needed; the leases left expire by themselves.

## L3. RED ALERT drill, once, in shadow — operator + Julian watching

The queue action `accept_red_alert_drill {seq}` forces one `drill` alert for a shadow row (never a credited one):
same `sub_accept_alert` row, `redAlertDrills` counter and `ACCEPT_RED_ALERT {json}` log line as a real alert, nothing
else written. It needs the lanes' OIDC token (`batch-pr.yml` on main): batch-pr.yml's job `red_alert_drill` (from
`claude/live-prep-2`) is its only caller. Pick a decided shadow row:
`SELECT seq FROM sub_accept WHERE mirror_state IS NULL AND outcome IS NOT NULL ORDER BY seq DESC LIMIT 1;`.
Run it: batch-pr → "Run workflow" (https://github.com/GuillaumeBAUD-coder/open-math-agents/actions/workflows/batch-pr.yml),
branch `main`, **lane = `drill`**, **drill_seq = `<seq>`**, every other field empty/unchecked. The run is named
"batch-pr site lane drill" (its own concurrency group: it never waits behind, or replaces, the loop) and runs ONE job,
`red-alert-drill`: one POST, never retried; its log shows `accept_red_alert_drill seq <seq>: HTTP 200` and
`{"ok":true,"alerted":true}`. `alerted: false` (a warning): no such shadow row, or its drill was already recorded. Any
other field set with lane = drill: the batch job refuses the run, nothing is sent.
- Check: `@alerts` shows `drill | forced 1 | n 1`; the Worker log (Cloudflare → Workers → Logs, filter `ACCEPT_RED_ALERT`)
  shows the line; `accept_summary` answers `redAlertDrills: 1`, `redAlerts: 0`. Whoever watches alerts confirms they saw it.
- Rollback: nothing to undo (the drill row is bookkeeping; never delete it).

## L4. Mirror ready (still shadow) — repo variables

Set `ACCEPT_MIRROR_KEYS` = `{"748a0fabf475b93f":"QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="}`. Leave
`SITE_ACCEPT_MIRROR` at `0` until L5 has credited something (with credit off the site answers the mirror
`409 accept_credit_off` and the tool exits 0, so turning it on early is harmless but noisy).
- Check: nothing runs yet. Optional dry check: "Run workflow" on batch-pr with `lane = mirror` while
  `SITE_ACCEPT_MIRROR=1` for one run: the log ends `accept_credit_off` with nothing pushed; then back to `0`.

## L5. LIVE: `OMA_ACCEPT_CREDIT "1"` — PR to main, Julian's go

The one-line change, in `cloudflare.config.ts`:
```ts
      OMA_ACCEPT_CREDIT: bindings.text("1"),
```
Keep `OMA_ACCEPT_SHADOW "1"`, `OMA_ACCEPT_KILL "0"`, the key, `SITE_ACCEPT_SHADOW=1`, `RECHECK_ONE_IN=100`. The push
deploys by itself (or "Run workflow" on the deploy page). The first accept call with credit on writes D1
`sub_meta 'accept_credit_on'`; every call for the next 75 s is still a shadow (no isolate's cached "no hold" outlives
the switch), then files are credited.
Before the commit: every item of the go gate holds; the hz1 gateway key and `ACCEPT_LANE_MAX_FILES` are still at their
shadow values (precondition 5), so the lane, which goes live by itself the moment credit flips, starts at that rate.
- Check, first 15 min (scorecard): `@kill` shows `accept_credit_on` (and no `accept_kill`); `@queue_accepted` > 0
  rising; `@path_reserve` shows `accept` rows; `@mirror` shows `pending`; `@alerts` no real row (`credited_twice`,
  `credited_on_main` = 0); `@accepted_credit` shows `owed` turning `ok` (paid). Lane logs: `credited at the checking
  server's accept`. Worker logs: no 5xx spike on `/api/queue`.
- Rollback, in this order (stop the producers, drain, only then credit off):
  1. **Stop every producer** (nothing new is credited): `SITE_ACCEPT_SHADOW=0` (the GitHub lanes stop calling `accept`
     at their next job; check the running batch-pr jobs finished or cancel them) and on hz1
     `systemctl stop lts-accept-lane` (files given back). Check: no new `accept` in the Worker logs, `@queue_accepted`
     no longer rising. Credit stays on and the kill off, so the mirror keeps putting credited files on main; every other
     file lands the normal way.
  2. **Drain**: `SITE_ACCEPT_MIRROR=1` stays on; wait for `@mirror` to show no `pending` row **and `@accepted_unpaid`
     to show no row at all**: no `accepted` receipt whose credit is `owed`, `held` or `withheld` (at ANY age, not only
     old `owed`) or unset. With credit off the credit sweep reads `landed` rows only (`SubmitStore.owed`), so an unpaid
     `accepted` row left behind is never paid. A row the mirror cannot take (`mirror_conflict`) is decided by a person
     (it stays credited; never revoked).
  3. **Credit off**: `OMA_ACCEPT_CREDIT "0"` (commit to `cloudflare.config.ts`) only once 2 is done (`@mirror` no
     `pending`, `@accepted_unpaid` empty). Switching it off
     earlier strands every credited, unmirrored receipt: the mirror answers only while credit is on and the kill off, and
     its credit is owed until it lands.
  Emergency (something is being credited wrongly, now): the kill row first, then 1, then clear the kill (after a person
  explained the cause, "Clearing the kill switch") with the producers still stopped, so only the mirror runs, then 2
  and 3. The kill row (acts at once, no deploy):
     ```sql
     INSERT INTO sub_meta (k, v) VALUES ('accept_kill', '{"why":"manual","who":"<name>","at":"<UTC>"}')
       ON CONFLICT (k) DO UPDATE SET v = excluded.v;
     ```
     then the durable form `OMA_ACCEPT_KILL: bindings.text("1")` in `cloudflare.config.ts`. No accept write at all, the
     mirror is refused (409), the hz1 lane exits and **systemd leaves it down** (restart it by hand later). Credited,
     unmirrored files stay credited and their paths stay held as landed until mirrored.
  If rows must stay pending (not drained), keep `OMA_ACCEPT_KILL "1"` while any is unmirrored (`cloudflare.config.ts`
  comment) and decide them one by one; never set credit off with them pending.
  Never `git revert` the credit commit while `pending` rows exist without also setting the kill, and never with a
  producer still running.

## L6. Mirror on — repo variable

`SITE_ACCEPT_MIRROR=1`. The loop's shard 0 starts the `mirror` lane (or "Run workflow", `lane = mirror`); it restarts
itself. Each round: one commit `[site] <n> files (claim m...)` by github-actions[bot] with one `Mirrored: <seq> <path>
<sha256>` and one `Land-audit:` line per file, **no `Receipt:` line** (nothing that credits from main's history reads
it), then the queue's `mirrored`. Mirroring never credits.
- Check: `@mirror` `done` rising and `pending` oldest < ~1 h; the job log's lag (median, max); no
  `mirror_conflict` annotation (main holds other bytes at a credited path: the row stays pending, a RED ALERT
  `credited_on_main` is raised; a person decides); land audit (`tools/land_audit.py`) accepts the commits.
- Rollback: `SITE_ACCEPT_MIRROR=0` **and** a commit adding `.github/accept-mirror-stop` to main. The variable is read
  at the job's start only: a job already running (up to ~2 h) does not see it. The stop file is read after every fetch
  of main (each round's start, before every push): the running job stops at once (exit 6, nothing more pushed, not
  started again); the job also re-reads the variable (best effort: GITHUB_TOKEN may not be allowed to, then it is
  ignored and logged). Credited rows wait, paths stay held. Remove the file to turn it back on. The mirror
  also stops by itself on the kill switch, on `.github/publisher-lanes` = `use` or unreadable, and on
  `.github/land-audit-stop`.

## L7. hz1 accept lane: raise its limits

The lane reads the site's mode (`main_state` → `acceptMode`) and switched to live by itself at L5, at the shadow limits
kept by precondition 5. Once L5 is stable (≥ 30 min, checks green, the credit check still all `bad = 0` over the live
minutes, exit 0 or only pending rows), raise them step by step: `ACCEPT_LANE_MAX_FILES` on hz1 (up to 200) and the gateway key `lts-hzlane-1`
(Julian's side); signed rejections reported (`OMA_ACCEPT_LANE_REJECT` on the Worker, `ACCEPT_LANE_REJECT=auto` on hz1).
- Check: `journalctl -u lts-accept-lane` shows live claims and accepts; `@queue_accepted` grows with `hzl` claims;
  no `lane_rejection_refused` streak in Worker logs.
- Rollback: `systemctl stop lts-accept-lane` (files given back first). Revoke: remove its key from the Worker secret
  `OMA_ACCEPT_LANE_KEYS`.

## L8. Watch (first 24 h of live)

Every hour: `bash tools/shadow_scorecard.sh <live start>` — `@kill` (no `accept_kill`), `@alerts` (no real row),
`@recheck` (0 mismatch), `@mirror` (pending drains), `@accepted_credit` (`owed` → `done`, nothing stuck), `@per_hour`
(throughput), `@exactly_once_d1` (empty) — and `python3 tools/credit_check.py check --mode live --since <live start> …`
(no `bad` or `unknown` row; a missing award still pending is reported, exit 3, and must clear on a later run). Any red alert, mismatch or bad row: the L5
rollback (emergency form if needed), then a person explains it. Never revoke a credit.

## Clearing the kill switch (operator, after a person explained the cause)

A runner re-check mismatch writes `sub_meta 'accept_kill'` (`{at, seq, why: "runner re-check mismatch", detail}`) and
logs `ALERT accept kill switch set`. From then on no accept write and no mirror, until an operator removes it:
1. Read it: `SELECT v FROM sub_meta WHERE k = 'accept_kill';` and the row: `SELECT * FROM sub_accept WHERE seq = <seq>;`.
2. Julian (and the owner) agree in writing on the cause and that it is fixed (a checker difference, a runner fault, …).
3. Remove it, only then: `DELETE FROM sub_meta WHERE k = 'accept_kill';` and, if it was committed,
   `OMA_ACCEPT_KILL "0"` in `cloudflare.config.ts`. Restart the hz1 lane (`systemctl start lts-accept-lane`).
4. Check: `@kill` empty; the next lane accept answers 200; the mirror's next pass runs.
Never remove the row to "get things moving" without step 2. The mismatching row keeps `recheck = 'mismatch'` forever
(`acceptRecheck` never overwrites a mismatch; `tests/acceptshadow.test.mjs`).

## Shadow scorecard (`tools/shadow_scorecard.sql`, `tools/shadow_scorecard.sh`)

Read-only SELECTs over D1 `oma-submissions` computing the exit criteria above for a window start (`__SINCE__`):
```
bash tools/shadow_scorecard.sh 2026-12-19T14:43:00.000Z            # every statement
bash tools/shadow_scorecard.sh 2026-12-19T14:43:00.000Z volume kill  # some, by name
bash tools/shadow_scorecard.sh --after <seq fix deploy, ISO> 2026-12-19T14:43:00.000Z receipt_binding signatures_after receipt_reused_rows
```
`--after` (default: the window start) is where the receipt statements start counting: the deploy of the seq fix and
`receipt_reused` (the first deploy-cloudflare run after b42d56d6f / 8fb28d818 reached main).
The script reads `sqlite_master` once, then runs each `-- @name` statement on its own through `npx wrangler d1 execute
--remote --json`; a statement whose `[needs: …]` table does not exist is skipped without being run, and says so
(`sub_accept` appears with the first shadow call, `sub_path_reserve` with 0014 or the Worker's first use). Without
wrangler, paste a statement into the D1 Console after replacing `__SINCE__`. `OMA_SCORECARD_SQLITE=<file>` runs it on a
local copy (`tests/test_shadow_scorecard.sh`). It ends with `== scorecard: N ran, N skipped, N failed` and exits 0
only when every selected statement ran: 1 when one failed, 3 when one was skipped (a missing table or column, e.g.
migration 0020 not applied and the new accept code not run yet). A skipped criterion is not measured: not a pass.

The window is every row first evaluated **or re-evaluated** at or after `__SINCE__` (`accepted_at` or `updated_at`): a
receipt first evaluated before the window and credited inside it is counted (`@carried_in` lists how many).

**The scorecard does not measure "credited exactly once".** `agree` compares a row with its own outcome; it reads
"agreement" for a receipt credited twice, a PR and a receipt both credited for one path, a landed receipt with no award,
and two credited receipts of one path. `@exactly_once_d1` (paths with more than one expected credit) is an early warning
only. The exactly-once check is `tools/credit_check.py`, next section.

| Statement | Criterion | Pass |
|---|---|---|
| `@tables` | — | `sub_accept`, `sub_accept_vs_outcome` exist once lanes call `accept` |
| `@kill` | 4 | no `accept_kill`; no `accept_credit_on` while shadow |
| `@queue_accepted`, `@queue_states` | shadow | 0 `accepted` (`@queue_states` reads ~100k index entries) |
| `@ledger_now`, `@main_now` | 5 | seeded 1, no generation in flight, through < 60 min; `observed_age_min` ≤ 30 |
| `@volume`, `@by_refuse_reason`, `@by_reason`, `@per_hour` | 1 | 1 h after the first seed, the ledger fresh |
| `@false_credits`, `@false_credit_rows`, `@missed_credits` | 2 | class `checker` 0; others explained |
| `@signatures` | 3 | one row per key: sig_ok 100 % where a key is present (pre-fix rows lower it: expected) |
| `@receipt_binding`, `@signatures_after` | 3 | from `--after`: sig_ok 100 % of rows with a receipt, `receipt_mismatch` 0 |
| `@receipt_mismatch_rows`, `@receipt_reused_rows` | 3 | each row explained (`receipt_reused`: refused, nothing credited) |
| `@recheck`, `@recheck_mismatches` | 4 | 0 `mismatch` (by `recheck_at`) |
| `@ledger_unknown` | 5 | 0 in fresh hours |
| `@double_credit`, `@double_credit_rows` | 6 | 0 with `double_at` (by `double_at` / `credit_at`), or explained |
| `@alerts`, `@alert_rows` | drill | only `drill` rows (forced 1) |
| `@fill_lag`, `@row_counts` | 7 | flat |
| `@carried_in` | window | rows first evaluated before the window, re-evaluated inside it (counted everywhere) |
| `@exactly_once_d1` | go gate 3, credit check (D1 half) | empty; NOT the credit check |
| `@path_reserve`, `@mirror`, `@accepted_credit` | live | leases/accept rows; pending drains; owed → `ok` (paid) |
| `@accepted_unpaid` | rollback | empty before `OMA_ACCEPT_CREDIT "0"` (owed/held/withheld at any age, or unset) |

`@false_credits` classes come from the real rejection reason (`sub_accept.outcome_reason`, else `sub_queue.reason`):
`checker` (`does not compile…`, `lint:…`, checker/sorry/axiom), `excluded_on_main` (`already on main…`),
`excluded_not_shorter` (`already proved: … replaces it only if … shorter`), `excluded_timeout` (`kept since … not landed
within 96 hours`, timeouts), and `admission (header rule)`, `ordering (prerequisite)`, `other`, which are not excluded:
each needs a written explanation (the accept should have refused them: `not_admitted`, `prereq_*`).

## Credited exactly once: the independent credit check

`tools/credit_check.py` (Julian's SQL of 19 Dec 21:09Z, from Codex's review; READ ONLY: one SELECT on D1, one on
Supabase, then an in-memory SQLite). Every row it prints must be status `ok` (exit 0) before `OMA_ACCEPT_CREDIT "1"`
(go gate 3).

**Where the award rows live**: the credit store, the Supabase Postgres behind `lib/db.ts` (written by
`app/api/verdict/route.ts`): `public.oma_solutions` (a first solve, `proofs/<problem>.lean`, `verdict = 'accepted'`,
`pr_url` unique), `public.oma_reductions` (`reductions/<id>.lean`, `pr_url` unique), `public.oma_events` kind
`formalized` (`statements/<problem>.lean`) and kind `shorter` (a shorter proof: excluded on purpose). The award's link
(`pr_url` / `detail`) is a pull request (`https://github.com/<repo>/pull/<n>`, `…#<path>` for a [batch] file) or a site
receipt (`<site>/r/<seq>#<path>`, `lib/submitcore.ts` `receiptUrl`); that gives each award its `receipt_seq` (null for a
PR) and `path`; a reduction's closing credit of its parent (`<pr_url>#closed`) is `proofs/<parent>.lean`, from no
receipt. `sub_queue.credit = 'ok'` cannot show a double award; the award rows can, but only as an award HISTORY: the
tables are current state (`oma_reductions` is keyed by id with `on conflict do nothing`, so a PR and a receipt for one
reduction keep one row; `oma_solutions` is one mutable row per `pr_url`, so a withdrawn award disappears). The history
is the award log, `public.oma_credit_awards` (`supabase/pending-review/041_credit_awards.sql`, pending review): append
only, one row per award event `(source, problem_id, link)`, written by triggers on the three tables, a skipped double
included. Apply it before the window starts; `awards-sql` reads it (`--from tables` reads the tables, and such a result
never passes).

```
since=<window start, ISO>
python3 tools/credit_check.py awards-sql --since $since --d1 remote > awards.sql   # ONE read-only SELECT
#   run awards.sql in the Supabase SQL editor (export CSV) or: psql "$URL" -X -q -1 --csv -v ON_ERROR_STOP=1 -f awards.sql > awards.csv
#   (-1: the file runs in ONE transaction, so its SET TRANSACTION READ ONLY really applies; --since is compared in ms)
python3 tools/credit_check.py check --since $since --mode shadow --d1 remote --awards awards.csv   # live: --mode live
```
`--d1 remote` runs `npx --no-install wrangler d1 execute oma-submissions --remote --json` (D1 read token); or pass a saved
export with `--d1-json`. Output: one row per expected receipt (`receipt`: exactly 1 'new' award with its seq and path)
and one per path (`path`: exactly 1 expected receipt and exactly 1 'new' award of any identity, PR or receipt). The two
are separate checks, never added. Each row's status: `ok`; `bad`; `pending` (no award yet while the receipt's landing or
credit is still owed: `queued`/`claimed`, or credit not yet `ok`/`refused`); `unknown` (no `sub_queue` row: counted
bad). No award is ever made up: `--mode shadow` checks the would-credit receipts against the REAL awards (the receipt
landing the normal way), so a window with a would-credit receipt that never got its award (missing, eligible then
refused, still owed) cannot pass. Exit 0 = every row ok and the award log in use, 1 = a bad or unknown row, 2 = input
error, 3 = no bad row but a pending row or no award log (not settled: run again later; never clean).
`tests/test_credit_check.py` plants the four cases the review found (credited twice, PR + receipt on one path, landed
with no award, two credited receipts of one path) and the a4ebb677 review's (shadow missing / reversed /
first-eligible-in-window, a reduction's double, `#closed` parents, no `sub_queue` row);
`tests/test_credit_awards_migration.sh` runs 041 and the check end to end on PostgreSQL 16.

## Open points (Julian decides)

- **The drill's caller** is batch-pr.yml's `lane = drill` (L3), in `claude/live-prep-2`: review it with the branch.
- **The mirror's receipt binding** (`tools/accept_mirror.sh`): a record whose seq is not the row's is taken only with
  its claim's `client_batch_id` and, when served, exactly the `hzKeyId`/`hzSeq` the accept bound to the row; one hz1
  receipt mirrors one row per round (`receipt_reused`). It needs the site's `mirror_pending` to serve `claim`, `hzKeyId`,
  `hzSeq` (`lib/submitstore.ts`, same branch).
- **Shadow volume** (19 Dec 15:4xZ: `sub_accept` did not exist yet; ~21:30Z a read-only count found 218 rows and
  `sub_path_reserve` present and empty). The window for go gate 2 starts only at the ledger's first full scan and seed (the c11/r11 reseed).
- **Window length.** Decided (Julian, Discord 20 Dec 2026 07:54Z): criterion 1 is 1 h after the first seed, 1 clean
  shadow hour after the ledger's first full scan and seed (the earlier 5 h, 24 h and 1,000-row windows are superseded).
- The mirror pushes credited paths without a `path_reserve` lease; it relies on the site's own `accept` reservation
  (kind `accept`, held until mirrored). Confirm that is the intended contract.
