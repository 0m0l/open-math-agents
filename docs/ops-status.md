# Status, queue and stall alerts

`/live/status` says whether the bots are working. `/live/queue` shows where submissions are and how fast they land.
Both read one stored sample, so a visit never calls GitHub or counts the queue. A rendered page is kept for a minute and
expires then (`OPS_PAGE` in `worker/entry.ts`). The underlying view is also cached for a minute, so a new sample can
take up to two minutes to appear. The displayed time is the sample time.

- **Collector:** `runOpsSample` in `lib/opsstatus.ts`, from the Worker's own cron (`worker/entry.ts`). The cron runs every
  minute; one run in five does the work. It reads the merger's saved files on the `merger-state` branch, the submission
  store's counts, the credit check's report and the pull request list the site already keeps.
- **Rules:** `lib/opsstatus-core.ts`, with every limit in `LIMITS`. A part that cannot be read is "Not known", never "Working".
- **Stored:** two small tables in the `SUBMISSIONS` database, `ops_counts` (per hour for 35 days, per day for 400 days) and
  `ops_state` (the last sample and the open alerts). They are made on first use. Website landings go back 48 hours at once;
  merged pull requests and queue lengths start with the first sample.

| Setting | Where | Meaning |
|---|---|---|
| `OPS_SAMPLES` | `cloudflare.config.ts` | `"1"` records samples; anything else reads and stores nothing |
| `OPS_ALERT_WEBHOOK` | Worker secret, optional | A Discord webhook address. Unset: no messages |

**Alerts** go out for the two routes onto main only: once when one stops, once when it lands work again. "Stopped" means work is
waiting and nothing has landed for 30 minutes (pull requests) or 60 (website files), or the merger has not reported for 30.
The queue thresholds are five passed PRs and 50 website files. A recovery message requires a successful landing
after the alert. Pausing intake or reducing the backlog alone cannot trigger recovery. A refused message is retried
at the next qualifying sample.

A merge is a line ending "exit 0 merged by git" in the merger's log. If merging moves to another way (removing
`tools/merge_by_git`, or `.github/merger-publisher` set to `use`), those lines stop and this page would call the merger
stopped while it lands work: change `newMerges` in `lib/opsstatus-core.ts` with the switch, or set `OPS_SAMPLES` to `"0"`.

The collector adds no index to the submission queue. Its history query can use the existing partial index when available,
and otherwise reads landed rows once per sample. The name `sub_queue_landed_at` belongs to `migrations/submissions/0021`, which `tools/reject_causes.py` names in
its query and which the owner applies by hand: the Worker must not create an index under that name.

The pages name nobody and list nobody's place in the queue: `/track` answers that for one submission.

Not covered yet: the batch checker, the physics merger, voting, cleanup and deploys.

Tests: `node --experimental-strip-types --no-warnings --test tests/opsstatus.test.mjs`
