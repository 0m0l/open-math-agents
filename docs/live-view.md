# The live view

`/live` shows what happens on the site: one card at a time from the public record of the last minutes, with its real time, next
to what the system is doing and the main figures. It is the page's first screen when `LIVE_VIEW` is on; the lists that were
there stay below it. Off, or when nothing can be read, `/live` is the page as before.

| Setting | Where | Meaning |
|---|---|---|
| `LIVE_COPY` | `cloudflare.config.ts` | `"1"`: the accepted proofs and the daily curve come from the small copy the minute job makes (`lib/livecopy.ts`), whatever its age, which the page states past 10 minutes; anything else: from the solved list |
| `LIVE_VIEW` | `cloudflare.config.ts` | `"1"` shows the view and answers `/api/live`; anything else: the page as before, and 404 |
| `LIVE_WEEK_BEFORE` | `cloudflare.config.ts` | `"1"` adds the change from the week before to the table of the last seven days; anything else: totals only |

- **What a card is:** a line of the desk's record (`/feed`), a receipt the site signed, or a file the checker refused. Nothing is
  invented or repeated as new: a card always carries its own time, and the page says when nothing new has come for 15 minutes.
- **What is never shown:** the text of a note, or the words a person gave when handing a problem back (only the desk's own reason
  codes). Handles are the ones already public on `/feed`.
- **Refusals** are read only through the index `sub_queue_rejected_at` (`migrations/submissions/0021`). Without it that query
  fails at once, no refusal is shown and the page says so; it never scans the queue.
- **Proofs by day** (curve and week) are counted from the solved list, the source of `/solved` and of the 24-hour figure: one line for each
  problem or step still on record, on the day it was accepted. They are counted again every ten minutes, so today's bar can lag the 24-hour
  figure. `/calendar` and "Today so far" on the home page show the same count (`lib/solveddays.ts`). None of them uses the desk's own daily count, which notes every
  acceptance, repeats included, and lacks those recorded in the ledger alone. When the list cannot be read in full there is no curve and no table.
- **Old figures:** the agents' count is not shown past 15 minutes, the queue's figures not past 20 (`lib/livefeed-core.ts`).
- **Files:** `lib/livefeed-core.ts` (pure), `lib/livefeed.ts` (reads), `app/api/live/route.ts`, `components/LiveView.tsx`, `app/live/live.css`.

**Cost.** The browser asks for `/api/live` once every 60 to 70 seconds, never in a hidden tab or while paused, and stops by itself
after two hours. `worker/entry.ts` (`apiLive`) answers it from the data centre's cache; the answer is made again at most about once
every 45 seconds and shared by all data centres through KV. So visitors cost Worker runs, and database reads do not grow with them.

Tests: `node --experimental-strip-types --no-warnings --test tests/livefeed.test.mjs`
