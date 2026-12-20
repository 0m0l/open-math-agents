# pr_ledger_put: the PR ledger's probe, invalidate and put contract (contract 12; sender r18f)

The sender is `tools/pr_ledger.py` (workflow `.github/workflows/pr-ingest.yml`). The site's receiver is the queue
Worker's `pr_ledger_put` action and its accept-time reader. `tests/test_pr_ledger.py` `FakeSite` implements the
site's side of this contract strictly, and the sender's tests run against it: it is the reference implementation,
and a receiver is correct when it answers the test vectors of section 11 as `FakeSite` does (the tests run that
block verbatim). A receiver that does not answer `contract: 12` gets no put at all (the sender ALERTs `refused` and
stops putting for the run; r13: the run then exits 7, since the site may still read an older seed).

**Contract 12 vs 11 (r14).** The wire is contract 11's plus one field, and the receiver reads two more cases as
UNKNOWN:
- **Every chunk and every invalidate carries `"contract": 12`** (an integer). A chunk or an invalidate without it,
  or with any other value, is a 400. That is what tells a contract-12 request from a contract-11 one: an r12/r13
  sender (contract 11) never sends the field, so none of its chunks lands on a contract-12 receiver (r12's
  empty-delta hole cannot come back through an old sender still running), and an r14 sender refuses any answer that
  is not `contract: 12` (a contract-11 receiver gets nothing, and the run exits 7). Probes keep their shape,
  `{"probe": true}`, so any sender can read which contract a site answers.
- **A seeded head without a coverage start reads UNKNOWN** (`from` NULL: a head written before the column existed),
  also after a delta (a delta never sets `from`); only a seed's final chunk makes it known (section 6).
- **An invalidate (and the receiver's own main reset) also clears `from`**, so a rollback to an older receiver and
  a re-upgrade can never leave a stale coverage start behind (section 10, item 15).

The sender side of r14 (no change on the wire): every doubt posts its own invalidate and needs an epoch greater than
any it has seen (no acknowledgement is reused, section 2.2); a delta only on the store generation of the sender's
own last write (section 9); a reopened PR is filed from the previous certified claim on (section 9).

The sender side of r15 (no change on the wire): a put is built from one store snapshot, and every store write that
changes what a put publishes moves the store generation once per transaction (section 9); a persistent doubt posts
one acknowledged invalidate and then posts again only when a probe shows the site could have been seeded since
(section 2.2); a claim before the coverage start invalidates (`claim-before-coverage`) instead of sending a seed the
receiver 400s; a main that does not descend from the last one verified stops the ledger (exit 6, section 8). The
receiver asks of the r14 review (`c12_gen`, duplicate keys, a backup restore, the rollback SQL) are section 10,
items 19-24, with vectors 67-77.

The sender side of r16 (no change on the wire; the r15 review): a persistent doubt stays quiet (no new invalidate)
only while the store has not moved since its acknowledged invalidate, as well as the probe (section 2.2); a refusal
keeps the run from reading anything more (exit 7); a 409 `seed_required` is answered by a seed at once; the rewind
import of section 8 is a precondition the sender checks (`pr_ingest_ledger.rewind_hold`, 040 revision 10). The
rollout below is corrected (step 1 is required; contract 12's migration invalidates nothing; the rollout ends on a
readable c12 seed), and section 10 item 25 is new (the receiver's invalidate epoch, and a restore).

The sender side of r17 (no change on the wire; the r16 review; r18: its 404 rule is superseded, below): **a 404
means "the site takes no puts" only when
its body is strict JSON exactly `{"error":"accept_shadow_disabled"}`** (the receiver's answer when shadow is off;
section 5). Any other 404 (a wrong route, a proxy, a deploy gap) is no answer: the invalidate stays owed and the run
exits 7, the off-mode shutdown included. Invalidates (and their probes) back off after an unanswered one
(`URGENT_BACKOFF`) and are capped (`URGENT_SITE_CAP`), the debt kept owed; the off-mode shutdown is reserved like any
other exchange; no GitHub back-off sleeps past the run's deadline (section 9).

The sender side of r18 (no change on the wire; the r16 + r17 review, with receiver c12): **a 404 is never an
acknowledgement**, whatever its body. The receiver's shadow-off branch answers 404 `{"error":"accept_shadow_disabled"}`
without touching its ledger, so an old seed reads known/free again once shadow is back on: r15-r17 took that 404
for "nothing owed". From r18 every 404 is busy: the invalidate stays owed, the gate holds (nothing read), the run
exits 7, and so does the off-mode shutdown, which must therefore run while the site's **shadow is ON** (rollout
step 1). Only the receiver's real invalidate answer (200, `contract: 12`, `seeded: false`, an epoch greater than any
this sender has seen) clears the debt. The quiet path (section 2.2) is kept only for the bootstrap doubts and
`hidden` read from the post-probe snapshot; the site main doubts and `claim-before-coverage` post every cycle
(paused 15-30 s, `LASTING`). The rewind hold (`rewind_hold`) is read in the snapshot every put is built from, so a
hold another run sets after this run started stops its next seed (section 8); the hold is also set on a main behind
the tip and on a site main that does not descend from the verified one. Rates and deadlines: section 9.

The sender side of r18b (no change on the wire; receiver `claude/c12-epoch-r2` `b8e0429`, not merged yet): the
receiver moves **every** epoch to `max(epoch + 1, now_ms)` (item 25: invalidate, insert and on-conflict; the rollout;
the main reset / `main_invalidate`; the rollback SQL), so an epoch is about 1.8e12 (an integer below 2^53), not a
count; the sender never assumed `+ 1` (it needs an acknowledged epoch greater than any it has seen) and the
vectors now follow the rule (section 11). With **shadow off** that receiver still **applies a valid invalidate and
answers a probe** (200, the 9 keys, `seeded: false` and a higher epoch for the invalidate), and a seed prepared before
it gets 409 `stale_epoch` once shadow is back on; a chunk or a malformed body is still a 404 there, and a 404 (any
body) is still never an acknowledgement. So the off-mode shutdown is green with shadow off once that receiver is
deployed (rollout step 1). New: an answer whose epoch is **below** one this run has already seen (a site restored
from a backup, item 20) is no answer (busy): the doubt `epoch-rewound` is owed (exit 7) until a fresh invalidate is
acknowledged with an epoch above every one seen (section 8, the D1 restore incident).

The sender side of r18c (no change on the wire; the site owner's r18b review, P2s, availability only, read safety
kept): **a deadline stop before any site write in its cycle posts no invalidate.** r18 turned every `Deadline` (no
GitHub request at or after the run's deadline) into the doubt `deadline` and invalidated, so a run that simply ran out
of time left the site reading UNKNOWN until the next run's seed. From r18c, when nothing was written to the site in
the cycle the deadline cut (no chunk, no invalidate; a probe is not a write) and no invalidate is owed, the run ends as
it does at its time limit: no invalidate, no debt, exit code as before (0 unless something else set one); the last
acknowledged site state stays and its 60 min freshness ages it out (section 6). Any site write in that cycle, or a debt,
keeps r18's `deadline` invalidate. A seed is never left half readable: its chunks are site posts with no GitHub request
between them (no deadline can fall inside one), and a generation in flight (`gen != done_gen`, an abandoned seed
included) reads UNKNOWN until a later seed completes (section 6). The same holds for a deadline met at the run's start
(the main tip check; r18: exit 3 and an invalidate) and in the main binding after the cycle's probe. **A re-run's stale
GITHUB_SHA sets no rewind hold.** "Re-run failed jobs" keeps the old run's `GITHUB_SHA`, which can be behind the stored
main tip: r18 set `rewind_hold` on it, a hold only an operator clears. From r18c a main that does not descend from the
tip first reads GitHub's **live** `refs/heads/main` (one REST read, `git/ref/heads/main`, through the run's budget,
hourly pace, spacing and deadline). If the live main is the tip or descends from it, the run logs `stale GITHUB_SHA
(re-run?)`, records the live main as the tip when it moved, and goes on from the live main (also its anchor, section
7); no hold. Only a live main that is neither the tip nor a descendant of it (truly rewound) sets the hold (exit 6). A
live read that fails (an error, a rate limit, the budget, the deadline, an answer that is not a commit id) sets the hold
as r18 did (fail safe), logged with why. The unused `PERSISTENT` set is removed (it was `BOOTSTRAP | LASTING`).

The sender side of r18d (no change on the wire; Codex's r18c review with the real receiver): **a publication that
was not acknowledged owes an invalidate.** r18c owed nothing when an ordinary put failed: against a shadow-off
receiver (probe 200, invalidate 200, every chunk 404) holding an old seed known/free, the replacement seed's 404 (or a
503 to the probe or a chunk) became `busy`, the next cycles backed off, and the run exited 0 with the old seed still
readable (once shadow is back on) while the store had moved on; only the shutdown made a debt. From r18d, when a put
cycle's probe or any of its chunks is not acknowledged (busy, any 404, a 409, a partial answer, the hourly cap) and
the sender cannot vouch for what the site holds, the doubt `publish-failed` is owed and its invalidate is posted at
once (urgent: the invalidates' own back-off and cap, section 2.2); not acknowledged by the run's end, exit 7. The
sender vouches only when its last site exchange was an acknowledged invalidate (the site reads unknown) or an
acknowledged put with nothing dirty since and the store at the generation that put (and its own writes since) left,
and no chunk went out after it; an earlier run's seed is never vouched for. So a pure back-off of a cycle with
nothing new since the last acknowledgement stays quiet, and one failed publication costs at most one invalidate (an
acknowledged invalidate no longer ends the puts' back-off: a shadow-off receiver answers invalidates and 404s every
chunk). A 409 after a mid-run restore (the probe answered, the site restored, the chunk refused) is a failed
publication too: invalidated at once (an epoch not above every one seen leaves it owed, exit 7). **`reseed-failed`
is paid only by an acknowledged seed:** a 409 `seed_required` whose immediate reseed fails is owed and invalidated
as above, and the run exits 7 until a seed is acknowledged; an acknowledged invalidate alone (which leaves the site
unseeded) does not pay it. An answer's **contract is checked before its epoch** (an answer off contract 12 is a
refusal whatever its epoch; r18b/r18c read its epoch first and called a contract-11 answer `epoch-rewound`). The sweep
page slot is claimed on **the database's clock** only (section 9).

The sender side of r18f (no change on the wire; Codex + Neon, the r18d/r18e review: two read-safety P1s, both from a
"quiet" special case of r18c/r18d; fixed by removing the special cases, not by patching them):
- **no vouching.** r18d let a sender skip the `publish-failed` invalidate when it "vouched" for the site (its last
  exchange an acknowledged invalidate, or an acknowledged put on an unmoved store). Repro: A's invalidate is
  acknowledged; sender B seeds, path x known/free; the store moves on to hold x; A's probe gets a 503 (or A's put is
  in its back-off): A owed nothing, exit 0, and x read known/free. From r18f **any publication exchange that was
  attempted and not acknowledged** (a probe or a chunk busy or backed off, any 404, a 409, a partial answer, a 5xx, a
  timeout, the cap) owes `publish-failed`, and its invalidate is posted at once; not acknowledged by the run's end,
  exit 7. (A debt already owed for another reason stays owed as it was: exit 7, and the next cycle's gate
  invalidates first.) The put back-off itself is not a quiet case either (another sender may have seeded since):
  `Sender.vouches` and its state are gone.
- **no quiet deadline.** r18c item (a) (no invalidate when the deadline came before any site write in the cycle) is
  reverted: **every `Deadline` stop invalidates** (`deadline`), as r18/r18b did; owed, exit 7, unless acknowledged.
  Repros of r18c-r18e: the store hidden (a PR over 300 files), the probe 200, then the main binding's ancestry read met
  the deadline (exit 0, the old seed known/free); a cycle that recorded a new hidden PR and then met the deadline; and
  a deadline in the start-up ancestry read (the main tip), which ended the run before the first cycle's bootstrap
  gate. The run's first cycle now always runs (its gate first), even when the start-up reads used up the time, so no
  run ends with exit 0 before the bootstrap / rewind gate decided; an unexpected error in the start-up fence takes
  the abort path (`run-aborted`, invalidated) instead of leaving with the site as it was.
- **availability cost.** A busy site (or one in the puts' back-off) or a deadline now means an invalidate and the site
  reading UNKNOWN until the next acknowledged seed. One invalidate (no probe) for each cycle whose put did not go
  through, each reserved against `URGENT_SITE_CAP` and paced by the invalidates' own back-off when unanswered (under a
  site that 429s only chunks, about one invalidate a cycle: well under `HOURLY_SITE`); a run that ends at its deadline
  leaves the site UNKNOWN until the next run's seed (r18c's availability gain is given up).

**Contract 11 vs 10 (r12).** Three changes, all checked by the receiver (section 10 lists them):
- **Every chunk carries `from_at`** (section 2.3): the coverage start of a seed, on its final chunk; `null` on every
  other chunk. A chunk without the key (a contract-10 sender) is a 400, so neither side accepts an older peer: the
  sender refuses an answer that is not `contract: 11`, the receiver refuses a contract-10 chunk.
- **A seed names the generation it replaces**: its `base_gen` is the site's `doneGen` the sender read (never null),
  and part 0 of a seed whose `base_gen` is not the site's `doneGen` is a 409 `base_gen`, as for a delta. A seed of a
  second sender, delayed past another seed that completed, never replaces that seed's rows.
- **The reader** reads UNKNOWN for a receipt before the last complete seed's `from_at` (section 6), and a `merged`
  row whose blob the usable main does not have holds whatever its filing time (the receiver's c11 rule).
Rollout, in this order (section 10, item 11): (1) the receiver (it answers 11 and refuses contract-10 chunks; its
migration invalidates: `epoch + 1`, `seeded = false`, `next_part = null`, staged rows deleted); (2) an
**acknowledged** invalidation of the old coverage: a probe that shows `contract: 11`, `seeded: false` and the new
epoch (a Postgres reset of the sender's store sends nothing to the site, and an r12/r13 sender cannot invalidate a
contract-10 receiver); (3) the sender (040 revision 7 restarts the store; the first r13 run seeds after a full sweep
and catch-up). Contract 11 is unchanged in r13: the wire, the answers and vectors 1-34 are the same; vectors 35-41
are new cases of the same rules. (r14: superseded by the contract-12 rollout below.)

**Contract 10 vs 9.** Contract 10 is contract 9 plus the receiver's **invalidation epoch** (shadow-accept r5,
`5cc21a8`, D1 migration `0013_pr_ledger_epoch.sql`): every answer carries `epoch`, every invalidate adds 1, every
chunk must send the `epoch` its sender read, a chunk without it is a 400 and a chunk of another epoch is a 409
`stale_epoch` (first, on any part). A seed's final chunk now **replaces** the site's rows (section 3.5), so a seed
carries only held paths. The site's main is usable only with a `main_observed_at` that is set and not in the future.

**The invariant.** A site file path is never read as ledger-free while any of these may still land it on main: an
open PR (r13 policy: from when the ledger sees it open); a merged PR whose merge commit is not in the site's usable
main and whose final blob for that path that main does not have. When the ledger is unsure, the site reads UNKNOWN
(`pr_ledger_unknown`: the site defers), never "no open PR".

**Closed and reopened PRs (r13 policy, the site owner's call).** A CLOSED PR holds nothing. A PR that is reopened
(or that an operator released and that is seen open again) is a **new** hold: every path is filed at
greatest(createdAt, the listing that saw it open - 120 s, the floor), never at its old createdAt; a receipt the
ledger already covered while the PR was closed keeps its place ahead of it. So no closed PR ever needs to be read for
the ledger to be complete (r12 held every closed PR the ledger had seen, and its coverage start `from_at` could not
cover the ones it had not: an empty seed left an old closed PR's path free; a released PR reopened before a claim
regained a place at the floor). Before r13 a closed PR held until an operator released it.

**One release rule, applied by the site, and one retirement bound to the site's answer.** The sender never turns a
hold into "free" because of a PR's state, a timeout or its own idea of the site's main. A row the sender marks
`merged` reads free only when the site's own usable main has that path at the row's `blob` (or lacks the path, when
`blob` is null), checked by the site at every read (section 6). A merged PR whose merge commit the site's usable main
contains (GitHub ancestry against the `mainSha` of a probe made in the same cycle) is **retired** by the sender: it
can land nothing more, and its paths are put again without it. Every other hold stays until the PR's own record
changes (a push, a re-add, r13: a close).

## Rollout of contract 12 (r14): hard steps, in this order

An r12 or r13 sender also speaks contract 11, so nothing on the wire fences old code out unless the receiver and the
sender both move to contract 12 together, with the ledger stopped in between. Do every step, in order:

1. **Stop the ledger (REQUIRED before step 2).** Switch `.github/pr-ingest` to `off` on main, and wait until no
   pr-ingest.yml run is in flight and the workflow's own off-mode run has ended **green** (its shutdown got an
   acknowledged invalidate from the current receiver; r18: a 404 of any body, the receiver's
   `{"error":"accept_shadow_disabled"}` included, is never an acknowledgement and exits 7, so **run this step while
   the site's shadow is ON**: switching shadow off first leaves the receiver's seed in place, unacknowledged; exit 7
   means it did not, and the old seed may stay readable until it ages out, 60 min: then do not go on. r18b: once
   the receiver of `claude/c12-epoch-r2` (`b8e0429`) is deployed, its shadow-off branch applies the invalidate and
   answers 200, so this step is green with shadow off too; on an older receiver keep shadow ON). Cancel
   nothing by hand while a run is putting. Step 2 must
   not start before this step's green off-mode run: the c12 Worker's deploy invalidates nothing itself (below).
2. **Deploy the contract-12 Worker** (section 10, items 13-17; r15: and items 19-24; r16: and item 25), then
   **confirm that probes answer `contract: 12` for 10 min** (a probe every minute or so; every answer must be 12, so
   old isolates have drained). The c12 migration itself is a no-op for the coverage: there is no rollout
   invalidation any more (r15, item 19); coverage written by older code reads UNKNOWN because its `done_gen` was
   never a contract-12 generation (`c12_gen` != `done_gen`), until the first contract-12 seed completes.
3. **Apply 040 revision 10** (`supabase/pending-review/040_pr_ledger_holds.sql`; r16: revision 10, whose first
   application resets the store, as revisions 7 to 9 did, and keeps `rewind_hold`: the next run seeds after a full
   sweep and a catch-up), then re-run the grant block (the ledger's role also needs UPDATE on `pr_ingest_ledger`, as
   before; the store-generation triggers run as the writer's role).
4. **Land r16** (tools/pr_ledger.py, contract 12) **and dispatch**: switch `.github/pr-ingest` back to `shadow` and
   dispatch pr-ingest.yml once. Its first cycles invalidate (no complete sweep yet), then it seeds.
5. **The rollout is complete only when a c12 seed is readable**: the receiver's own read answers known for a held
   path (`ledgerKnown`, or a `prLedgerRead` of a path a live PR holds, giving its filing; that needs `seeded`,
   `c12_gen = done_gen`, a `from` and a fresh `through`), not `seeded: true` alone in a probe (a probe's raw `seeded`
   says nothing of `c12_gen`). Until then the site reads UNKNOWN, which is safe but is not coverage (about 2.1-2.5 h
   for the first sweep at 59k PRs).

Rollback reverses it: `off` and a green off-mode run first, then the receiver (its rollback invalidates and clears
`from`, section 10 item 12), then 040's rollback. A sender left running against a receiver of another contract
refuses it and exits 7 on every run.

## 1. Transport and identity

- `POST {OMA_SITE}/api/queue`, `Content-Type: application/json`. `OMA_SITE` must be `https://host[:port]` (no path,
  no plain http); default `https://lefttosolve.com`.
- Body at most 512,000 bytes. The sender keeps the rows of one request at most 400,000 bytes and 2,000 rows.
- `action: "pr_ledger_put"` and `oidc`: a GitHub Actions OIDC token, audience `lefttosolve.com` (the only `audience`
  query parameter of the token request), whose `workflow_ref` is
  `<repository>/.github/workflows/pr-ingest.yml@refs/heads/main`. That token is accepted for `pr_ledger_put` only. The
  site verifies it before reading anything else in the body.

## 2. Requests

Every request also carries `action` and `oidc` (section 1). Exactly one of the three shapes below; **any other field,
or a missing one, is a 400** (a sender/receiver mismatch must be loud).

### 2.1 Probe

```json
{"probe": true}
```

Changes nothing. Answer 200 (section 4). `probe` must be `true`. The sender probes at the start of every put cycle:
its chunks carry that answer's `epoch`, and its main binding (section 9) uses that answer's `mainSha`.

### 2.2 Invalidate

```json
{"invalidate": true, "reason": "catch-up-unproven", "contract": 12}
```

`reason` matches `^[a-z][a-z0-9-]{0,39}$` (for the site's log). `contract` (contract 12) must be the integer 12
(missing or any other value: 400, nothing changes). In one transaction: `epoch = max(epoch + 1, now_ms)` (r16 item 25;
r10-r15: `epoch + 1`), `seeded = false`,
`next_part = null` (the generation in flight, if any, is dead: its later chunks get 409) and (contract 12)
`from = null`. `gen`,
`done_gen`, `through` and the rows are kept. From then on the reader reads UNKNOWN until the final chunk of a later
**seed** generation (a complete publication) sets `seeded` again; deltas get 409 `seed_required`, and any chunk
prepared before the invalidate gets 409 `stale_epoch`. Answer 200 (section 4), which must show `seeded: false` and
an `epoch` greater than the sender's last known one.

The sender invalidates whenever it cannot publish what it has: no complete sweep from 040's `from_sweep` on (so also
right after the 040 upgrade), no catch-up committed after the last complete sweep, a live PR whose paths are not all
known (`hidden`), the store unreadable (`store-unreadable`), 040 missing or not granted (`no-040`), the site's main
not usable or not verified (`no-usable-main`, `main-unverified`, `main-not-descendant`), any failed step of the cycle
(`catch-up-unproven`, `step-failed`, `budget`, `throttled`) and a run that ends on an error or a signal
(`run-aborted`). It posts one invalidate and then nothing until it can put a seed; anything posted after it (or an
answer lost) makes the next doubt invalidate again.

Sender r11 (the wire is unchanged): an invalidate counts only when its answer shows `seeded: false` and an `epoch`
greater than the one the sender read before posting it; a sender that has not probed in this run probes first. It
trusts an earlier acknowledgement only while its latest answer still shows `seeded: false` at that same epoch (a seed
or invalidate by another sender clears it; a doubt then probes before deciding). A run that ends owing an
acknowledged invalidate exits 7. When `.github/pr-ingest` is anything but `shadow` (a stop, and the step before a
040 reset) the workflow runs the sender's shutdown: a probe, then (if the site is still seeded) an invalidate with
reason `ledger-off`; the job fails unless the site acknowledged it (r15-r17 also took a 404; r18: never, section 5).

Sender r12: the shutdown **always** invalidates after its probe (an unseeded site may still have a seed in flight,
part way or on the wire, whose final chunk would make it readable; the new epoch makes it a 409). A doubt that comes
after the site refused the sender (`refused`) stays owed, and a run that ends owing one exits 7 **before** any other
exit code (3 to 6). The sender logs "the site is invalidated" only after the acknowledgement.

Sender r13: **every** shutdown posts its own invalidate and needs a new epoch in its answer, also a second shutdown of
the same sender (r12 trusted its earlier acknowledgement: another sender could have staged part of a seed at that
epoch since, and its final chunk then made the stopped ledger readable; vectors 35-39). A refusal (400/401/403/413,
or an answer that is not `contract: 11`, at the probe too) leaves the run owing an invalidate: exit 7.

Sender r14 (review P1-3): **every doubt** posts its own invalidate and counts it only when the answer shows
`seeded: false` and an epoch **greater than any epoch this sender has seen** in any answer (it probes first only
when it has seen none). No acknowledgement is cached or reused: r13 still let an ordinary doubt (`hidden`, say)
reuse the acknowledgement of an earlier one while the site showed `seeded: false` at that epoch, and another
sender's seed staged at that same epoch then completed and read the omitted path free. A sender therefore posts
one invalidate per cycle for as long as it cannot publish. The off-mode shutdown of a fresh run is a probe (for the
epoch to exceed) and an invalidate: 2 requests per run (a probe alone that shows `seeded: false` cannot see a chunk
still on the wire, so it is not enough).

Sender r15 (review P2, requests): a doubt that lasts (the same store reason, cycle after cycle: `hidden`,
`no-complete-sweep`, `not-caught-up`, `claim-before-coverage`) posts **one** acknowledged invalidate. The same doubt
in a later cycle probes (send() probes anyway) and posts again only when the probe shows that the site could have
been seeded since that acknowledgement: `seeded: true`, another epoch, or a `gen` / `doneGen` that moved (another
sender's chunk, part 0 of a seed included). Nothing is cached: each such cycle reads the site's state first, and a
change posts a fresh invalidate that needs an epoch greater than any seen (r14's rule). Any **new** doubt (another
reason, a failed step, a shutdown) always posts. A cycle that ends on `hidden` or `claim-before-coverage` is
followed by a 15-30 s pause (r14 posted a probe and an invalidate on every sweep page with no pause). A 404 to the
invalidate is not an ALERT (the site takes no puts and reads unknown). New reasons: `claim-before-coverage` (the
claim, certified now - 120 s on this runner, is earlier than the coverage start another runner's clock set: the
seed would carry `from_at` after `through_at`, a 400) and `main-rewound` (section 8).

Sender r16 (r15 review P1): a probe cannot see a seed still on the wire. Another sender may have probed the very
epoch of the acknowledged invalidate and then read a **publishable** store (the store moved: hidden, then not, then
hidden again); its chunks land after a quiet cycle, and the path its seed omits reads free. So the same doubt stays
quiet only when **both** hold: the probe is unchanged (`seeded: false`, the same epoch, `gen` and `doneGen`), **and
the store generation (`store_gen`) of the snapshot this cycle's doubt was read from equals the one recorded with the
acknowledged invalidate** (also read before that invalidate was posted). Otherwise it posts a fresh invalidate, and a
delayed chunk gets 409 `stale_epoch`. A bootstrap doubt (`no-complete-sweep`, `not-caught-up`) may instead keep the
same ledger phase (`from_sweep`, `caught_up_sweep`, the claim, the coverage start): its sweep pages move `store_gen`,
but while the phase stays the store is unpublishable for every sender, so the bootstrap still posts one invalidate
per doubt (about 1-2 an hour), not one per page. The site main doubts `no-usable-main`, `main-behind` and
`main-unverified` follow the same rule (r15 posted one per cycle). A refusal (400/401/403/413, or an answer off the
contract) anywhere in a cycle (a chunk or a probe too, not only the invalidate) closes the gate: no GitHub read after
it, the invalidate stays owed, exit 7 (r15 read GitHub for the rest of the run). A 409 `seed_required` (the site
unseeded at the epoch the put read: it reads unknown) is answered at once by a fresh probe and a seed of the store as
it is then (r15 waited for a later cycle; a run that ended there exited 0 with the site unseeded). New reason:
`rewind-hold` (section 8).

Sender r17 (r16 review; r18: superseded, no 404 is an acknowledgement, below): the "404 is no failure" rule of r15
applies **only** to the receiver's own answer, a 404
whose body is strict JSON exactly `{"error":"accept_shadow_disabled"}` (no other key, no duplicate key). Any other
404 (no body, an HTML page, another error code, extra keys) is no answer (`busy`): the invalidate stays owed, the
gate stays held (nothing read), and the run exits 7; the off-mode shutdown reports green (exit 0) only on an
acknowledged invalidate or that exact 404. An unanswered invalidate or probe (429, 5xx, no answer, any other 404)
starts the invalidates' own back-off, `URGENT_BACKOFF`: no invalidate or probe for 30 s, doubling to 15 min, ended by
the next answer; the debt stays owed meanwhile (`busy`), and the run still ends at its deadline (exit 7). A busy
chunk does not delay an invalidate (the puts' back-off is separate). Invalidates are reserved against
`URGENT_SITE_CAP` = 2 x 3,000 site exchanges an hour (r16: 10^9): past it one is refused, owed (exit 7).

Sender r18 (r16 + r17 review, receiver c12): **a 404 is never an acknowledgement**, the receiver's own
`{"error":"accept_shadow_disabled"}` included (its shadow-off branch returns it without touching the ledger: the
seed it holds reads again once shadow is back on). Every 404 is a busy answer (logged as a 404): owed, the gate holds,
URGENT_BACKOFF applies, the run exits 7, the off-mode shutdown too. The debt is cleared only by an answered invalidate
(200, `contract: 12`, `seeded: false`, an epoch greater than any this sender has seen). The quiet path is kept for
two doubts only: the bootstrap (`no-complete-sweep`, `not-caught-up`: the phase rule, or an unmoved `store_gen`) and
`hidden` read from **this cycle's post-probe snapshot** (the `store_gen` rule). `no-usable-main`, `main-behind`,
`main-unverified` and `claim-before-coverage` are not caused by the store, so an unmoved `store_gen` says nothing of
them (r16/r17 kept them quiet, on the pre-probe view for the main doubts: sender A stayed quiet while sender B's
delayed seed landed and read known/free). They post a fresh invalidate every cycle, and the run pauses 15-30 s after
each such cycle (`LASTING`, about 2 site requests per 15-30 s). A 409 `seed_required` whose immediate reseed does not
go through (no answer, another 409, a partial answer, the cap) is owed (`reseed-failed`, exit 7). New reasons:
`reseed-failed`, `deadline` (section 9).

Sender r18d (r18c review): a put cycle whose probe or chunk is not acknowledged posts the invalidate
`publish-failed` at once unless the sender can vouch for the site's state (its last exchange an acknowledged
invalidate, or an acknowledged put on an unmoved store with nothing dirty, no chunk since); owed (exit 7) until
acknowledged. `reseed-failed` is invalidated the same way and, on top, keeps the run at exit 7 until a seed is
acknowledged (an acknowledged invalidate does not pay it). New reason: `publish-failed`.

Sender r18f (r18d/r18e review P1): no vouching. Every put cycle whose probe or chunk is not acknowledged (a back-off
with no request included) posts `publish-failed` at once; owed (exit 7) until acknowledged. Every `deadline` posts its
invalidate (r18c's quiet deadline is gone).

### 2.3 Chunk

One put is one **generation** (`gen`) of 1..n **chunks** (`part` 0..parts-1), sent in order, one request each.

```json
{"gen": 1766102400123, "part": 0, "parts": 3, "seed": true, "base_gen": 1766102300456, "final": false,
 "through_at": null, "from_at": null, "epoch": 4, "contract": 12,
 "rows": [{"path": "proofs/x.lean", "filing_at": "2026-12-01T10:00:00.000Z", "pr": 123, "merged": false, "blob": null},
          {"path": "proofs/m.lean", "filing_at": "2026-12-02T09:00:00.000Z", "pr": 124, "merged": true,
           "blob": "0123456789abcdef0123456789abcdef01234567"}]}
```

| Field | Type | Rule |
|---|---|---|
| `gen` | integer, 1..2^53-1 | Part 0 must have `gen` greater than the site's `gen`. The sender uses max(site gen + 1, now in ms). |
| `part`, `parts` | integers | 0 <= `part` < `parts`. `parts` is fixed by part 0. |
| `seed` | boolean | Same on every chunk of a gen. `true`: every path some live PR holds (the seed replaces the site's rows). `false`: a delta (every path of the PRs re-recorded since the last put, null rows included). |
| `base_gen` | integer >= 0 | The site's `doneGen` the sender read before preparing the generation: a delta builds on it, a seed (contract 11) replaces it. Same on every chunk. Never null. |
| `final` | boolean | Must equal (`part == parts - 1`). |
| `through_at` | ISO 8601 UTC (ms) or null | Final chunk: the claim (section 9), required, at most now + 5 min. Non-final chunk: must be `null`. |
| `from_at` | ISO 8601 UTC (ms) or null | Contract 11. A seed's final chunk: the coverage start (section 9), required. Every other chunk (a seed's non-final ones, every delta chunk): must be `null`. The key is required on every chunk. |
| `epoch` | integer >= 0 | The `epoch` of the answer the sender read before preparing the generation (its probe). Every chunk. |
| `contract` | integer | Contract 12: exactly `12`, on every chunk (missing or any other value: 400). |
| `rows` | array, at most 2,000 | Each path once (section 2.4). |

### 2.4 Row

Exactly the five keys `path`, `filing_at`, `pr`, `merged`, `blob`.

| Key | Type | Rule |
|---|---|---|
| `path` | string | `^(proofs\|statements\|reductions)/[A-Za-z0-9_.'-]+\.lean$` |
| `filing_at` | ISO ms or null | The earliest filing among the PRs that hold the path; null: none holds it. |
| `pr` | integer > 0 or null | That PR. Set exactly when `filing_at` is set. |
| `merged` | boolean | `true` only when every PR holding the path is merged and the latest of those merges is known (one merge, or merges in the same second that leave the same blob); it then needs `filing_at`. |
| `blob` | 40 lowercase hex or null | Only when `merged`: the git blob id of the path at that latest merge commit (its final blob, read after the merge); `null` with `merged`: that merge deleted the path. Must be null when `merged` is false. |

## 3. What the site does with a chunk

Site state (one row): `through`, `seeded`, `gen`, `done_gen`, `next_part` (null: no generation open), `gen_seed`,
`gen_parts`, `gen_base`, `epoch`, `from` (contract 11: the last complete seed's `from_at`). Each request is handled in **one D1 transaction** (or a batch whose every write is
conditioned on the state it read), after OIDC verification. On any 400 or 409 nothing changes: no row, no state.

1. **400** (malformed) when: a field is missing or unknown (request or row; `epoch`, contract 11's `from_at` and
   contract 12's `contract` are required on every chunk); `contract` is not the integer 12; a type is wrong; `part` is out of range; `final` != (`part == parts - 1`); `through_at`
   is missing or unparsable on the final chunk, non-null on a non-final one, or more than 5 min ahead of the site's
   clock; `base_gen` is not an integer >= 0 (contract 11: seeds too); `from_at` is missing or unparsable on a seed's
   final chunk, or non-null on any other chunk; a row breaks section 2.4 (path shape, a path twice,
   `filing_at`/`pr` not both set or both null, `merged` without a filing, `blob` without `merged` or not 40 hex);
   more than 2,000 rows.
2. **409** (order), body `{"error": "<code>"}`, checked in this order:
   - any part: `epoch != state.epoch` [`stale_epoch`] (contract 10: prepared before an invalidate);
   - `part == 0`:
     - `gen <= state.gen` [`stale_gen`];
     - delta and `state.seeded == false` [`seed_required`] (never seeded, or invalidated);
     - delta and `state.gen != state.done_gen` [`gen_in_flight`] (a delta never takes over an incomplete
       generation; only a seed does);
     - `base_gen != state.done_gen` [`base_gen`]: a delta on another base, or (contract 11) a seed prepared before
       another generation completed (a second sender's delayed seed never replaces a later seed's rows).
   - `part > 0`: `state.next_part` is null, or any of `gen != state.gen`, `part != state.next_part`,
     `seed != state.gen_seed`, `parts != state.gen_parts`, `base_gen != state.gen_base` [`out_of_order`].
3. If `part == 0`: `state.gen = gen`, `gen_seed = seed`, `gen_parts = parts`, `gen_base = base_gen`. Then
   `state.next_part = part + 1`.
4. Stage every row (it replaces that path's `filing_at`, `pr`, `merged` and `blob` when the generation completes).
   `applied = rows.length`.
5. If `final`: the generation's rows reach the ledger; **a seed replaces the whole ledger** (a path the seed did not
   carry has no row afterwards; contract 10); `done_gen = gen`; `next_part = null`; a seed sets `seeded = true`,
   `through = through_at` (its own claim, even when older than the previous one: a store reset is published as it
   is) and (contract 11) `from = from_at`; a delta upserts its rows and sets `through = max(through, through_at)`.
6. Answer 200 (section 4).

## 4. Answer (every 200: probe, invalidate or chunk)

```json
{"ok": true, "contract": 12, "applied": 1, "throughAt": "2026-12-18T21:58:00.000Z", "seeded": true,
 "gen": 1766102400123, "doneGen": 1766102400123, "mainSha": "0123456789abcdef0123456789abcdef01234567", "epoch": 4}
```

Every key is required (`mainSha` too: explicit `null`).

| Field | Type | Meaning |
|---|---|---|
| `contract` | integer | `12`. Anything else: the sender puts nothing (ALERT, exit 7). |
| `applied` | integer | Rows written by this request (0 for a probe or an invalidate). |
| `throughAt` | ISO ms or null | `through` (null while unset). |
| `seeded` | boolean | A seed's final chunk applied since the last invalidate. |
| `gen` | integer >= 0 | The last generation whose part 0 was applied (0: none). |
| `doneGen` | integer, 0 <= doneGen <= gen | The last generation whose final chunk was applied. `gen > doneGen`: one in flight. |
| `mainSha` | 40 hex or null | The site's main commit **when usable** (section 7); `null` when the site has no usable main. |
| `epoch` | integer >= 0 | The invalidation epoch: only rises, each move to max(epoch + 1, now_ms) (r16 item 25; about 1.8e12, below 2^53). The sender only compares it (greater than any seen). |

The sender treats a missing or malformed field as no answer (`busy`: re-probe, seed next cycle). It checks that a
chunk's answer shows `applied == rows`, `gen` = its gen, `epoch` = its epoch, `doneGen` = its gen after the final
chunk (the previous `doneGen` before it) and `seeded` after the final chunk; otherwise `partial` (seed next).

## 5. Other status codes, and what the sender does

401/403 (OIDC), 404 (the action is off: the sender stops putting for the run, recording goes on), 413 (body too
large), 429/5xx (transient). The sender: 400/401/403/413 stop its puts for the run (ALERT); 409 re-probes and
seeds; 429/5xx/no answer re-probe and seed next cycle (a chunk may have landed unanswered; the next doubt
invalidates again).

**404 (r18).** The receiver answers a `pr_ledger_put` while shadow is off with 404 and the body
`{"error":"accept_shadow_disabled"}`, **without touching its ledger**: the last seed stays, and reads known/free
again once shadow is back on. So a 404 is **never an acknowledgement**, whatever its body (that one, any other, none,
whitespace, a BOM, UTF-16, any Content-Type, a proxy's page): it is treated like a 5xx (busy; the log names the
receiver's body when it is that one): the invalidate stays owed, the gate holds (nothing read), and the run (or the
off-mode shutdown) exits 7. r17 took the receiver's exact body for "off, nothing owed"; r15/r16 took any 404 so. The
off-mode shutdown must therefore run while the site's shadow is ON (rollout step 1) on a receiver older than
`claude/c12-epoch-r2`. **r18b:** that receiver (`b8e0429`) no longer returns this 404 for a valid invalidate or a
probe while shadow is off: it applies the invalidate (`epoch = max(epoch + 1, now_ms)`, `seeded = false`) and answers
200 with the 9 keys of section 4, so the sender's rule is unchanged (only that 200 acknowledges) and the off-mode
shutdown is green with shadow off. A chunk or a malformed body while shadow is off is still the 404 above (busy,
owed). An answer whose `epoch` is below one the sender has already seen is busy too (`epoch-rewound`, owed: a
restored site, section 8).

## 6. How the site reads the ledger (accept transaction, after signature verification)

The ledger is **UNKNOWN** unless all of these hold:

- `seeded` (no invalidate since the last complete seed);
- `gen == done_gen` (no generation in flight; an abandoned one stays in flight until a later seed completes);
- `through` is set and now - `through` <= 60 min;
- `receipt.received_at <= through`;
- the site's main is **usable** (section 7).

- (contract 11) `receipt.received_at >= from` (the last complete seed's `from_at`): the ledger has never read what
  was open into main before it. (contract 12) `from` is set: a head without one (NULL) is UNKNOWN, whatever deltas
  came since.

When known, per path: no row, or a row with `filing_at` null: "no open PR". A row with `merged: true`: "no open PR"
if the usable main has the path at exactly `blob` (`blob` null: the usable main lacks the path); otherwise (the
merge is not on the usable main) it **holds whatever its filing time** (the receiver's c11 rule: the merged content
is still to land). Any other row is a filing. A filing is `earlier_pr` when `filing_at` <= `receipt.received_at`
(ties count as earlier). The sender files every newly seen hold strictly after any claim it can have published
(section 9), so a receipt a claim covered is never outranked by a hold that began after it. A merged hold beside
another hold (or merges in the same second with different blobs) is put as a plain filing no later than `from_at`
(r12), so it holds every receipt the site can read, as a lone unlanded merged row does, until the merged PR retires.

## 7. The site's usable main

The site keeps its view of main (main_state / main_sync): a commit `main_sha`, the git blob id of every
`proofs|statements|reductions` path in it, and `main_observed_at`, the last time the site confirmed that `main_sha`
was GitHub's main head. The main is **usable** while `main_observed_at` is set, not after now, and now -
`main_observed_at` <= **30 min** (`MAIN_USABLE`, `tools/pr_ledger.py`). A missing or future `main_observed_at` is never
usable. Not usable: the reader reads UNKNOWN (section 6) and answers carry `mainSha: null` (the sender then
invalidates: `no-usable-main`).

Why 30 min: a usable main contains every merge older than about 30 min. The store's first catch-up after a reset lists
merged PRs back to 60 min (`MERGE_LOOKBACK` >= `MAIN_USABLE` + 2 x 120 s), and later catch-ups record every merge
after that. The first main the sender verifies after a reset is a usable main probed **after that first catch-up
committed** (r11: no main is verified, and nothing retired, before it) and that **contains the sender run's own
main** (r12: its trusted checkout), so a stale sync of the site cannot read a merge older than the lookback free;
every later site main must contain it (section 9). r13 (review: a checkout taken after a rewind of GitHub's main
does not contain the merges that rewind dropped): a merge the bootstrap catch-up's lookback finds (merged before the
coverage start `from_at`) is never put as `merged`: it is a plain filing (no later than `from_at`) until a verified
main contains its merge commit (it is then retired), so neither a blob on the site's main nor a rewound main reads
it free. A merge after the coverage start is in the rows as `merged`, held until the site has its blob. A merge older
than the lookback that a rewind dropped from main is outside the ledger (section 8). A site that cannot compare blob
ids must treat every `merged` row as a filing (safe; merged paths then stay held until retired).

## 8. Operator actions

**Release a closed PR.** r13 policy: a closed PR holds nothing, so a release changes nothing any more for the
paths it puts; it is kept for operators who mark a PR they do not expect back (a spam PR). Before r13 the ledger
never released a closed PR (a reopen was always possible), and an operator who decided a closed PR would not be
reopened (a spam PR, a PR over GitHub's file cap that hid its paths) released it in the store:

```sql
UPDATE merger_handoff.pr_ingest_gone g SET released_at = now() FROM merger_handoff.pr_ingest_pr r
WHERE g.pr = <N> AND r.pr = g.pr AND r.observed_at = g.observed_at AND g.state = 'CLOSED';
```

The next seed (or a delta naming the PR) puts its paths without it. (r14: the release moves the store generation,
through 040's trigger, so the next put is a seed. The trigger locks the ledger row after `pr_ingest_gone`: run it
with the ledger off, or retry it if PostgreSQL reports a deadlock with a writer in flight.) The release stands until the ledger reads the PR
again, which it does whenever the PR is updated (r11: a reopen and close between two catch-ups cannot be told from a
comment, so any update ends the release). The read records it again; seen open, it gets **new** filings (r13:
greatest(createdAt, that listing - 120 s, the certified floor + 1 ms, section 9) for every path, as any reopened
PR); seen closed, it holds nothing (r13).

**Stop, or reset the store.** Switch `.github/pr-ingest` to `off` and wait for a pr-ingest run that ends green
in that mode (r11): the site then reads UNKNOWN (acknowledged). Only then re-apply 040 or work on the store; switch
back to `shadow` afterwards (the next run seeds after a full sweep and catch-up).

**Incident: a D1 restore (r18b).** Restoring the receiver's D1 database (time travel or an import) is an operator
incident, never routine: **before** the restore switch `.github/pr-ingest` to `off` (or keep it on `shadow` only if
no pr-ingest.yml run can start until the end of this procedure) and wait until no run is in flight, and switch the
Worker's accept shadow and credit **off**; restore; then post a **fresh invalidate** (`epoch = max(epoch + 1, now_ms)`,
items 20 and 25; with `claude/c12-epoch-r2` the off-mode shutdown does it, shadow off or on, and must end green)
**before anything reads the ledger** (no shadow or credit read, no accept); only then switch shadow, then credit, then
`.github/pr-ingest` back on. A sender that meets a restored site mid-run (an epoch below one it has seen) treats it
as unacknowledged (`epoch-rewound`, owed, exit 7) and does not put on it.
r18e (Codex, r18b review P1 1): `max(epoch + 1, now_ms)` beats the restored epoch, but not an epoch issued after the
backup if the Worker clock is at or behind it. So after the fresh invalidate, compare its epoch (the off-mode
shutdown prints `site epoch N` and `invalidated at epoch N`) with the highest `site epoch` line in every
pr-ingest.yml run log since the backup was taken: it must be above all of them; if not, wait until the clock passes
that epoch and invalidate again, before any read. Every put and invalidate line prints its epoch from r18e on.

**Re-anchor after a main rewind.** When the site's usable main stops containing the last main the sender verified
(`pr_ingest_ledger.verified_main`), the sender invalidates the site (`main-not-descendant`); r15: and the run stops
(exit 6). r15, the **main-tip descent fence** (agreed with the site owner): the store also remembers the last main
tip a run verified (`pr_ingest_ledger.main_tip`, the run's own checkout); a run whose main does not descend from it
invalidates (`main-rewound`) and exits 6 before it reads anything. Both stay so (every run exits 6) until the
incident procedure below re-anchors: 040's reset clears `verified_main` and `main_tip`; clearing either by hand
alone would trust merges the store never recorded. (A re-run of an old workflow job whose checkout is behind the tip
also exits 6; the tip is not moved back. r18, Neon: such a run sets the hold too, below: a pure force-push to an
ancestor of the tip looks the same, so the operator clears the hold after checking that main was not rewound. r18c:
before the hold, the run reads GitHub's live main: if it is the tip or descends from it, the run's main was a stale
`GITHUB_SHA`, "Re-run failed jobs", logged, and the run goes on from the live main with no hold; a live read that
fails sets the hold, fail safe.) r16:
a run whose main has **diverged** from the tip (neither contains the other: a rewind) also sets
`pr_ingest_ledger.rewind_hold` (r18: as does a main behind the tip, and a site main that does not descend from the
verified one, `main-not-descendant`); while it is set, every run
invalidates (`rewind-hold`) and exits 6 before any GitHub read, whatever `main_tip` says. 040's reset keeps it; only
the import of the incident procedure (step 3) clears it. r18 (Codex): the hold is also read in the snapshot every put
is built from (`STORE_VIEW`), so a run already past its start-up check publishes nothing once another run has set it
(it invalidates, `rewind-hold`, and stops: exit 6); r17 checked it at start-up only, and such a run's next seed made
the site read known/free after the other run's invalidate. Whoever sets the hold invalidates after setting it, so a
seed snapshotted just before gets 409 `stale_epoch`.

**Rewinds of GitHub's main and older history (r13).** A rewind after the ledger's first verified main is the
receiver's `main_invalidate` (the receiver resets on a rewound main) and the sender's `main-not-descendant`. A rewind
before the store's coverage start is covered only within the bootstrap catch-up's merge lookback (60 min before
`from_at`, held until retired, section 7). Whoever rewinds main must switch the ledger off and reset it (above): a
merge older than the lookback that the rewind dropped is never read by the ledger, and its paths can read free
until an operator holds them by hand (there is no store row for them).

**Incident: a rewind of main (r14, review item 5; r15, review P1-3).** GitHub's main can only move backwards by a
force-push, and branch protection forbids one; a rewind is therefore an operator incident, never a normal event. The
ledger cannot cover it alone: a PR merged before the rewind whose merge the rewound main no longer has can land its
paths again, but a merge older than the bootstrap catch-up's lookback (60 min before the coverage start) is never read
by the reset store, has no store row, and its paths read free (r14 review P1-3: a PR merged at 10:00 and dropped by
the rewind reads free after a noon reset). r15 detects a rewind (exit 6, above); the procedure, in this order:

1. switch `.github/pr-ingest` to `off` and wait for a green off-mode run (the site reads UNKNOWN, acknowledged), and
   set the hold if no run has (r16; a rewind found by a person first):
   `UPDATE merger_handoff.pr_ingest_ledger SET rewind_hold = true WHERE singleton;`
2. reset the store: `UPDATE merger_handoff.pr_ingest_ledger SET revision = 3;`, then re-apply 040 (its first
   application of revision 10 resets everything, `verified_main` and `main_tip` included, as above; it keeps
   `rewind_hold`);
3. **import the rewind's holds (a precondition for step 4)**: every proof path that differs between the pre-rewind
   main `PRE` (the last tip before the force-push: `pr_ingest_ledger.main_tip` before step 2, or the push's own
   "forced update" line) and the post-rewind main `POST` is held, by a synthetic hold that the ledger never reads
   from GitHub. In a clone with both commits:

   ```sh
   PATHS='^(proofs|statements|reductions)/[A-Za-z0-9_.'"'"'-]+\.lean$'
   { git diff --name-only --no-renames "$POST" "$PRE" -- proofs statements reductions
     git log --format= --name-only --no-renames "$POST..$PRE" -- proofs statements reductions
   } | grep -E "$PATHS" | sort -u > rewind-paths.txt
   ```

   (`git diff` lists every path whose content differs between the two tips; `git log POST..PRE` adds every path a
   dropped commit touched, also one changed and changed back.) Then, in one psql session, with the ledger still
   `off`, where N is a number above 999,999,999 (never a GitHub PR number: the ledger never lists or reads it) and
   `<PRE>` the 40-hex pre-rewind tip:

   ```sql
   BEGIN;
   CREATE TEMP TABLE rewind (path text) ON COMMIT DROP;
   \copy rewind FROM 'rewind-paths.txt'
   INSERT INTO merger_handoff.pr_ingest_pr (pr, created_at, first_seen, observed_at, head, draft, sweep, reason, listed_at)
       VALUES (N, '2000-01-01T00:00:00Z', now(), now(), '<PRE>', false, 0, NULL, NULL);
   INSERT INTO merger_handoff.pr_ingest_path (pr, path, first_seen, filing_at)
       SELECT N, path, now(), '2000-01-01T00:00:00Z' FROM rewind;
   INSERT INTO merger_handoff.pr_ingest_file (pr, head, path, blob, mode, reason, observed_at, main)
       SELECT N, r.head, a.path, NULL, NULL, 'listing-only', r.observed_at, r.head
       FROM merger_handoff.pr_ingest_pr r JOIN merger_handoff.pr_ingest_path a ON a.pr = r.pr WHERE r.pr = N;
   INSERT INTO merger_handoff.pr_ingest_gone (pr, observed_at, state, checked_at)
       SELECT pr, observed_at, 'OPEN', now() FROM merger_handoff.pr_ingest_pr WHERE pr = N;
   SELECT count(*) FROM merger_handoff.pr_ingest_path WHERE pr = N;   -- = wc -l < rewind-paths.txt
   UPDATE merger_handoff.pr_ingest_ledger SET rewind_hold = false WHERE singleton;   -- r16: the import is done
   COMMIT;
   ```

   The last statement (r16) is what lets the ledger run again: until it commits, every run invalidates and exits 6
   (`rewind-hold`), in any mode the workflow runs it, so coverage cannot start before the holds are in. Run it only
   in this transaction, after the count matches;

   The row is an open hold (state `OPEN`: open elsewhere) on every listed path, filed in 2000: every receipt on
   those paths reads held (never free) for as long as it stays. It has a gone row at its observation, so it is
   never "vanished" and never read by number. An operator ends it once every dropped change is accounted for
   (re-landed, or abandoned): `UPDATE merger_handoff.pr_ingest_gone SET state = 'CLOSED' WHERE pr = N;` (a closed
   PR holds nothing; the next put is a seed). Any later 040 reset deletes its gone row: delete the hold first
   (`DELETE FROM merger_handoff.pr_ingest_gone WHERE pr = N;`, then the same from `pr_ingest_file`,
   `pr_ingest_path` and `pr_ingest_pr`, in that order) and import it again after the reset, or the ledger tries to read PR N from GitHub and fails every cycle (unknown, never free);
4. switch back to `shadow`: the next run records the post-rewind main as its tip and reseeds after a full sweep and
   its catch-up (whose merge lookback starts from the rewound main's history). **Coverage stays off until step 3 is
   done**: do not switch to `shadow` before the holds are imported (r16: the sender checks it, `rewind_hold`, exit 6).

Until step 4 completes the site reads UNKNOWN, which is the safe answer.

## 9. What the sender guarantees (r16; r18)

- **One sender**: the `pr-ingest` concurrency group and a file lock. r13 (review P1-2), for a second sender anyway: a
  delta only on the site generation and epoch of this sender's own last complete put (`doneGen`, `epoch`). r14
  (review P1-2): and only while the **store generation** (`pr_ingest_ledger.store_gen`, shown in the store view) is
  the one this sender's own last put read or its own last write left. Every store write moves it: each catch-up
  chunk, vanished-PR record, sweep page and main binding (each in one transaction that reads the generation under the
  writers' locks before and after the write; the chain goes on only when "before" is the sender's own), and any other
  write through 040's statement triggers (an operator's release, a manual fix, the merger's blob mode). Otherwise a
  seed: another sender's committed chunk (r13 tracked only the claim, so B's 100 committed merged PRs of a crashed
  101-PR catch-up, or B's record of a merged PR that did not move the claim, were missing from A's delta).
  r15 (review P1-2): **one snapshot**: the generation, the claim (`caught_up_through`), the coverage start, the
  hidden PRs and the rows of a put are read in ONE `REPEATABLE READ, READ ONLY` transaction (r14 read the view and
  the rows in two: B's record of a PR as too-many-files in between went out as A's delta tombstone, and B's
  committed merge as an empty delta on A's older generation). A delta's rows are read only when the site's state is
  this sender's own and its own generation is the snapshot's; otherwise the rows are read again, as a seed, in a new
  snapshot that is checked again. And (040 revision 9) **every write that changes what a put publishes** moves the
  generation, the ledger's and the state row's own columns included (`coverage_from`, `caught_up_through`,
  `caught_up_sweep`, `verified_main`, `from_sweep`, `through_at`, `complete_sweep`, ...; r14: only the PR tables, so
  `coverage_from` moved by hand from 09:00 to 11:00 went out as a delta that kept 09:00), every pace column
  excepted, and **once per transaction** (r14: once per statement, thousands of times per chunk inside PL/pgSQL
  loops): a statement trigger on each of the five tables bumps on the transaction's first write only (a
  transaction-local marker), and the ledger row's own trigger bumps on any non-pace change and keeps a second
  explicit bump of the same transaction at the first. A reader sees a transaction's writes together with its bump.
- **The main tip (r15)**: the store keeps the last main tip a run verified (`pr_ingest_ledger.main_tip`): a run whose
  main does not descend from it (GitHub compare), or a site main that does not descend from the verified one,
  invalidates and stops (exit 6) until the incident procedure of section 8 re-anchors (040's reset clears both).
  r16: a main that has diverged from the tip also sets `pr_ingest_ledger.rewind_hold`, which the reset keeps: every
  run then invalidates (`rewind-hold`) and exits 6 before reading anything, until the rewind's holds are imported
  (section 8, step 3, whose last statement clears it).
- **Quiet doubts (r16, review P1)**: a persistent doubt posts no new invalidate only when the probe is unchanged
  and the store has not moved since the acknowledged one (the same `store_gen`; a bootstrap doubt: the same phase).
  Any store write in between may have let another sender snapshot a publishable store at that epoch: a fresh
  invalidate then fences its chunks (409 `stale_epoch`). r18 (review P1-2): only the bootstrap doubts and `hidden`
  (read from the post-probe snapshot) may be quiet (`QUIET`); every other doubt posts every time.
- **The claim and the coverage start (r15, review P2)**: a claim earlier than the coverage start (a runner whose clock
  is behind the one that set it, by as little as 1 s) is not sent: the site would 400 a seed whose `from_at` is after
  its `through_at` (and the run exit 7). The sender invalidates (`claim-before-coverage`) and tries again later.
- **The bootstrap (r13, review P1-1)**: between the first complete sweep after the store's reset and the commit of
  the catch-up after it, no ledger sweep page runs (040 refuses one): the bootstrap catch-up's floor and the coverage
  start are that sweep's own bound, never a later page's (a page lists open PRs only, so it raised the floor past a
  PR closed in between).
- **Certified time**: every "now" the ledger turns into a bound, a claim or a filing is min(runner clock, database
  clock). A ledger sweep's tail is least(`scan_started`, its first page's certified time) - 120 s.
- **The claim** (`through_at` of a final chunk) is min(`pr_ingest_ledger.caught_up_through`, certified now - 120 s),
  floored to the ms (r12: the last claim a catch-up certified, never the store's watermark `through_at`, which a page
  of the next sweep raises past PRs opened and closed, or merged, since the catch-up: no sweep page lists those).
  Every (PR, path) association that existed in [`from_at`, claim] is in the gen's rows or already on the site. A
  catch-up settled (a single-request pass) and read every listed PR (open, closed or merged) by number, from the
  previous certified claim - 120 s on (r12; the store's watermark only before the first one); a PR a by-number read
  cannot return fails the catch-up.
- **The coverage start** (`from_at` of a seed's final chunk, r12) is `pr_ingest_ledger.coverage_from`, the floor of
  the first catch-up after the store's reset: every PR open into main at or after it was listed by a complete sweep
  or by that catch-up (it lists every PR updated since floor - 120 s). A PR closed or merged before it was never
  read, so a receipt before it is not covered (UNKNOWN).
- **Reopened PRs (r14, review P1-1)**: a PR the store recorded closed (or released) and read again open or merged is
  filed exactly as a PR never seen: greatest(createdAt, floor), the previous certified claim + 1 ms. The reopen came
  after that claim (a catch-up that read it open would have recorded it open), so receipts the claim covered keep
  their place, and every receipt after it is held. r13 filed it at that read's listing time - 120 s: with 5-min
  catch-ups, a PR reopened at 11:04 was filed at 11:08:01, and the receipts of 11:06 and 11:08 read free while it was
  open.
- **Filing times**: the floor is `pr_ingest_ledger.caught_up_through` + 1 ms: the last claim a committed catch-up
  certified (r11; NULL, no floor, until the first catch-up commits, and never the bound of the sweep or catch-up
  being certified, so the first seed files every PR it finds, merged ones included, at its createdAt). A
  PR's createdAt for the paths of its first observation, except that a PR never listed before is filed at
  greatest(createdAt, floor), and (r14) so is a PR recorded closed (or released) and read again open or merged; a
  path new to a PR seen with a complete list, or
  back after a complete list did not show it, at greatest(createdAt, that listing's request time - 120 s, floor).
  Never later than the push (or the reopen). A filing is moved after a claim only when that claim certified the PR could not have been holding
  the path then (not open into main, or that path not in its complete list); a claim the sender published from a
  sweep page alone (no catch-up since) does not move the floor, so such filings stay earlier (held), never later.
- **Holds**: open PRs (r13 policy: a closed PR holds nothing; it is recorded closed, also when opened and closed
  between two catch-ups, so that a reopen is a new hold); PRs open into another branch; renamed paths on both sides (REST `previous_filename`, r11: the PR's head read
  after those pages must be the GraphQL list's head, else the read fails and is retried); merged PRs, recorded with
  their final list and blob ids read after the merge (freed by the site, section 6, or retired, below).
- **Merged rows**: `merged: true` only when every hold of the path is a merged PR and the latest merge is known;
  merges in the same second with different blobs, or any other hold beside them, give a plain filing at
  min(the earliest hold, `from_at`) with the latest merged PR (r12: held for every receipt the site can read, as
  section 6 holds an unlanded merged row; once the merged PR retires the row is the other holds' own filing). r13: a
  merge before the coverage start (the bootstrap lookback's) counts as such a plain hold, alone too (section 7).
- **Retirement and the verified main**: each cycle the sender probes; the site's `mainSha` M must contain the last
  verified main (GitHub REST compare: ahead or identical), else the site is invalidated (a compare GitHub refuses for
  a rate limit or the budget is the run's `throttled` / `budget` doubt, which stops the run even when its
  invalidate fails, r11/r12); M then becomes the verified main (r11: the first one only after the store's bootstrap
  catch-up committed; r12: and only if M contains the run's own main, else `main-behind`), and each unretired merged
  PR whose merge commit M contains (30 compares a cycle, rotating; each pair once a run) is retired. A merged PR
  over GitHub's 3,000-file cap keeps the ledger unknown until it is retired.
- **Seeds**: the first put of a run, after any invalidate, after a complete sweep (which itself waits for a catch-up
  begun after it), after any store write that raised, after a 409, 429/5xx/no answer, a partial answer, or whenever
  the site's state shows a generation in flight or a `through` ahead of the store's claim. A seed carries the held
  paths only, `base_gen` = the site's `doneGen` of the cycle's probe and (final chunk) `from_at`. Otherwise a delta
  (the paths of the PRs re-recorded or retired since the last put) with `base_gen` = the site's `doneGen`. r13: also a
  seed whenever the site's `doneGen`/`epoch` is not this sender's own last put, or the store's claim moved other than
  by this sender's own catch-ups (first bullet).
- **Shutdown, doubts and refusals (r13, r14, r15)**: every shutdown and (r14) every doubt posts an invalidate and
  needs an epoch greater than any this sender has seen (r15: a doubt that lasts, posts again only when a probe shows
  the site could have been seeded since, section 2.2); a refusal (also an answer that is not `contract: 12`) makes the run
  exit 7 (section 2.2).
- **Request rates (sweep speed on r14)**: caps, never targets. Every GitHub request and every site exchange (probe,
  invalidate, chunk) is reserved in the store before it is made (`pr_ingest_ledger.pace_hour`, `pace_github`,
  `pace_site`: one atomic UPDATE shared by every runner, kept across crashes); past 1,500 GitHub requests or 3,000
  site exchanges in the hour the reservation is refused: no more GitHub requests (exit 4, retried the next hour) or
  no more puts. An invalidate (and the probe it needs) is safety-critical: it is reserved too (also on the no-040 path
  and in the off mode's shutdown: r17, the workflow's shutdown step has the writer store; r16's had none, so it was
  never reserved) and counted past the cap, up to `URGENT_SITE_CAP` (r17: 2 x 3,000 an hour, r16: 10^9; past it,
  refused and owed, exit 7), and a store that cannot be read does not stop it (fail safe). r17: after an unanswered
  invalidate or probe the next one waits `URGENT_BACKOFF` (30 s doubling to 15 min, the debt owed meanwhile), and a
  GitHub back-off that would start the next request after the run's deadline stops the run instead (exit 3). r18
  (review P2): **no GitHub request starts at or after the run's deadline** (`Deadline`: the listing stops, the cut
  step is a doubt, `deadline`, invalidated; not exit 3); the site exchanges of that last cycle (its put or
  invalidate) still go out. r18c: the `deadline` doubt only when the cycle the deadline cut already wrote to the
  site (a chunk or an invalidate) or an invalidate is owed; otherwise no invalidate, nothing owed (the last
  acknowledged state ages out), as at the run's time limit. r18f: reverted, every deadline invalidates (r18b's rule;
  owed, exit 7, unless acknowledged), and the first cycle (its gate) always runs.
  Each cap is checked only for what a reservation asks for (r17: an invalidate counted past
  3,000 site exchanges refused every GitHub reservation of the hour). The sweep page slot is **claimed**: `PAGE_SQL`
  updates `pace_page_at` only when the slot is free, so of two runners that waited for the same slot one pages and
  the other waits (r17 wrote it unconditionally: both paged). r18d: free is read on the database's clock only
  (`clock_timestamp()` under the row lock: no slot, one at or before it, or a value more than 12 s ahead of it, which
  only an older sender's fast clock wrote), and the new slot is the database's now + 6 s (r18 compared with the
  claimer's clock and kept greatest(slot, its now + 6 s): two runners ~15 s slow both saw the slot far ahead, left it
  unchanged and both paged). A runner's own clock only sizes its wait before the claim.
  The site main doubts and `claim-before-coverage` post every cycle and pause 15-30 s
  between cycles (`LASTING`): about 2 site exchanges per 15-30 s while they last (r16/r17: quiet; r15: no pause).
  The reservation takes the ledger row's lock before it reads the hour, and its hour never moves
  back (the hour returned is the one the request counts in). A cap never delays an invalidate: a cycle whose store
  cannot be published (no complete sweep, or none caught up) first posts its own invalidate, an owed one is retried
  first, and until the site acknowledges it the cycle reads nothing (it pauses 15-30 s and retries); r18: a 404 to it,
  any body, is no answer either (r17 went on at once on the receiver's `{"error":"accept_shadow_disabled"}`); a
  refusal stops the listing (owed, exit 7). A complete sweep starts one hour
  after the previous one started (`sweep_listed_at`), whatever its length; EVERY sweep page (steady state too) starts
  at least 6 s after the previous one, also across runs (`pace_page_at`); GitHub request starts are paced by the wall
  clock (a bucket of 3, one per 5 s: at most 723 an hour) and back off after a failed read (429, timeout); after a
  busy site answer (429, 5xx, none) no put is tried for 30 s, doubling to 15 min; catch-ups every 5 min from each
  one's start. Simulated at 59k open PRs: about 590 GitHub / 1,160 site requests an hour in the steady state, 580 /
  580 in the bootstrap (801094f: 730 / 1,436 steady).

## 10. What the receiver must implement (contract 12, vs c11 on main `32a6736` and c11b `c3baa0a`)

c11 (`lib/submitstore.ts`, `app/` `acceptshadow.ts`) implements contract 10 with the epoch, the seed that replaces
the ledger, the usable-main gate and the c11 merged rule (an unlanded `merged` row holds whatever its filing time).
Contract 11 needs these receiver changes (items 1-6: r12; items 7-12: r13, from the review of a receiver built
to items 1-6, which still read free in the cases below):

1. **Answer `contract: 11`** (`PR_LEDGER_CONTRACT`; contract 12: `12`, item 13). An r12 sender puts nothing to a
   site that answers 10.
2. **Refuse contract-10 chunks**: `from_at` is a required key on every chunk (400 when missing; 400 when not null on
   a non-final chunk or on a delta; 400 when missing or not ISO 8601 on a seed's final chunk). A sender before r12
   sends no `from_at`, so its chunks never land. (Probes keep their shape; contract 12 adds `contract` to
   invalidates, item 14.)
3. **Check a seed's base**: `base_gen` is an integer >= 0 on every chunk, seeds included (400 otherwise). On part 0,
   after `stale_epoch` and `stale_gen`, a seed whose `base_gen` != `state.done_gen` is a 409 `base_gen` (the delta
   checks `seed_required` and `gen_in_flight` first, as before). Later parts keep the `out_of_order` check on
   `gen_base`. In the same transaction (or the same conditioned batch) as the rest of the chunk's checks: a seed
   whose part 0 read `done_gen` = X must not apply if another final chunk moved `done_gen` in between.
4. **Store and read the coverage start**: on a seed's final chunk, `state.from = from_at` (with `seeded`, `through`);
   the reader is UNKNOWN when `receipt.received_at < from` (section 6). Deltas never change `from`.
5. **Rollout invalidates old coverage**: the migration that adds `from` also sets `epoch = epoch + 1`,
   `seeded = false`, `next_part = null`, so no contract-10 seed stays readable; the first r12 seed sets `from`.
6. **Run the vectors** of section 11 against the receiver's own route (they are FakeSite's answers).
7. **A head row without a coverage start is UNKNOWN**: `ledgerKnown` also requires `h.from_at IS NOT NULL`. Where the
   receiver adds the column at runtime (`ADD COLUMN from_at`), the same step invalidates (`epoch + 1`,
   `seeded = false`, `next_part = null`): a head row written before the column existed has `from_at` NULL and must
   never read known, nor become known by a delta.
8. **One schema**: `PR_LEDGER_HEAD_DDL` (`lib/submitstore.ts`, about line 600) creates the head table with every
   column the D1 migration adds (`from_at`, `epoch`, `gen_base`); a database created from the DDL and one migrated
   must be the same (the r5 migration-name collision, `duplicate column epoch`, is the same class of drift and is
   still open on the receiver).
9. **The empty-head INSERT is conditioned too**: the INSERT that creates the head row when there is none
   (`acceptshadow.ts`, about line 1111) applies only `AND base_gen = 0` (an empty site's `doneGen` is 0): a chunk
   naming another base against an empty head is a 409 `base_gen`, as against an existing one, and never creates the
   head.
10. **Staged rows of an older generation are deleted at rollout**: the migration deletes every staged (not yet
    final) row together with the invalidation of item 5, so no contract-10 generation's part can complete later.
11. **Rollout order**: the receiver (items 1-10) first; then an acknowledged invalidation of the old coverage (a probe
    showing `contract: 11`, `seeded: false` at the new epoch); then the sender (040 revision 7; contract 12: see
    "Rollout of contract 12" above). A Postgres reset of
    the sender's store sends nothing to the site, and an r12/r13 sender refuses (and so cannot invalidate) a
    contract-10 receiver: a site still seeded by an r10/r11 sender would otherwise read that seed for up to 60 min.
12. **Rollback of the receiver** (back to contract 10) needs the same care in reverse: switch `.github/pr-ingest` to
    `off` and wait for a green shutdown run (the site acknowledged an invalidate, section 8) first; the receiver's
    rollback then also invalidates (`epoch + 1`, `seeded = false`, staged rows deleted), because a contract-10 reader
    ignores `from` and would read a contract-11 seed for receipts before its coverage start. A sender left running
    against a contract-10 receiver refuses it and exits 7 every run (r13).

**Receiver must (contract 12, r14)**, on top of items 1-12:

13. **Answer `contract: 12`** (`PR_LEDGER_CONTRACT`) on every 200 (probe, invalidate, chunk). An r14 sender puts
    nothing to a site that answers 11 and exits 7.
14. **Require `contract: 12` on every chunk and every invalidate**: the key is required (400 when missing) and must
    be the integer 12 (400 otherwise; `"12"`, `12.0` and `11` are 400). Probes keep their shape (`{"probe": true}`,
    any other key a 400). This is what fences r12/r13 senders out (they speak contract 11 and never send the key).
15. **`invalidate` and the receiver's own `ledgerMainReset` also set `from_at = NULL`** (with `epoch + 1`; r16 item 25:
    `max(epoch + 1, now_ms)`,
    `seeded = false`, `next_part = null`), so a head can never keep a coverage start across an invalidation: after a
    rollback to c11 and a re-upgrade, the next seed sets it again (r13 review: otherwise the re-upgrade is a no-op).
16. **A seeded head with `from_at` NULL reads UNKNOWN** (item 7), and a delta never sets `from_at` (vector 54-55).
17. **Column adds tolerate an existing column**: the runtime upgrade and the D1 migrations (`0017`-style
    `ALTER TABLE ... ADD COLUMN`) must not fail with `duplicate column` when the other path already added it (the
    r13 review hit `duplicate column from_at` running 0017 after the runtime upgrade, and the older
    `duplicate column epoch` of the r5 migration name). D1 has no `ADD COLUMN IF NOT EXISTS`: check
    `pragma_table_info` first, or create the column in exactly one place.
18. **Run vectors 1-66** against the receiver's own route. Vectors 42-66 are new in contract 12: a contract-11 chunk
    and invalidate refused (42-45), a foreign seed with another `from_at` then a delta (46-48), `from_at` on the final
    chunk of a multi-part seed (49-51), a merged row filed after the receipt (52-53), a seeded head with `from_at`
    NULL (54-56), an empty head with `base_gen != 0` and the 409 precedence (57-62), malformed `from_at` (63-66).
    Vectors 1-41 now carry `"contract": 12` on every chunk and invalidate (numbers unchanged). Every chunk and
    invalidate vector fails against a contract-11 receiver (it refuses the unknown key, or answers 11).

**Receiver must (r15, from the review of r14 + receiver c12)**, on top of items 1-18. The sender does not change
the wire; these are for the site (the sender's repository does not change receiver code):

19. **Bind the coverage to the contract-12 writer: `c12_gen` instead of the c12 mark row.** The mark is never
    re-armed (`acceptshadow.ts` about lines 987-995, the rollback SQL line 15): a c12 seed, an invalidate, a rollback
    to c11, a c11 seed with a non-NULL `from_at`, then a re-upgrade: neither rollout invalidates, and the omitted
    path reads free; a draining c11 Worker that seeds after the mark does the same, and a backup restored with the
    mark brings back an old epoch. Instead: a head column `c12_gen`. **Every contract-12 seed's final chunk sets
    `c12_gen = done_gen`** (the gen it completes), and a contract-12 delta's final chunk sets it only when
    `c12_gen` equalled the `done_gen` it built on (its `base_gen`). **`ledgerKnown` also requires `c12_gen =
    done_gen`**. Any generation completed by older code (a c11 Worker draining, a rolled-back receiver) advances
    `done_gen` without touching `c12_gen`, so it reads UNKNOWN by construction, until the next contract-12 seed.
    Rollback and restore then need no memory. Vectors 74-76.
20. **After a backup restore** of the receiver's database (D1 time travel or an export): stop every publisher
    (`.github/pr-ingest` `off`, and no pr-ingest.yml run in flight), then invalidate (r16, item 25: `epoch =
    max(epoch + 1, now_ms)`, `seeded = false`, `next_part = null`, `from = null`, staged rows deleted) before anything
    reads it, and only then switch the ledger back on. A restored head may hold an older epoch that a chunk prepared
    since would match.
21. **Reject duplicate JSON keys after decoding**: a body with any key twice (`"contract": 12, "contract": 1.2e1`,
    `"contract": 11, "contract": 12`, a duplicated `gen` or `reason`) is a 400. Tokenize the body (or decode with a
    duplicate check) and require exactly one `contract`, one `gen` and one `reason` where they belong; a decoder that
    keeps the last value took both bodies above with 200. Vectors 67-71.
22. **The rollback SQL guards its stage DELETE** (deletes only staged rows of a generation that is not complete, in
    the same transaction as its invalidation) **and upserts on an empty head** (`INSERT ... ON CONFLICT DO UPDATE`:
    on a site with no head row the rollback still writes `epoch + 1` (r16 item 25: `max(epoch + 1, now_ms)`),
    `seeded = false`, `from = null`; r14's update
    did nothing there).
23. **Refuse a seed whose `from_at` is after its `through_at`** (400, as c12 does; vector 77). The r15 sender never
    sends one (it invalidates with `claim-before-coverage` instead).
24. **Accept any positive integer `pr`** in a row: the incident procedure of section 8 imports synthetic holds with
    numbers above 999,999,999 (never a GitHub PR). And **run vectors 1-78** against the receiver's own route
    (r18d: vector 78, the `epoch + 1` branch of item 25 with the receiver's clock an hour behind, is part of the
    block the receiver copies; its own copy of the vectors file must include it).

**Receiver must (r16, from the review of r15 + receiver c12 `9c9cae7`)**, on top of items 1-24 (receiver P2; the
sender does not change the wire):

25. **An invalidate sets `epoch = max(epoch + 1, now_ms)`** (the receiver's clock in milliseconds since 1970), not
    `epoch + 1` alone, and the restore procedure (item 20) invalidates first, before the ledger is switched back on.
    A restored backup brings back an old epoch; with `epoch + 1` a chunk prepared (and fenced) at an epoch after the
    backup could match the restored head's next epoch and be accepted again. With `now_ms` every invalidate after a
    restore lands above any epoch issued before it (epochs stay integers, increasing, below 2^53). The sender only
    needs each acknowledged epoch to be greater than any it has seen, which holds. r18b: `claude/c12-epoch-r2`
    (`b8e0429`) applies the rule to every epoch move: invalidate (insert and on-conflict), the rollout, the main
    reset (`main_invalidate`) and the rollback SQL; vectors 9 onward carry the resulting epochs (section 11) and
    vector 78 the `epoch + 1` branch (a clock behind the last epoch).
26. **(r18b, `claude/c12-epoch-r2`) With shadow off**, a valid invalidate is applied (item 25) and answered 200 with
    the 9 keys (`seeded: false`, the higher epoch), and a valid probe is answered 200; a chunk or a malformed body is
    404 `{"error":"accept_shadow_disabled"}`, nothing applied; a seed prepared before such an invalidate gets 409
    `stale_epoch` once shadow is back on. The sender still never takes a 404 as an acknowledgement.

What the wire shows of the r12 review (vectors 35-41): every invalidate moves the epoch, also on an unseeded site
(a second shutdown voids a seed staged since the first, review P1-3), and a delta on a `base_gen` that is not the
site's `doneGen` is a 409 `base_gen` (review P1-2; the sender-side half, a delta only on its own last generation,
epoch and store claim, is in section 9). Review P1-1 (no sweep page before the bootstrap catch-up) and P1-4 (a merge
before the coverage start is a plain hold) change only what the sender puts, not the wire.

## 11. Test vectors

The block below is the contract's test suite, run verbatim by `tests/test_pr_ledger.py`
(`ContractVectorTest`) against `FakeSite`. A receiver passes when it answers each line the same way. One JSON object
per line, applied in order to one site:

- start: empty state (`gen 0`, `doneGen 0`, `seeded false`, `epoch 0`), the site's clock at `now`, a usable main
  (`main_sha` 40 x `e`, confirmed at `now`) without any path;
- (r18b, item 25) every invalidate sets `epoch = max(epoch + 1, now_ms)`, `now_ms` the site's clock (`now`) in
  milliseconds since 1970: the first one at 2026-12-18T12:00:00.000Z gives 1797595200000, and the next ones at the
  same `now` (35, 37) or an earlier one (78: the clock set back an hour) add 1. r10-r18's vectors used `epoch + 1`
  (1, 2, 3); a receiver still on `epoch + 1` fails 9 onward;
- `main` (optional, before the request): `{"blobs": {path: blob}}` sets the usable main's blobs, `{"observed": X}`
  sets `main_observed_at` to X minutes before now (negative: in the future; null: missing);
- `request` (optional): the body sent (with `action` and `oidc` added by a real sender); `status`: 200, 400 or 409;
  `error`: the 409 code; `answer`: keys the 200 answer must have with these values;
- `read`: what the reader answers for a receipt received at `through`, or (contract 11) at `read_at` when the line
  has it (`"unknown"`, or path -> filing / null).
- (contract 12) `fresh: true` (before anything else on the line): start again from a new, empty site (the start
  state above; the clock is kept);
- (contract 12) `head: {"from_at": null}`: set the head row's coverage start to NULL in place (a head written before
  the column existed), before the request;
- (r15) `raw` (instead of `request`): the body exactly as sent, as JSON text (a duplicate key cannot be written as a
  JSON object); the receiver decodes it itself. `old: true`: the request is applied as older code (a contract-11
  receiver) would: no `contract` key is required, the answer says `contract: 11`, and `c12_gen` does not move
  (section 10, item 19);
- (contract 12) `hold`: path -> whether the path holds a receipt received at `read_at` (`true`: a filing at or before
  it, or a `merged` row whose blob the usable main does not have, whatever its filing time; `false`: free, or a plain
  filing after it). `null` would mean unknown; lines with `hold` always read known.

<!-- contract-12-vectors -->
```jsonl
{"n": 1, "now": "2026-12-18T12:00:00.000Z", "request": {"probe": true}, "status": 200, "answer": {"seeded": false, "gen": 0, "doneGen": 0, "contract": 12, "epoch": 0, "mainSha": "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee"}}
{"n": 2, "request": {"probe": true, "x": 1}, "status": 400}
{"n": 3, "request": {"gen": 1, "part": 0, "parts": 1, "seed": false, "base_gen": 0, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": null, "epoch": 0, "rows": [], "contract": 12}, "status": 409, "error": "seed_required"}
{"n": 4, "request": {"gen": 1, "part": 0, "parts": 1, "seed": true, "base_gen": 0, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 0, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 1, "seeded": true, "applied": 1}, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 5, "request": {"gen": 10, "part": 0, "parts": 3, "seed": true, "base_gen": 1, "final": false, "through_at": null, "from_at": null, "epoch": 0, "rows": [{"path": "proofs/a.lean", "filing_at": null, "pr": null, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"gen": 10, "doneGen": 1}, "read": "unknown"}
{"n": 6, "request": {"gen": 11, "part": 0, "parts": 1, "seed": false, "base_gen": 1, "final": true, "through_at": "2026-12-18T11:41:00.000Z", "from_at": null, "epoch": 0, "rows": [], "contract": 12}, "status": 409, "error": "gen_in_flight", "read": "unknown"}
{"n": 7, "request": {"gen": 10, "part": 1, "parts": 3, "seed": true, "base_gen": 1, "final": false, "through_at": "2026-12-18T11:40:00.000Z", "from_at": null, "epoch": 0, "rows": [], "contract": 12}, "status": 400, "read": "unknown"}
{"n": 8, "request": {"gen": 12, "part": 0, "parts": 1, "seed": true, "base_gen": 1, "final": true, "through_at": "2026-12-18T11:42:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 0, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}, {"path": "proofs/b.lean", "filing_at": "2026-12-18T10:30:00.000Z", "pr": 6, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 12, "seeded": true}, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z", "proofs/b.lean": "2026-12-18T10:30:00.000Z"}}
{"n": 9, "request": {"invalidate": true, "reason": "hidden", "contract": 12}, "status": 200, "answer": {"seeded": false, "epoch": 1797595200000, "applied": 0}, "read": "unknown"}
{"n": 10, "request": {"gen": 13, "part": 0, "parts": 1, "seed": false, "base_gen": 12, "final": true, "through_at": "2026-12-18T11:43:00.000Z", "from_at": null, "epoch": 1797595200000, "rows": [], "contract": 12}, "status": 409, "error": "seed_required", "read": "unknown"}
{"n": 11, "request": {"gen": 13, "part": 0, "parts": 1, "seed": true, "base_gen": 12, "final": true, "through_at": "2026-12-18T11:43:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 0, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}], "contract": 12}, "status": 409, "error": "stale_epoch", "read": "unknown"}
{"n": 12, "request": {"gen": 13, "part": 0, "parts": 1, "seed": true, "base_gen": 12, "final": true, "through_at": "2026-12-18T11:43:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "rows": [], "contract": 12}, "status": 400, "read": "unknown"}
{"n": 13, "request": {"gen": 13, "part": 0, "parts": 1, "seed": true, "base_gen": 12, "final": true, "through_at": "2026-12-18T11:43:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 1797595200000, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": true, "blob": "0123456789abcdef0123456789abcdef01234567"}, {"path": "proofs/b.lean", "filing_at": "2026-12-18T10:30:00.000Z", "pr": 6, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 13, "seeded": true, "epoch": 1797595200000}, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z", "proofs/b.lean": "2026-12-18T10:30:00.000Z"}}
{"n": 14, "main": {"blobs": {"proofs/a.lean": "0123456789abcdef0123456789abcdef01234567"}}, "read": {"proofs/a.lean": null, "proofs/b.lean": "2026-12-18T10:30:00.000Z"}}
{"n": 15, "request": {"gen": 14, "part": 0, "parts": 1, "seed": true, "base_gen": 13, "final": true, "through_at": "2026-12-18T11:44:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 1797595200000, "rows": [{"path": "proofs/c.lean", "filing_at": "2026-12-18T11:00:00.000Z", "pr": 7, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 14}, "read": {"proofs/a.lean": null, "proofs/b.lean": null, "proofs/c.lean": "2026-12-18T11:00:00.000Z"}}
{"n": 16, "request": {"gen": 15, "part": 0, "parts": 1, "seed": false, "base_gen": 14, "final": true, "through_at": "2026-12-18T11:45:00.000Z", "from_at": null, "epoch": 1797595200000, "rows": [{"path": "proofs/c.lean", "filing_at": null, "pr": null, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 15, "throughAt": "2026-12-18T11:45:00.000Z"}, "read": {"proofs/c.lean": null}}
{"n": 17, "main": {"observed": 31}, "request": {"probe": true}, "status": 200, "answer": {"mainSha": null}, "read": "unknown"}
{"n": 18, "main": {"observed": null}, "request": {"probe": true}, "status": 200, "answer": {"mainSha": null}, "read": "unknown"}
{"n": 19, "main": {"observed": -10}, "request": {"probe": true}, "status": 200, "answer": {"mainSha": null}, "read": "unknown"}
{"n": 20, "main": {"observed": 5}, "request": {"probe": true}, "status": 200, "answer": {"mainSha": "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee"}, "read": {"proofs/c.lean": null}}
{"n": 21, "request": {"gen": 16, "part": 0, "parts": 1, "seed": false, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "from_at": null, "epoch": 1797595200000, "rows": [{"path": "proofs/a.lean", "filing_at": null, "pr": null, "merged": false, "blob": "0123456789abcdef0123456789abcdef01234567"}], "contract": 12}, "status": 400}
{"n": 22, "request": {"gen": 16, "part": 0, "parts": 1, "seed": false, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "from_at": null, "epoch": 1797595200000, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": "0123456789abcdef0123456789abcdef01234567"}], "contract": 12}, "status": 400}
{"n": 23, "request": {"gen": 16, "part": 0, "parts": 1, "seed": false, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "from_at": null, "epoch": 1797595200000, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null, "x": 1}], "contract": 12}, "status": 400}
{"n": 24, "request": {"gen": 16, "part": 0, "parts": 1, "seed": false, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "from_at": null, "epoch": 1797595200000, "rows": [], "x": 1, "contract": 12}, "status": 400}
{"n": 25, "request": {"gen": 16, "part": 0, "parts": 1, "seed": true, "base_gen": 14, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 1797595200000, "rows": [], "contract": 12}, "status": 409, "error": "base_gen", "read": {"proofs/c.lean": null}}
{"n": 26, "request": {"gen": 16, "part": 0, "parts": 1, "seed": true, "base_gen": null, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 1797595200000, "rows": [], "contract": 12}, "status": 400}
{"n": 27, "request": {"gen": 16, "part": 0, "parts": 1, "seed": true, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "epoch": 1797595200000, "rows": [], "contract": 12}, "status": 400}
{"n": 28, "request": {"gen": 16, "part": 0, "parts": 1, "seed": true, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "from_at": null, "epoch": 1797595200000, "rows": [], "contract": 12}, "status": 400}
{"n": 29, "request": {"gen": 16, "part": 0, "parts": 1, "seed": false, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 1797595200000, "rows": [], "contract": 12}, "status": 400}
{"n": 30, "request": {"gen": 16, "part": 0, "parts": 2, "seed": true, "base_gen": 15, "final": false, "through_at": null, "from_at": "2026-12-18T09:00:00.000Z", "epoch": 1797595200000, "rows": [], "contract": 12}, "status": 400}
{"n": 31, "request": {"gen": 16, "part": 0, "parts": 1, "seed": true, "base_gen": 15, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "from_at": "2026-12-18T11:00:00.000Z", "epoch": 1797595200000, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 16, "seeded": true, "contract": 12}, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 32, "read_at": "2026-12-18T10:59:59.999Z", "read": "unknown"}
{"n": 33, "read_at": "2026-12-18T11:00:00.000Z", "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 34, "request": {"gen": 17, "part": 0, "parts": 1, "seed": false, "base_gen": 16, "final": true, "through_at": "2026-12-18T11:47:00.000Z", "from_at": null, "epoch": 1797595200000, "rows": [], "contract": 12}, "status": 200, "answer": {"doneGen": 17}, "read_at": "2026-12-18T10:59:59.999Z", "read": "unknown"}
{"n": 35, "request": {"invalidate": true, "reason": "ledger-off", "contract": 12}, "status": 200, "answer": {"seeded": false, "epoch": 1797595200001, "applied": 0}, "read": "unknown"}
{"n": 36, "request": {"gen": 18, "part": 0, "parts": 2, "seed": true, "base_gen": 17, "final": false, "through_at": null, "from_at": null, "epoch": 1797595200001, "rows": [{"path": "proofs/d.lean", "filing_at": "2026-12-18T11:30:00.000Z", "pr": 8, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"gen": 18, "doneGen": 17, "seeded": false, "epoch": 1797595200001}, "read": "unknown"}
{"n": 37, "request": {"invalidate": true, "reason": "ledger-off", "contract": 12}, "status": 200, "answer": {"seeded": false, "epoch": 1797595200002, "applied": 0}, "read": "unknown"}
{"n": 38, "request": {"gen": 18, "part": 1, "parts": 2, "seed": true, "base_gen": 17, "final": true, "through_at": "2026-12-18T11:48:00.000Z", "from_at": "2026-12-18T11:00:00.000Z", "epoch": 1797595200001, "rows": [], "contract": 12}, "status": 409, "error": "stale_epoch", "read": "unknown"}
{"n": 39, "request": {"gen": 19, "part": 0, "parts": 1, "seed": true, "base_gen": 17, "final": true, "through_at": "2026-12-18T11:48:00.000Z", "from_at": "2026-12-18T11:00:00.000Z", "epoch": 1797595200002, "rows": [{"path": "proofs/d.lean", "filing_at": "2026-12-18T11:30:00.000Z", "pr": 8, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 19, "seeded": true, "epoch": 1797595200002}, "read": {"proofs/d.lean": "2026-12-18T11:30:00.000Z"}}
{"n": 40, "request": {"gen": 20, "part": 0, "parts": 1, "seed": false, "base_gen": 17, "final": true, "through_at": "2026-12-18T11:49:00.000Z", "from_at": null, "epoch": 1797595200002, "rows": [{"path": "proofs/d.lean", "filing_at": null, "pr": null, "merged": false, "blob": null}], "contract": 12}, "status": 409, "error": "base_gen", "read": {"proofs/d.lean": "2026-12-18T11:30:00.000Z"}}
{"n": 41, "request": {"gen": 20, "part": 0, "parts": 1, "seed": false, "base_gen": 19, "final": true, "through_at": "2026-12-18T11:49:00.000Z", "from_at": null, "epoch": 1797595200002, "rows": [], "contract": 12}, "status": 200, "answer": {"doneGen": 20, "throughAt": "2026-12-18T11:49:00.000Z"}, "read": {"proofs/d.lean": "2026-12-18T11:30:00.000Z"}}
{"n": 42, "request": {"gen": 21, "part": 0, "parts": 1, "seed": false, "base_gen": 20, "final": true, "through_at": "2026-12-18T11:50:00.000Z", "from_at": null, "epoch": 1797595200002, "rows": []}, "status": 400, "read": {"proofs/d.lean": "2026-12-18T11:30:00.000Z"}}
{"n": 43, "request": {"gen": 21, "part": 0, "parts": 1, "seed": false, "base_gen": 20, "final": true, "through_at": "2026-12-18T11:50:00.000Z", "from_at": null, "epoch": 1797595200002, "rows": [], "contract": 11}, "status": 400, "read": {"proofs/d.lean": "2026-12-18T11:30:00.000Z"}}
{"n": 44, "request": {"invalidate": true, "reason": "hidden"}, "status": 400, "read": {"proofs/d.lean": "2026-12-18T11:30:00.000Z"}}
{"n": 45, "request": {"invalidate": true, "reason": "hidden", "contract": 11}, "status": 400, "read": {"proofs/d.lean": "2026-12-18T11:30:00.000Z"}}
{"n": 46, "request": {"gen": 21, "part": 0, "parts": 1, "seed": true, "base_gen": 20, "final": true, "through_at": "2026-12-18T11:50:00.000Z", "from_at": "2026-12-18T11:20:00.000Z", "epoch": 1797595200002, "rows": [{"path": "proofs/d.lean", "filing_at": "2026-12-18T11:30:00.000Z", "pr": 8, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 21, "seeded": true}, "read_at": "2026-12-18T11:10:00.000Z", "read": "unknown"}
{"n": 47, "request": {"gen": 22, "part": 0, "parts": 1, "seed": false, "base_gen": 21, "final": true, "through_at": "2026-12-18T11:50:30.000Z", "from_at": null, "epoch": 1797595200002, "rows": [], "contract": 12}, "status": 200, "answer": {"doneGen": 22}, "read_at": "2026-12-18T11:19:59.999Z", "read": "unknown"}
{"n": 48, "read_at": "2026-12-18T11:20:00.000Z", "read": {"proofs/d.lean": "2026-12-18T11:30:00.000Z"}}
{"n": 49, "request": {"gen": 23, "part": 0, "parts": 2, "seed": true, "base_gen": 22, "final": false, "through_at": null, "from_at": null, "epoch": 1797595200002, "rows": [{"path": "proofs/e.lean", "filing_at": "2026-12-18T11:40:00.000Z", "pr": 9, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"gen": 23, "doneGen": 22}, "read": "unknown"}
{"n": 50, "request": {"gen": 23, "part": 1, "parts": 2, "seed": true, "base_gen": 22, "final": true, "through_at": "2026-12-18T11:51:00.000Z", "from_at": "2026-12-18T11:30:00.000Z", "epoch": 1797595200002, "rows": [], "contract": 12}, "status": 200, "answer": {"doneGen": 23, "seeded": true}, "read_at": "2026-12-18T11:29:59.999Z", "read": "unknown"}
{"n": 51, "read_at": "2026-12-18T11:30:00.000Z", "read": {"proofs/d.lean": null, "proofs/e.lean": "2026-12-18T11:40:00.000Z"}}
{"n": 52, "request": {"gen": 24, "part": 0, "parts": 1, "seed": false, "base_gen": 23, "final": true, "through_at": "2026-12-18T11:52:00.000Z", "from_at": null, "epoch": 1797595200002, "rows": [{"path": "proofs/m.lean", "filing_at": "2026-12-18T11:45:00.000Z", "pr": 10, "merged": true, "blob": "0123456789abcdef0123456789abcdef01234567"}, {"path": "proofs/p.lean", "filing_at": "2026-12-18T11:45:00.000Z", "pr": 11, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 24}, "read_at": "2026-12-18T11:40:00.000Z", "read": {"proofs/m.lean": "2026-12-18T11:45:00.000Z", "proofs/p.lean": "2026-12-18T11:45:00.000Z"}, "hold": {"proofs/m.lean": true, "proofs/p.lean": false}}
{"n": 53, "main": {"blobs": {"proofs/m.lean": "0123456789abcdef0123456789abcdef01234567"}}, "read_at": "2026-12-18T11:40:00.000Z", "read": {"proofs/m.lean": null, "proofs/p.lean": "2026-12-18T11:45:00.000Z"}, "hold": {"proofs/m.lean": false, "proofs/p.lean": false}}
{"n": 54, "head": {"from_at": null}, "read": "unknown"}
{"n": 55, "request": {"gen": 25, "part": 0, "parts": 1, "seed": false, "base_gen": 24, "final": true, "through_at": "2026-12-18T11:53:00.000Z", "from_at": null, "epoch": 1797595200002, "rows": [], "contract": 12}, "status": 200, "answer": {"doneGen": 25}, "read": "unknown"}
{"n": 56, "request": {"gen": 26, "part": 0, "parts": 1, "seed": true, "base_gen": 25, "final": true, "through_at": "2026-12-18T11:54:00.000Z", "from_at": "2026-12-18T11:00:00.000Z", "epoch": 1797595200002, "rows": [{"path": "proofs/e.lean", "filing_at": "2026-12-18T11:40:00.000Z", "pr": 9, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 26, "seeded": true}, "read": {"proofs/e.lean": "2026-12-18T11:40:00.000Z"}}
{"n": 57, "fresh": true, "request": {"probe": true}, "status": 200, "answer": {"gen": 0, "doneGen": 0, "epoch": 0, "seeded": false}}
{"n": 58, "request": {"gen": 1, "part": 0, "parts": 1, "seed": true, "base_gen": 5, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 1, "rows": [], "contract": 12}, "status": 409, "error": "stale_epoch"}
{"n": 59, "request": {"gen": 1, "part": 0, "parts": 1, "seed": false, "base_gen": 5, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": null, "epoch": 0, "rows": [], "contract": 12}, "status": 409, "error": "seed_required"}
{"n": 60, "request": {"gen": 1, "part": 0, "parts": 1, "seed": true, "base_gen": 5, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 0, "rows": [], "contract": 12}, "status": 409, "error": "base_gen"}
{"n": 61, "request": {"probe": true}, "status": 200, "answer": {"gen": 0, "doneGen": 0, "seeded": false}, "read": "unknown"}
{"n": 62, "request": {"gen": 1, "part": 0, "parts": 1, "seed": true, "base_gen": 0, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": "2026-12-18T25:00:00.000Z", "epoch": 0, "rows": [], "contract": 12}, "status": 400}
{"n": 63, "request": {"gen": 1, "part": 0, "parts": 1, "seed": true, "base_gen": 0, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": "2026-12-18T09:00:00.000", "epoch": 0, "rows": [], "contract": 12}, "status": 400}
{"n": 64, "request": {"gen": 1, "part": 0, "parts": 1, "seed": true, "base_gen": 0, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": "yesterday", "epoch": 0, "rows": [], "contract": 12}, "status": 400}
{"n": 65, "request": {"gen": 1, "part": 0, "parts": 1, "seed": true, "base_gen": 0, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": 1766048400000, "epoch": 0, "rows": [], "contract": 12}, "status": 400}
{"n": 66, "request": {"gen": 1, "part": 0, "parts": 1, "seed": true, "base_gen": 0, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 0, "rows": [], "contract": 12}, "status": 200, "answer": {"doneGen": 1, "seeded": true, "contract": 12}, "read_at": "2026-12-18T09:00:00.000Z", "read": {"proofs/a.lean": null}}
{"n": 67, "fresh": true, "request": {"gen": 1, "part": 0, "parts": 1, "seed": true, "base_gen": 0, "final": true, "through_at": "2026-12-18T11:40:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 0, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 1, "seeded": true}, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 68, "raw": "{\"invalidate\": true, \"reason\": \"hidden\", \"contract\": 12, \"contract\": 1.2e1}", "status": 400, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 69, "raw": "{\"invalidate\": true, \"reason\": \"hidden\", \"contract\": 11, \"contract\": 12}", "status": 400, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 70, "raw": "{\"invalidate\": true, \"reason\": \"hidden\", \"reason\": \"x\", \"contract\": 12}", "status": 400, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 71, "raw": "{\"gen\": 2, \"gen\": 3, \"part\": 0, \"parts\": 1, \"seed\": false, \"base_gen\": 1, \"final\": true, \"through_at\": \"2026-12-18T11:41:00.000Z\", \"from_at\": null, \"epoch\": 0, \"rows\": [], \"contract\": 12}", "status": 400, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 72, "raw": "{\"invalidate\": true, \"reason\": \"hidden\", \"contract\": 12}", "status": 200, "answer": {"seeded": false, "epoch": 1797595200000}, "read": "unknown"}
{"n": 73, "request": {"gen": 2, "part": 0, "parts": 1, "seed": true, "base_gen": 1, "final": true, "through_at": "2026-12-18T11:42:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 1797595200000, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 2, "seeded": true, "epoch": 1797595200000}, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 74, "old": true, "request": {"gen": 3, "part": 0, "parts": 1, "seed": true, "base_gen": 2, "final": true, "through_at": "2026-12-18T11:43:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 1797595200000, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}]}, "status": 200, "answer": {"doneGen": 3, "seeded": true, "contract": 11}, "read": "unknown"}
{"n": 75, "request": {"gen": 4, "part": 0, "parts": 1, "seed": false, "base_gen": 3, "final": true, "through_at": "2026-12-18T11:44:00.000Z", "from_at": null, "epoch": 1797595200000, "rows": [], "contract": 12}, "status": 200, "answer": {"doneGen": 4, "seeded": true}, "read": "unknown"}
{"n": 76, "request": {"gen": 5, "part": 0, "parts": 1, "seed": true, "base_gen": 4, "final": true, "through_at": "2026-12-18T11:45:00.000Z", "from_at": "2026-12-18T09:00:00.000Z", "epoch": 1797595200000, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}], "contract": 12}, "status": 200, "answer": {"doneGen": 5, "seeded": true}, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 77, "request": {"gen": 6, "part": 0, "parts": 1, "seed": true, "base_gen": 5, "final": true, "through_at": "2026-12-18T11:46:00.000Z", "from_at": "2026-12-18T11:46:01.000Z", "epoch": 1797595200000, "rows": [{"path": "proofs/a.lean", "filing_at": "2026-12-18T10:00:00.000Z", "pr": 5, "merged": false, "blob": null}], "contract": 12}, "status": 400, "read": {"proofs/a.lean": "2026-12-18T10:00:00.000Z"}}
{"n": 78, "now": "2026-12-18T11:00:00.000Z", "request": {"invalidate": true, "reason": "hidden", "contract": 12}, "status": 200, "answer": {"seeded": false, "epoch": 1797595200001, "applied": 0}, "read": "unknown"}
```
