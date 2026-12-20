#!/usr/bin/env python3
"""PR ledger, listing only, and its sender to the site's pr_ledger_put (r16). Run from a trusted main checkout:

    python3 -I tools/pr_ledger.py ROOT OWNER/REPO [--minutes N] [--main SHA] [--no-put]

ROOT/base is main's checkout (only .github/pr-ingest and tools/ are read). .github/pr-ingest 'shadow' records and
puts; anything else does nothing here ('blobs' is tools/pr_ingest.py's blob mode on the merger, 'use' is refused).
Needs migrations 039 and r16's 040 (revision 10). The put/probe/invalidate contract the site must implement is
docs/pr-ledger-put.md (contract 12: every chunk carries the site's invalidation epoch, a seed the doneGen it replaces
and its final chunk the coverage start, from_at; r14: every chunk and invalidate also carries contract: 12).

The one invariant: a site file path is never read as ledger-free while an open PR (r13: from the time the ledger saw it
open; a closed PR holds nothing, a reopened one is a new hold) or a merged PR whose final blobs the site's usable main
does not have may land it. When in doubt the site reads UNKNOWN (the sender invalidates the site's copy), never free.

r9 has ONE release rule, and the site applies it, not the sender: a path held only by merged PRs reads free once the
site's usable main has that path at the blob the last of those merges left (or lacks it, for a deletion). The sender
never releases a hold on a PR's state, a timeout or its own idea of the site's main. Until r13 a closed PR kept its
holds (only an operator's pr_ingest_gone.released_at, docs/pr-ledger-put.md section 8, ended one; r13: see below). r10 (P1-9) adds one
retirement, bound to the site's own answer: a merged PR whose merge commit the site's usable main (the mainSha of a
probe made in the same cycle) contains can land nothing more; it is retired (holds nothing). Every later site main must
contain the last one verified (P1-8: a rewound main makes the site unknown). Every time the ledger claims, bounds or
files is certified: min(the runner's clock, the database's clock) (P1-3).
r11: the filing floor is pr_ingest_ledger.caught_up_through, the last claim a committed catch-up certified (never the
bound of the catch-up or sweep that is being certified: the first seed files every PR at its createdAt); the first
verified main is bound only after the bootstrap catch-up (its merge lookback) committed; any later read of a released
PR ends its release; a mode other than shadow (a stop, before a 040 reset) and a run's end both need the site's
acknowledged invalidate when one is owed, else exit 7.
r12: the published claim (and the next catch-up's floor) is caught_up_through, never a watermark a sweep page raised;
a seed's final chunk carries from_at, the start of the coverage (the bootstrap catch-up's floor: the site reads a
receipt before it as unknown), and its doneGen as base_gen (contract 11: a delayed seed of another sender is refused);
the first verified main must contain the run's own main (an old merge it lacks cannot read free); a merged hold
beside any other hold is published as held for every receipt the site can read (until the merged PR retires); the
shutdown always invalidates; a run owing an invalidate exits 7 before any other code.
r13: no ledger sweep page (and so no watermark from one) between the first complete sweep and the bootstrap catch-up
(that catch-up's floor and the coverage start are the sweep's own bound); a delta only on this sender's own last
generation and epoch, and on a store claim only its own puts and catch-ups moved (else a seed); every shutdown posts
its own invalidate; a merge found by the bootstrap lookback (merged before the coverage start) is a plain hold until
a verified main contains it (retired), never freed by a blob; a refusal leaves the run owing an invalidate (exit 7).
r13 policy (site owner's call, its own commit): a CLOSED PR holds nothing; a PR the store recorded closed (or an
operator released) and that is read again open (or merged) is filed anew, every path at greatest(createdAt, that
read's listing time - 120 s, the floor), never at its old filings. So no closed PR ever needs to be read for the
ledger to be complete, and a reopen never regains its old place ahead of receipts it did not hold.
r14: a reopen (or a released PR read open again) is filed as a PR never seen, at greatest(createdAt, the floor = the
previous certified claim + 1 ms): it came after that claim, and it holds every receipt after it (r13's listing time
- 120 s missed receipts made while it was already open). A store generation (pr_ingest_ledger.store_gen) moves on
every store write: a delta only when the store is at the generation this sender's own last write (or put) left,
and the site's doneGen/epoch are its own; anything else is a seed. No acknowledged invalidate is ever reused: every
doubt posts its own and needs an epoch greater than any this sender has seen. Contract 12 (a contract-11 sender or
receiver is refused).
Sweep speed (r14): the caps are hard ceilings, never a target. Every GitHub request and site exchange is first
reserved in the store (pr_ingest_ledger.pace_*, RESERVE_SQL: one atomic UPDATE shared by every runner and kept across
crashes), and refused once the hour holds HOURLY_GITHUB (1,500) / HOURLY_SITE (3,000): a refused GitHub request ends
the run as out of budget (exit 4, reset_at the next hour), a refused site exchange stops the puts (r15 review: never
an invalidate). Nothing waits on the pace and pacing never delays an invalidate: a bootstrap cycle (no complete sweep,
or not caught up) first posts its own invalidate, and an owed one is retried first; until it is acknowledged the
cycle reads nothing. A complete sweep starts SWEEP_EVERY after the previous one STARTED (pr_ingest_ledger
sweep_listed_at, across runs); bootstrap pages are BOOTSTRAP_PAGE_EVERY apart (at most r10's own request rate); the
catch-up cadence is anchored to each catch-up's start. send() reads the store again after every probe.
r15: a put is built from ONE store snapshot (snapshot(): store generation, claim, coverage start, hidden PRs and rows
in one REPEATABLE READ transaction; r14 read the view and the rows in two, and a write in between went out as a delta
on the wrong generation). 040 revision 9 bumps store_gen once per transaction on every write that changes what a put
publishes, the ledger's and the state's own columns included (r14: no bump for coverage_from, caught_up_through,
verified_main; one per statement). The store remembers the last main tip a run verified (pr_ingest_ledger.main_tip):
a run whose main does not descend from it, or a site main that does not descend from the verified one, invalidates
and stops (exit 6; docs section 8: a rewind of main is an incident). A claim earlier than the coverage start (a
runner's clock behind the one that set it) invalidates instead of seeding. A persistent doubt (the same store reason
again) posts one acknowledged invalidate, then pauses 15-30 s, and after that posts again only when a probe shows the
site could have been seeded since (seeded, another epoch, a generation moved); a new doubt always posts.
Sweep speed on r15 (review): EVERY sweep page starts PAGE_EVERY (6 s) after the previous one's start, the steady
state's too, and across runs (pr_ingest_ledger.pace_page_at, written before each page): at 59k PRs about 590 GitHub /
1,160 site requests an hour (801094f: 730 / 1,436; r14 sweep speed: 1,196 / 2,369). GitHub request STARTS are paced by
the wall clock (Spacing: GITHUB_BURST, one per GITHUB_EVERY = 5 s, so at most 723 an hour whatever the answers'
speed) and back off after each failed read (a 429, a timeout: the spacing doubles, up to GITHUB_BACKOFF); a busy site
(429, 5xx, no answer) gets no put for SITE_BACKOFF (30 s, doubling to 15 min). An invalidate (and its probe) never
waits and is never refused: it is reserved too (the no-040 path and the off mode's shutdown included), counted past
the cap (fail safe). RESERVE_SQL takes the row lock before it reads the hour (the reservation's hour is
authoritative and never moves back). gate(): a 404 to the bootstrap invalidate goes on at once (the site takes no
puts); a refusal stops the listing (owed, exit 7). A catch-up over budget stops the run (exit 4).
r16 (r15 review): the quiet path ("still invalidated, no new post") of a persistent doubt also needs the store not to
have moved: the store generation of the cycle's snapshot must be the one recorded with the acknowledged invalidate
(read BEFORE it was posted), and the probe unchanged; otherwise a fresh invalidate, so a seed another sender prepared
at that epoch from a later (publishable) snapshot gets 409 stale_epoch. A bootstrap doubt (no complete sweep, not
caught up) may instead keep the same ledger phase (from_sweep, caught_up_sweep, caught_up_through, coverage_from):
the store was unpublishable for everyone throughout, so its pages do not each post. The site main doubts
(no-usable-main, main-behind, main-unverified) are persistent too. A refusal (400/401/403/413) closes the gate: no
GitHub read after it, the invalidate owed, exit 7. A 409 seed_required reseeds in the same send. The rewind hold
(pr_ingest_ledger.rewind_hold, 040 revision 10): set when this run's main has diverged from the main tip (a rewind;
a checkout merely behind the tip stops only its own run), kept by 040's reset and cleared only by the import of docs
section 8: while it is set every run invalidates and exits 6 before anything is read.
r17 (r16 review): a 404 means "the site takes no puts" ONLY when its body is strict JSON exactly
{"error": "accept_shadow_disabled"} (SITE_OFF_404); any other 404 (a wrong route, a proxy, a deploy gap) is no
answer (busy): the invalidate stays owed (exit 7), the off-mode shutdown included. An invalidate (and its probe)
backs off after an unanswered one (URGENT_BACKOFF, 30 s doubling to 15 min; the debt stays owed, the run ends at its
deadline) and is reserved against a finite URGENT_SITE_CAP (2 x HOURLY_SITE; refused past it: owed). The off mode's
shutdown runs with the writer store (pr-ingest.yml), so it is reserved like every other exchange. A GitHub back-off
that would start the next request after the run's deadline stops the run instead (Throttled, exit 3).
r18 (r16 + r17 review, receiver c12): (P1) NO 404 is an acknowledgement, whatever its body: the receiver's shadow-off
branch answers {"error":"accept_shadow_disabled"} without touching the ledger (its old seed reads again once shadow
is back on), so a 404 is a distinct, logged busy (SiteOff is a SiteBusy): the invalidate stays owed, the gate holds
(nothing read), the run exits 7; the off-mode shutdown too (it must run while the site's shadow is ON). Only an
answered invalidate (200, contract 12, seeded false, an epoch greater than any seen) clears the debt. (P1) The quiet
path is only for the bootstrap doubts (phase rule) and 'hidden' read from the post-probe snapshot (store_gen rule):
the site main doubts (no-usable-main, main-behind, main-unverified) and claim-before-coverage are not caused by the
store, so an unmoved store_gen says nothing about them; they post every cycle (paused 15-30 s between cycles,
LASTING). (P1) The rewind hold is read in the publish snapshot (STORE_VIEW): set by another sender after this run's
start, it stops every seed and delta (invalidate, exit 6); the hold is also set on a main behind the tip (a pure
force-push to an ancestor) and when the site's main does not descend from the verified one. (P2) A failed immediate
reseed (after 409 seed_required) is owed (exit 7); an urgent exchange counted past HOURLY_SITE no longer refuses
GitHub reservations; the sweep page slot (pace_page_at) is claimed atomically (one runner a slot); no GitHub request
starts at or after the run's deadline (Deadline: the listing stops, the cut step invalidates, no exit 3; the last
cycle's put or invalidate still goes out).
r18b (receiver claude/c12-epoch-r2): the receiver moves every epoch to max(epoch + 1, now_ms) (docs item 25), applies
a valid invalidate and answers a probe while its shadow is off (200, 9 keys), so the off-mode shutdown is green with
shadow off once that receiver is deployed; a chunk or a malformed body is still 404 there, never an acknowledgement.
The sender only ever compares epochs (greater than any seen; no +1, no width). An answer whose epoch is BELOW one
this run has seen (a site restored from a backup) is no answer (busy): 'epoch-rewound' is owed (exit 7) until a
fresh invalidate is acknowledged with an epoch above every one seen.
r18d (Codex's r18c review, real receiver): (P1) a publication that was not acknowledged (a put cycle's probe or chunk
busy, any 404, a 409, a partial answer, the cap) owes the invalidate 'publish-failed', posted at once (exit 7 unless
acknowledged), unless the sender vouches for the site's state (Sender.vouches: its last exchange an acknowledged
invalidate, or an acknowledged put on an unmoved store with nothing dirty; no chunk since): r18c exited 0 with an
older seed readable. (P2) The sweep page slot is claimed on the database's clock only (PAGE_SQL); 'reseed-failed' is
paid only by an acknowledged seed (reseed_owed); an answer's contract is checked before its epoch; a 409 after a
mid-run restore is a failed publication (invalidated at once).

Record (039 tables, no git, no blob content). Per PR: number, createdAt, head, base, draft and its changed paths of
the proofs|statements|reductions shape (every change type), from the GraphQL API alone; for a merged PR also the
git blob id of each such path at its merge commit (read after the merge: the PR's final blobs).
  - Filing time of a path: the PR's createdAt for every path of its first observation (and after a too-many-files /
    unreadable one). A path that appears later in a PR seen with a complete list (or reappears after a complete list
    did not show it) is filed at greatest(createdAt, that listing's request time - MARGIN, the store's watermark
    when it is publishable): the earliest the push can have been, and never before a time the ledger already
    claimed (no retroactive priority over a receipt it covered).
  - Sweep: 039's page API (pr_ingest_begin / pr_ingest_page), ascending CREATED_AT, resumable; a read error is not
    counted (never lenient, never a cursor reset). 040's pr_ingest_page ends a complete sweep at through_at =
    scan_started (whole second) - 120 s = MARGIN. Only sweeps from pr_ingest_ledger.from_sweep on count.
  - Catch-up, every ~5 min and right after a complete sweep: a light listing (number, updatedAt, state) of PRs into
    main in every state by UPDATED_AT descending, keeping every PR with updatedAt >= the whole second of (bound -
    MARGIN), in passes until one pass is a single request (a pass of several pages waits PASS_PAUSE before the next);
    every kept PR (open; merged and not yet final; closed and known) is then read in full by number. A PR the read
    cannot return fails the catch-up. through_at = that pass's start - MARGIN; the last write also records
    caught_up_sweep: nothing is put after a complete sweep until a catch-up begun after it has committed.
  - Visibility assumption (GitHub): a creation, push, close, reopen, retarget or merge shows in the listing (and moves
    updatedAt) within MARGIN = 120 s, the local clock is within that of GitHub's, and listing cursors are keyset
    cursors. A PR's file pages are pinned to one head AND one base commit (baseRefOid).
  - Vanished PRs (not listed by the last complete sweep): read by number with their files; until then the ledger is
    unknown (their last list may miss a push made just before the close or merge). Recorded with their state
    (pr_ingest_gone, at the PR's observed_at): OPEN elsewhere and CLOSED hold; MERGED holds with its final blobs.
Send (r10, contract 10): every cycle first probes the site (its epoch, generation and usable main), binds that main
(it must contain the last one verified; merged PRs it contains retire), then checks the store. Every put is a
generation (gen) of 1..n chunks, each carrying the probe's epoch (an invalidate in between makes them 409
stale_epoch); only the last is final and carries the claim (min(store watermark, certified now - MARGIN)); a seed
carries held paths only and replaces the site's rows; a delta names the completed generation it builds on (base_gen)
and is refused by the site while another generation is in flight. Seeds after anything uncertain. A doubt from a
previous cycle invalidates before any database read. Whenever the store cannot be read or published (no complete
sweep from from_sweep, no catch-up after it, a live PR's files unknown, a vanished PR unread) or a step of the cycle
failed (catch-up, by-number read, store write, main binding), the sender posts {"invalidate": true}: the site reads
unknown until a later seed completes.
GitHub's 429 / secondary limits / abuse detection / gitmon refusals stop the run (exit 3), the request budget or points
reserve stop it (exit 4), 5 failed cycles in a row stop it (exit 5), a missing or unusable 040 (exit 6, after an
invalidate); a run that ends on an error or a signal invalidates the site first;
ROOT/pr-ledger-reset-at holds the GraphQL rateLimit.resetAt.
"""
import argparse
from datetime import datetime, timedelta, timezone
import fcntl
import json
import os
from pathlib import Path
import random
import re
import signal
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pr_ingest as ingest   # noqa: E402
from writer_admission import OID, PATH, literal, persistent, release, store   # noqa: E402
from review_patch import bounded_json   # noqa: E402  (strict JSON: no duplicate keys, bounded size)

LIST_QUERY = '''query($owner:String!,$name:String!,$cursor:String,$n:Int!,$field:IssueOrderField!,$dir:OrderDirection!) {
  rateLimit { remaining resetAt cost }
  repository(owner:$owner,name:$name) { nameWithOwner
    pullRequests(states:OPEN,baseRefName:"main",first:$n,after:$cursor,orderBy:{field:$field,direction:$dir}) {
      pageInfo { hasNextPage endCursor }
      edges { cursor node { number headRefOid baseRefName baseRefOid state createdAt updatedAt isDraft
        files(first:100) { totalCount pageInfo { hasNextPage endCursor } nodes { path changeType } } } }
    }
  }
}'''
# the catch-up's light listing (no files): every state (r9: CLOSED too, so a push just before a close is read)
CATCHUP_QUERY = '''query($owner:String!,$name:String!,$cursor:String,$n:Int!) {
  rateLimit { remaining resetAt cost }
  repository(owner:$owner,name:$name) { nameWithOwner
    pullRequests(states:[OPEN,CLOSED,MERGED],baseRefName:"main",first:$n,after:$cursor,
                 orderBy:{field:UPDATED_AT,direction:DESC}) {
      pageInfo { hasNextPage endCursor }
      edges { cursor node { number updatedAt state baseRefName } }
    }
  }
}'''
NODE_FIELDS = ('number headRefOid baseRefName baseRefOid state merged mergedAt mergeCommit { oid } createdAt updatedAt '
               'isDraft files(first:100) { totalCount pageInfo { hasNextPage endCursor } nodes { path changeType } }')
PAGE_MIN, PAGE_START, PAGE_MAX = 5, 25, 50   # PRs per listing request; halved on a failed read, +5 on success
LIGHT_MIN, LIGHT_START, LIGHT_MAX = 25, 100, 100   # the catch-up's light listing (no files)
READ_TRIES = 3          # attempts of one listing request (shrinking) before the page fails
RETRY_SLEEP = (15, 30)  # seconds between attempts, and after a failed cycle
LIST_FILES = 3000       # GitHub's own cap of a PR's file list: more is a PR-level reason (put blocked, ALERT)
PIN_TRIES = 3           # reads of one PR's file list when its head or base commit moves between pages
REQUESTS = 1500         # GraphQL requests per run
POINTS_RESERVE = 300    # stop listing when the token's remaining GraphQL points fall below this
MARGIN = 120            # seconds: GitHub listing lag + clock skew (+ whole-second updatedAt); 040's sweep tail too
CATCHUP_EVERY = 300     # seconds between catch-ups
CATCHUP_RETRY = 60      # seconds before a catch-up that did not settle is tried again (the ledger reads unknown)
CATCHUP_PASSES = 6      # passes before a catch-up gives up (nothing proven, nothing written)
PASS_PAUSE = 60         # seconds between passes when a pass took several requests (a burst of updates moves on)
CATCHUP_REQUESTS = 400  # listing and node requests one catch-up may spend
CHUNK = 100             # PRs per catch-up write (one transaction each; the last raises through_at)
NODE_BATCH = 10         # PRs per node read (each with its first 100 files)
BLOB_BATCH = 50         # paths per merge-commit blob read
MAIN_USABLE = 1800      # seconds: the site's main is usable only if confirmed equal to GitHub's main this recently
MERGE_LOOKBACK = 3600   # seconds: the catch-up's first pass also lists merges this long before its bound (bootstrap:
                        # covers every merge a usable site main may lack, MAIN_USABLE + 2 MARGIN; asserted below)
GONE_PER_CYCLE = 200    # vanished PRs read (by number, with their files) per cycle
ROWS_MAX = 2000         # lib/acceptshadow.ts PR_LEDGER_MAX_ROWS
BODY_MAX = 400_000      # bytes of rows per put (the queue reads at most 512,000 bytes, token included)
MAX_LAG = 3600          # seconds: the site reads the ledger as unknown past this (PR_LEDGER_MAX_LAG_MS)
FUTURE = 300            # seconds: the site refuses a through_at further ahead than this
CONTRACT = 12           # docs/pr-ledger-put.md: every answer carries contract = 12 (r14); anything else stops the puts
COMPARES = 30           # r10: ancestry reads (REST compare) of merged PRs against the site's main per cycle, rotating
REST_FILES = 'REST pulls/{number}/files'      # r10 (P1-6): previous_filename of renames (GraphQL has only the new path)
REST_HEAD = 'REST pulls/{number}'             # r11/r12 (P2): the head and base those REST pages belong to (GraphQL's)
REST_COMPARE = 'REST compare/{base}...{head}'  # r10 (P1-8, P1-9): ancestry against the site's usable main
REST_MAIN = 'REST git/ref/heads/main'         # r18c: GitHub's live main head (main_tip: a re-run's stale GITHUB_SHA)
EPOCH = datetime(2000, 1, 1, tzinfo=timezone.utc)
SITE = 'https://lefttosolve.com'
AUDIENCE = 'lefttosolve.com'         # lib/ghoidc.ts OIDC_AUDIENCE
SITE_URL = re.compile(r'https://[A-Za-z0-9.-]+(:[0-9]{1,5})?')
PATH_SQL = r"^(proofs|statements|reductions)/[A-Za-z0-9_.''-]+\.lean$"
READ_ERRORS = (RuntimeError, ValueError, OSError, subprocess.SubprocessError)
RESET_FILE = 'pr-ledger-reset-at'
SESSION_IDLE = 20       # seconds: the cycle's psql session is not reused after this long unused (a slow GitHub read)
HOURLY_GITHUB = 1500    # GitHub requests an hour, every run together: each one is reserved in the store BEFORE it is
                        # made (pr_ingest_ledger.pace_*, RESERVE_SQL); none past the cap (exit 4 until the next hour)
HOURLY_SITE = 3000      # site exchanges (probe, invalidate, chunk) an hour, every run together, reserved the same way
SWEEP_EVERY = 3600      # seconds from one sweep's START (its first page) to the next's, across runs (sweep_listed_at):
                        # a faster cycle never makes sweeps more frequent
PAGE_EVERY = 6          # seconds from one sweep page's start to the next, EVERY page (r15 review P1: the steady state
                        # too): at most 600 pages an hour, in a run and across runs (pr_ingest_ledger.pace_page_at)
BOOTSTRAP_PAGE_EVERY = PAGE_EVERY   # (the sweep-speed r14 name)
GITHUB_EVERY = 5.0      # seconds between GitHub request STARTS on average (wall clock, a token bucket of GITHUB_BURST):
GITHUB_BURST = 3        # at most 3600 / 5 + 3 = 723 requests an hour, whatever the responses' speed (r10: 730 at 59k)
GITHUB_BACKOFF = 300    # the spacing doubles after each failed GitHub read (a 429, a timeout), up to this; halves back
SITE_BACKOFF = (30, 900)   # seconds a non-urgent site exchange waits after a busy one (429, 5xx, no answer): doubles
                           # up to the second; an invalidate (and its probe) never waits
URGENT_SITE_CAP = 2 * HOURLY_SITE   # an invalidate (and its probe) is reserved against this, not HOURLY_SITE: counted,
                           # past the puts' cap (safety first: the site must be able to read unknown); r17 (review
                           # P2): a ceiling all the same (r16: 10**9): refused past it, owed (exit 7)
URGENT_BACKOFF = (30, 900)   # r17 (review P2): seconds an invalidate (or its probe) waits after an UNANSWERED one
                             # (429, 5xx, no answer, r18: any 404): doubles up to the
                             # second, the debt owed meanwhile; the first one after a busy chunk never waits
SITE_OFF_404 = {'error': 'accept_shadow_disabled'}   # the receiver's shadow-off 404 body; r18 (review P1): logged
                                                     # as such, but NEVER an acknowledgement (any 404 is busy, owed)
EXIT = {'throttled': 3, 'budget': 4, 'read-errors': 5, 'no-040': 6,   # pr-ingest.yml waits before the next run
        'main-rewound': 6,   # r15: a main that does not descend from the last one verified (docs section 8)
        'rewind-hold': 6,    # r16: the rewind's holds are not imported yet (pr_ingest_ledger.rewind_hold, section 8)
        'unacked': 7}   # r11 (P1-E): an invalidate the site did not acknowledge (it may still read the last seed)
# r15 (review P2): store reasons that last (the same doubt cycle after cycle): BOOTSTRAP | LASTING (r18c: r15-r18b's
# PERSISTENT, that same set, is gone: nothing read it)
BOOTSTRAP = frozenset({'no-complete-sweep', 'not-caught-up'})   # r16: unpublishable whatever the rows: the phase rule
# r18 (review P1-2): the ONLY doubts that may stay quiet (no new invalidate): the bootstrap (its phase) and 'hidden'
# read from the post-probe snapshot (its store_gen). The other LASTING doubts are not caused by the store: they post
# every cycle, and LASTING pauses 15-30 s between such cycles (the rate of r14, not one per page)
QUIET = BOOTSTRAP | {'hidden'}
# r18d (r18c review P1): the answers of a publication (probe, chunks) that was not acknowledged: send()'s fence
PUBLISH_FAILED = frozenset({'busy', 'conflict', 'partial', 'site-cap'})
LASTING = frozenset({'hidden', 'claim-before-coverage', 'no-usable-main', 'main-behind', 'main-unverified'})
assert MERGE_LOOKBACK >= MAIN_USABLE + 2 * MARGIN
# r9 (P2): 040 present AND usable by this role (a missing grant is exit 6, not a loop of read errors). r10 (P2): one
# has_table_privilege per privilege (a list is true when ANY of them is held)
_PRIVS = (('pr_ingest_ledger', 'SELECT UPDATE'), ('pr_ingest_gone', 'SELECT INSERT UPDATE'),
          ('pr_ingest_state', 'SELECT UPDATE'), ('pr_ingest_pr', 'SELECT INSERT UPDATE'),
          ('pr_ingest_path', 'SELECT INSERT UPDATE'), ('pr_ingest_file', 'SELECT INSERT UPDATE'))
NEEDS_040 = """SELECT CASE
    WHEN to_regclass('merger_handoff.pr_ingest_ledger') IS NULL OR to_regclass('merger_handoff.pr_ingest_gone') IS NULL
        OR to_regclass('merger_handoff.pr_ingest_path') IS NULL THEN false
    WHEN NOT EXISTS (SELECT FROM pg_attribute WHERE attrelid = to_regclass('merger_handoff.pr_ingest_ledger')
                     AND attname = 'caught_up_sweep' AND NOT attisdropped)
        OR NOT EXISTS (SELECT FROM pg_attribute WHERE attrelid = to_regclass('merger_handoff.pr_ingest_path')
                       AND attname = 'absent_at' AND NOT attisdropped)
        OR NOT EXISTS (SELECT FROM pg_attribute WHERE attrelid = to_regclass('merger_handoff.pr_ingest_ledger')
                       AND attname = 'pace_site' AND NOT attisdropped)
        OR NOT EXISTS (SELECT FROM pg_attribute WHERE attrelid = to_regclass('merger_handoff.pr_ingest_ledger')
                       AND attname = 'pace_page_at' AND NOT attisdropped)
        OR NOT EXISTS (SELECT FROM pg_attribute WHERE attrelid = to_regclass('merger_handoff.pr_ingest_ledger')
                       AND attname = 'rewind_hold' AND NOT attisdropped) THEN false
    WHEN """ + '\n        AND '.join(f"has_table_privilege('merger_handoff.{t}', '{p}')"
                                     for t, ps in _PRIVS for p in ps.split()) + """
        AND has_function_privilege('merger_handoff.pr_ingest_page(jsonb)', 'EXECUTE')
        AND has_function_privilege('merger_handoff.pr_ingest_begin(bigint)', 'EXECUTE')
    THEN true ELSE false END;"""
REVISION_040 = ("SELECT coalesce((SELECT revision >= 10 FROM merger_handoff.pr_ingest_ledger WHERE singleton), false);")
# r15: the last main tip a run verified (its own checkout's main): every later run's main must descend from it
# r16: and the rewind hold (set on a diverged main, cleared only by the import of docs section 8)
MAIN_TIP_SQL = ("SELECT json_build_object('tip', main_tip, 'hold', rewind_hold) FROM merger_handoff.pr_ingest_ledger "
                "WHERE singleton;")
SET_HOLD_SQL = "UPDATE merger_handoff.pr_ingest_ledger SET rewind_hold = true WHERE singleton RETURNING 't';"
SET_TIP_SQL = ('UPDATE merger_handoff.pr_ingest_ledger SET main_tip = {main}::merger_handoff.oid '
               "WHERE singleton AND main_tip IS NOT DISTINCT FROM {tip}::merger_handoff.oid RETURNING 't';")
PG_NOW = 'SELECT to_json(clock_timestamp());'   # r10 (P1-3): the database's clock, for certified_now
# r14 (P1-2): every store write of this tool is one transaction that reads the store generation (040 store_gen) under
# the writers' locks (the state row, then the ledger row) before it and after it: the Sender learns whether the write
# continued its own chain (Sender.wrote). The before value goes through a transaction-local setting.
GEN_BEFORE = '''DO $gen$
DECLARE
    g bigint;
BEGIN
    PERFORM FROM merger_handoff.pr_ingest_state WHERE singleton FOR UPDATE;
    SELECT store_gen INTO g FROM merger_handoff.pr_ingest_ledger WHERE singleton FOR UPDATE;
    PERFORM set_config('pr_ledger.store_gen', coalesce(g::text, ''), true);
END $gen$;
'''
GEN_AFTER = ("SELECT json_build_object('store_gen_before', nullif(current_setting('pr_ledger.store_gen'), '')::bigint, "
             "'store_gen', (SELECT store_gen FROM merger_handoff.pr_ingest_ledger WHERE singleton));\n")
# sweep speed (review): the hourly caps of every run together, enforced BEFORE each request. One transaction reserves
# `github` GitHub requests and `site` site exchanges in the current hour (one clock value: the CTE n), and only when
# the hour's totals stay within the caps; ok false: refused, nothing reserved. A reservation is never lost (a crash
# after it counts the request as made). r15 review (P2): the row lock is taken FIRST and the clock read under it (r14
# read the hour when the statement began: one that waited for the lock across the hour boundary reset the new hour's
# count and moved pace_hour back, 1,502 requests made for 1,500 recorded); the hour never moves back (greatest with
# pace_hour). The hour returned is the reservation's, and authoritative: the request counts in that hour.
# r18 (review P2): each cap is checked only for what this reservation asks for: an urgent site exchange counted past
# HOURLY_SITE (an invalidate, up to URGENT_SITE_CAP) refused every GitHub reservation of the hour (pace_site + 0 >
# site_cap), r17; a GitHub request is not a site exchange.
RESERVE_SQL = '''BEGIN;
DO $pace$ BEGIN PERFORM FROM merger_handoff.pr_ingest_ledger WHERE singleton FOR UPDATE; END $pace$;
WITH n AS MATERIALIZED (SELECT greatest(date_trunc('hour', clock_timestamp()),
                                        (SELECT pace_hour FROM merger_handoff.pr_ingest_ledger WHERE singleton)) AS hour),
u AS (UPDATE merger_handoff.pr_ingest_ledger l SET
        pace_github = CASE WHEN l.pace_hour = n.hour THEN l.pace_github ELSE 0 END + %(github)d,
        pace_site = CASE WHEN l.pace_hour = n.hour THEN l.pace_site ELSE 0 END + %(site)d,
        pace_hour = n.hour
    FROM n
    WHERE l.singleton
        AND (%(github)d = 0 OR CASE WHEN l.pace_hour = n.hour THEN l.pace_github ELSE 0 END + %(github)d <= %(github_cap)d)
        AND (%(site)d = 0 OR CASE WHEN l.pace_hour = n.hour THEN l.pace_site ELSE 0 END + %(site)d <= %(site_cap)d)
    RETURNING l.pace_github, l.pace_site)
SELECT json_build_object('ok', EXISTS (SELECT FROM u), 'hour', (SELECT hour FROM n),
                         'github', (SELECT pace_github FROM u), 'site', (SELECT pace_site FROM u));
COMMIT;'''
# r15 review (P2, d): the earliest start of the next sweep page, written (certified time + PAGE_EVERY) BEFORE each page:
# a restarted run (or another runner) keeps the spacing. A pace column: not a store write (no store_gen bump).
# r18 (review P2): the slot is CLAIMED, atomically: the row is updated (and 't' returned) only when the slot is free.
# r18d (r18c review P2, Codex): r18 compared the slot with the CLAIMER's clock and wrote greatest(slot, its now + 6 s):
# two runners ~15 s slow both saw the slot "far ahead" (more than 2 x PAGE_EVERY after their now), both left it
# unchanged and both paged. The claim now reads ONE clock, the database's (clock_timestamp(), under the row lock the
# UPDATE takes; its WHERE is re-checked on the row a concurrent claim left): free = no slot, one at or before the
# database's now, or (a value an older sender wrote from a clock far ahead: never a stall longer than that) one more
# than 2 x PAGE_EVERY after it; the new slot is the database's now + PAGE_EVERY, which a later claim never sees as
# free before it passes, whatever any runner's clock says. The runner's clock only sizes its wait (page_rest).
PAGE_SQL = ("UPDATE merger_handoff.pr_ingest_ledger "
            "SET pace_page_at = clock_timestamp() + interval '%(every)d seconds' "
            "WHERE singleton AND (pace_page_at IS NULL OR pace_page_at <= clock_timestamp() "
            "OR pace_page_at > clock_timestamp() + interval '%(far)d seconds') RETURNING 't';"
            % dict(every=PAGE_EVERY, far=2 * PAGE_EVERY))


def page_sql():
    """PAGE_SQL: claim the next sweep page's slot on the database's clock (r18d: no runner clock in the claim)."""
    return PAGE_SQL


LEDGER_STATE = ("SELECT row_to_json(x) FROM (SELECT s.*, l.from_sweep, l.caught_up_sweep, l.caught_up_through, "
                "l.sweep_of, l.sweep_listed_at, l.pace_page_at "
                "FROM merger_handoff.pr_ingest_state s "
                "LEFT JOIN merger_handoff.pr_ingest_ledger l ON l.singleton) x;")


class SiteRefused(Exception):
    """The site refused the put for good (401/403: identity; 400: refused body; 413). ALERT, no more puts."""


class SiteBusy(Exception):
    """429, 5xx, no answer or an answer off the contract: tried again next cycle, as a seed (it may have landed)."""


class SiteOff(SiteBusy):
    """r18 (review P1): a 404, any body. The receiver answers {"error":"accept_shadow_disabled"} while its shadow is
    off WITHOUT touching the ledger (an old seed reads again once shadow is back on), and any other 404 is a wrong
    route, a proxy or a deploy gap: never an acknowledgement. A busy answer (owed, the gate holds, exit 7), logged as
    such. r15-r17 took the receiver's 404 for "nothing owed"."""


class Deadline(ingest.Throttled):
    """r18 (review P2): the run's deadline has passed: no new GitHub request starts (Spacing). run_cycles stops the
    listing; the exit code is not throttled's. r18c (site owner's r18b review, P2, availability): the doubt
    ('deadline') invalidates only when this cycle already posted a site write (a chunk or an invalidate: Sender.writes)
    or an invalidate is owed; a deadline before any site write ends the run as its time limit does: no invalidate,
    nothing owed, the last acknowledged site state stays (the site's 60 min freshness ages it out)."""


class SiteConflict(Exception):
    """409: a stale generation, out of order, a delta before the seed or on another base gen. Re-probe, then a seed.
    r16: code, the answer's error (seed_required: the site is unseeded at this epoch; the seed is sent at once)."""
    def __init__(self, message='', code=None):
        super().__init__(message)
        self.code = code


class LedgerBudget(ingest.Budget):
    """Requests per run, and the token's own GraphQL points (pr_ingest.graphql records 'remaining', 'resetAt').
    pace (sweep speed, bound by run()): every request is reserved in the store's hourly cap before it is made."""
    def __init__(self, requests=REQUESTS, reserve=POINTS_RESERVE):
        super().__init__(requests, 0)
        self.reserve, self.points, self.reset_at, self.pace = reserve, None, None, None

    def request(self):
        if self.points is not None and self.points < self.reserve:
            raise ingest.OverBudget('GraphQL points below the reserve')
        super().request()
        if self.pace is not None:
            self.pace.github()   # refused: OverBudget; the store unreadable: a read error (no request without it)


class SiteCapped(SiteBusy):
    """The hour's site exchanges are all reserved (HOURLY_SITE, every run together): no more puts this run."""


class SiteBackoff(SiteBusy):
    """r15 review (P2, c): the site answered busy (429, 5xx, no answer) lately: no put is attempted before the back-off
    ends (a seed every cycle into a busy site multiplied the site's requests). No request was made."""


class Pace:
    """The hourly caps of every run together (HOURLY_GITHUB GitHub requests, HOURLY_SITE site exchanges), enforced in
    the store (pr_ingest_ledger.pace_*): each request is reserved there BEFORE it is made (RESERVE_SQL: atomic, shared
    by every runner, kept across crashes and restarts), and refused once the hour's cap is reached. A refused GitHub
    request stops the listing (OverBudget, exit 4; reset_at: the next hour, the workflow's wait); a refused site
    exchange stops the run's puts (SiteCapped). r15 review (P2, a): an invalidate (and the probe it needs) is
    safety-critical: it is reserved too (counted, so later puts see it), against URGENT_SITE_CAP (r17: finite, 2 x
    HOURLY_SITE; refused past it: SiteCapped, owed), and
    a store that cannot be read does not stop it. Nothing waits on the pace: it is a hard ceiling, never a target (the
    cadence is SWEEP_EVERY / CATCHUP_EVERY / PAGE_EVERY / GITHUB_EVERY)."""
    def __init__(self, db, budget=None, github_cap=HOURLY_GITHUB, site_cap=HOURLY_SITE):
        self.db, self.budget, self.github_cap, self.site_cap = db, budget, github_cap, site_cap

    def reserve(self, github=0, site=0, site_cap=None):
        """True when reserved; False when the hour's cap refuses it (reset_at moves to the next hour). A store error
        raises (READ_ERRORS)."""
        got = json.loads(self.db(RESERVE_SQL % dict(github=github, site=site, github_cap=self.github_cap,
                                                     site_cap=self.site_cap if site_cap is None else site_cap)))
        if got.get('ok') is True:
            return True
        reset = iso_ms(ingest.timestamp(got['hour']) + timedelta(hours=1))
        if self.budget is not None and (not self.budget.reset_at or str(self.budget.reset_at) < reset):
            self.budget.reset_at = reset
        return False

    def github(self):
        if not self.reserve(github=1):
            raise ingest.OverBudget(f'the hour\'s {self.github_cap} GitHub requests are all reserved')

    def site(self, urgent=False):
        """Reserve one site exchange. urgent (an invalidate, or the probe it needs): counted past the cap (r15 review
        P2: fail safe; r17: up to URGENT_SITE_CAP), and a store that cannot be read does not stop it (the store failing is itself a
        reason to invalidate)."""
        try:
            reserved = self.reserve(site=1, site_cap=URGENT_SITE_CAP if urgent else None)
        except READ_ERRORS as error:
            if urgent:
                print(f'PR ledger: site exchange not reserved (store unreadable: {type(error).__name__}); an invalidate '
                      'goes out anyway', flush=True)
                return
            raise SiteBusy(f'site exchange not reserved (store unreadable: {type(error).__name__})') from None
        if not reserved:
            raise SiteCapped(f'the hour\'s {self.site_cap} site exchanges are all reserved')


class Spacing:
    """r15 review (P2, c): GitHub request STARTS, by the wall clock (monotonic): a token bucket of `burst` requests
    refilled one per `every` seconds; a request that comes early sleeps the remainder. However fast or slow the
    answers (a 10 s response does not make the next one come sooner, nor a fast one later), at most 3600 / every +
    burst requests start in any hour. Each failed read (a 429, a timeout, an error) doubles `every` (up to
    GITHUB_BACKOFF) and holds the next start that long; each success halves it back towards GITHUB_EVERY.
    r17 (review P2): end (monotonic, the run's deadline): a backed-off start (the spacing above `every`) that would come
    after it raises Throttled at once, no sleep and no request (r16 slept up to GITHUB_BACKOFF past the deadline, into
    the job's timeout); the run stops as on a 429 (exit 3, the site invalidated). r18 (review P2): any other start at
    or after the deadline raises Deadline (no sleep, no request): r17's deadline bounded the waits, not the requests."""
    def __init__(self, monotonic, sleep, every=GITHUB_EVERY, burst=GITHUB_BURST, end=None):
        self.monotonic, self.sleep, self.base, self.every, self.burst = monotonic, sleep, every, every, burst
        self.due = None     # the bucket's theoretical start time of the next request (GCRA)
        self.hold = None    # after a failure: no start before this
        self.end = end      # r17: the run's deadline (monotonic); None: unbounded

    def wait(self):
        now = self.monotonic()
        if self.due is None:
            self.due = now
        start = max(self.due - (self.burst - 1) * self.every, self.hold or now)
        if start > now and self.end is not None and start > self.end and self.every > self.base:
            raise ingest.Throttled(f'GitHub back-off ({self.every:.0f} s) outlasts the run: no more requests')
        if self.end is not None and max(start, now) >= self.end:   # r18 (review P2): the deadline bounds requests too
            raise Deadline('the run\'s deadline has passed: no new GitHub request')
        if start > now:
            self.sleep(start - now)
            now = start
        self.due = max(self.due, now) + self.every

    def failed(self):
        self.every = min(GITHUB_BACKOFF, self.every * 2)
        self.hold = self.monotonic() + self.every

    def succeeded(self):
        self.every, self.hold = max(self.base, self.every / 2), None


def spaced(read, spacing):
    """read, each call started through spacing (Spacing): the run's every GitHub request."""
    def paced(repo, query, variables, root, budget):
        spacing.wait()
        try:
            got = read(repo, query, variables, root, budget)
        except ingest.OverBudget:   # refused before any request was made
            raise
        except (ingest.Throttled, RuntimeError, ValueError, OSError, subprocess.SubprocessError):
            spacing.failed()
            raise
        spacing.succeeded()
        return got
    return paced


def utc_now():
    return datetime.now(timezone.utc)


def iso_ms(value):
    """ISO 8601, UTC, milliseconds, floored: a filing reads no later and a claim no larger than the store's."""
    value = value.astimezone(timezone.utc)
    return value.strftime('%Y-%m-%dT%H:%M:%S.') + f'{value.microsecond // 1000:03d}Z'


def floor_ms(value):
    return value.replace(microsecond=value.microsecond // 1000 * 1000)


def write(db, sql, owner=None, timeout=60):
    """r14 (P1-2): one store write in one transaction, with the store generation read under the writers' locks just
    before and just after it; owner (the Sender) is told (Sender.wrote). Returns the write's own output."""
    out = db('SET synchronous_commit = on;\nBEGIN;\n' + GEN_BEFORE + sql.rstrip() + '\n' + GEN_AFTER + 'COMMIT;',
             timeout=timeout)
    lines = (out or '').strip().splitlines()
    gens = {}
    if lines:
        try:
            gens = json.loads(lines[-1])
        except ValueError:
            gens = {}
        if isinstance(gens, dict) and 'store_gen' in gens:
            lines = lines[:-1]
        else:
            gens = {}
    if owner is not None:
        owner.wrote(gens.get('store_gen_before'), gens.get('store_gen'))
    return '\n'.join(lines).strip()


def certified_now(db, clock=utc_now):
    """r10 (P1-3): min(the runner's clock, the database's clock). Every bound, claim and filing time the ledger derives
    from "now" uses it: a clock that runs fast on either side can never claim a time the listing has not reached."""
    return min(clock(), ingest.timestamp(json.loads(db(PG_NOW))))


def floor_s(value):
    """updatedAt is whole seconds (truncated): a bound compared with it is floored to its whole second (r8, P1-2)."""
    return value.replace(microsecond=0)


def retry_delay():
    return random.uniform(*RETRY_SLEEP)


class Pager:
    """One listing request, with an adaptive page size: a failed or timed-out read is retried smaller, 15-30 s on."""
    def __init__(self, n=PAGE_START, sleep=time.sleep, low=PAGE_MIN, high=PAGE_MAX):
        self.n, self.sleep, self.low, self.high = n, sleep, low, high

    def list(self, read, repo, root, budget, query, variables):
        for attempt in range(READ_TRIES):
            try:
                data = read(repo, query, dict(variables, n=self.n), root, budget)
            except (RuntimeError, ValueError, subprocess.TimeoutExpired):
                self.n = max(self.low, self.n // 2)
                if attempt + 1 == READ_TRIES:
                    raise
                self.sleep(retry_delay())
                continue
            self.n = min(self.high, self.n + 5)
            return data
        raise AssertionError('unreachable')


def github(repo, query, variables, root, budget):
    """Every GitHub read of the ledger: GraphQL (pr_ingest.graphql), or one of the REST reads (REST_FILES, REST_HEAD,
    REST_COMPARE, r18c: REST_MAIN), through the same budget, pauses and throttle marks."""
    if query == REST_FILES:
        return rest(root, budget, f"repos/{repo}/pulls/{int(variables['number'])}/files"
                                  f"?per_page=100&page={int(variables['page'])}")
    if query == REST_HEAD:
        return rest(root, budget, f"repos/{repo}/pulls/{int(variables['number'])}",
                    jq='{sha: .head.sha, base: .base.sha}')
    if query == REST_COMPARE:
        base, head = variables.get('base'), variables.get('head')
        if not (isinstance(base, str) and OID.fullmatch(base) and isinstance(head, str) and OID.fullmatch(head)):
            raise ValueError('compare: not commit ids')
        return rest(root, budget, f'repos/{repo}/compare/{base}...{head}?per_page=1', jq='{status: .status}')
    if query == REST_MAIN:
        return rest(root, budget, f'repos/{repo}/git/ref/heads/main', jq='{sha: .object.sha}')
    return ingest.graphql(repo, query, variables, root, budget)


def rest(root, budget, path, jq=None):
    """One REST read with gh (the dispatcher's exported gh wrapper): its JSON. A failure raises (RuntimeError,
    ValueError, TimeoutExpired); a rate limit in gh's own error output is marked (the next read is Throttled)."""
    ingest.paused(root)
    budget.request()
    try:
        run = subprocess.run(['bash', '-c', 'gh api "$1"' + (' --jq "$2"' if jq else ''), '_', path]
                             + ([jq] if jq else []), capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired as timed_out:
        ingest.note_github(root, timed_out.stderr)
        raise
    ingest.note_github(root, run.stderr)
    if run.returncode:
        raise RuntimeError('GitHub REST read failed')
    return json.loads(run.stdout)


def contains(read, repo, root, budget, ancestor, descendant):
    """r10: True when commit `descendant` contains `ancestor` (REST compare: ahead or identical), False when it does
    not (behind, diverged). Any read failure raises: never guessed."""
    if ancestor == descendant:
        return True
    got = read(repo, REST_COMPARE, dict(base=ancestor, head=descendant), root, budget)
    status = got.get('status') if isinstance(got, dict) else None
    if status not in ('ahead', 'identical', 'behind', 'diverged'):
        raise RuntimeError('compare: no status')
    return status in ('ahead', 'identical')


def live_main(read, repo, root, budget):
    """r18c: GitHub's main head now (REST git ref), one request through the run's read (its budget, pace, spacing
    and deadline). Anything but a commit id raises: never guessed."""
    got = read(repo, REST_MAIN, dict(ref='heads/main'), root, budget)
    sha = got.get('sha') if isinstance(got, dict) else None
    if not (isinstance(sha, str) and OID.fullmatch(sha)):
        raise RuntimeError('main ref: no commit id')
    return sha


def previous_paths(repo, number, head, total, renamed, root, budget, read, base=None):
    """r10 (P1-6): the old path of every RENAMED file (REST previous_filename: GraphQL gives only the new path, and a
    rename deletes the old one on main). The REST list must have the GraphQL list's file count and exactly its renamed
    paths, and (r11, P2) the PR's head read after those pages must still be the GraphQL list's head, and (r12, P2) its
    base the GraphQL list's base commit (a base that moved changes the REST list), else a read error (the PR moved
    between the two reads: it is read again)."""
    files = []
    for page in range(1, LIST_FILES // 100 + 2):
        if len(files) >= total:
            break
        got = read(repo, REST_FILES, dict(number=number, page=page), root, budget)
        if not isinstance(got, list) or not got or len(got) > 100:
            raise RuntimeError('PR files (REST) unreadable')
        files += got
    olds, news = [], set()
    for f in files:
        if not isinstance(f, dict) or not isinstance(f.get('filename'), str) or not f['filename']:
            raise RuntimeError('PR files (REST) unreadable')
        if f.get('status') == 'renamed':
            if not isinstance(f.get('previous_filename'), str) or not f['previous_filename']:
                raise RuntimeError('PR rename without its previous path')
            news.add(f['filename'])
            olds.append(f['previous_filename'])
    pinned = read(repo, REST_HEAD, dict(number=number), root, budget)
    if (len(files) != total or news != set(renamed) or not isinstance(pinned, dict) or pinned.get('sha') != head
            or pinned.get('base') != base):
        raise RuntimeError('PR files changed between the GraphQL and REST reads')
    return olds


def checked_node(edge, light=False):
    """A listing edge's node: a PR into main (OPEN in the sweep; any state in the catch-up's light listing)."""
    node = edge.get('node') if isinstance(edge, dict) else None
    if (not isinstance(node, dict) or not isinstance(edge.get('cursor'), str) or not edge['cursor']
            or type(node.get('number')) is not int or not 0 < node['number'] < 10**9
            or node.get('baseRefName') != 'main'
            or node.get('state', 'OPEN') not in (('OPEN', 'CLOSED', 'MERGED') if light else ('OPEN',))):
        raise ValueError('invalid PR listing')
    ingest.timestamp(node.get('updatedAt') if light else node.get('createdAt'))   # ValueError, never KeyError
    return node


def node_query(count):
    names = ''.join(f',$m{i}:Int!' for i in range(count))
    body = ' '.join(f'p{i}: pullRequest(number:$m{i}) {{ {NODE_FIELDS} }}' for i in range(count))
    return (f'query($owner:String!,$name:String!{names}) {{ rateLimit {{ remaining resetAt cost }} '
            f'repository(owner:$owner,name:$name) {{ nameWithOwner {body} }} }}')


def read_nodes(repo, numbers, root, budget, read, sleep=time.sleep):
    """{number: node | None} read by number, NODE_BATCH per request. A batch that fails is read one by one after a
    pause; a single read that fails raises (the caller's write is not made). Throttled and OverBudget propagate."""
    nodes = {}
    for i in range(0, len(numbers), NODE_BATCH):
        part = numbers[i:i + NODE_BATCH]
        try:
            got = read(repo, node_query(len(part)), {f'm{j}': n for j, n in enumerate(part)}, root, budget)
            nodes.update({n: got.get(f'p{j}') for j, n in enumerate(part)})
            continue
        except (RuntimeError, ValueError, subprocess.TimeoutExpired):
            sleep(retry_delay())
        for n in part:
            nodes[n] = read(repo, node_query(1), dict(m0=n), root, budget).get('p0')
    return {n: v if isinstance(v, dict) and v.get('number') == n else None for n, v in nodes.items()}


def pr_row(repo, node, root, budget, read, listed_at, sleep=time.sleep):
    """The 039 page row of one PR: its ledger paths ('listing-only': no blob is read) or a PR-level reason.
    The ledger is never lenient: a PR whose files cannot be read now fails the page (retried), except a PR over
    GitHub's 3,000-file cap, which is recorded as too-many-files (it blocks every put: ALERT). The file pages are
    pinned to one head and one base commit; when either moves, the PR is read again by number (PIN_TRIES). Any
    state and base (r9: a closed, merged or retargeted PR read by number is recorded with its final list too).
    listed_at: when the listing that gave this node was requested (the filing rule of 040)."""
    created = node.get('createdAt')
    ingest.timestamp(created)   # a missing createdAt is a read error (ValueError), never a KeyError
    row = dict(pr=node['number'], created_at=created, draft=node.get('isDraft') is True, head=None, files=[],
               listed_at=iso_ms(listed_at))
    state = node.get('state', 'OPEN')
    for attempt in range(PIN_TRIES):
        if (not isinstance(node.get('headRefOid'), str) or not OID.fullmatch(node['headRefOid'])
                or type(node.get('isDraft')) is not bool):
            return dict(row, reason='invalid-pr')
        row.update(head=node['headRefOid'], draft=node['isDraft'])
        try:
            listed = ingest.all_files(repo, node, root, budget, read, max_files=LIST_FILES, pin_base=True)
            break
        except ingest.Excluded as excluded:
            if excluded.reason == 'too-many-files':
                return dict(row, reason=excluded.reason)
            if excluded.reason != 'changed-while-read' or attempt + 1 == PIN_TRIES:
                raise RuntimeError(f'PR files not read ({excluded.reason})') from None   # page not acknowledged
        fresh = read_nodes(repo, [node['number']], root, budget, read, sleep)[node['number']]
        if (fresh is None or fresh.get('state', 'OPEN') != state
                or fresh.get('baseRefName') != node.get('baseRefName', 'main') or fresh.get('createdAt') != created):
            raise RuntimeError('PR changed while read (state, base or creation)')
        node = fresh
    # r10 (P1-6): a rename also changes its old path (deleted on main when the PR lands): both are held
    renamed = [f['path'] for f in listed if f['changeType'] == 'RENAMED']
    old = (previous_paths(repo, node['number'], node['headRefOid'], len(listed), renamed, root, budget, read,
                          node.get('baseRefOid')) if renamed else [])
    paths = list(dict.fromkeys([f['path'] for f in listed] + old))
    row['files'] = [dict(path=path, reason='listing-only') for path in paths if PATH.fullmatch(path)]
    return row


def blob_query(count):
    names = ''.join(f',$e{i}:String!' for i in range(count))
    body = ' '.join(f'b{i}: object(expression:$e{i}) {{ oid }}' for i in range(count))
    return (f'query($owner:String!,$name:String!,$c:String!{names}) {{ rateLimit {{ remaining resetAt cost }} '
            f'repository(owner:$owner,name:$name) {{ nameWithOwner c: object(expression:$c) {{ oid }} {body} }} }}')


def merged_blobs(repo, merge_oid, paths, root, budget, read):
    """{path: git blob id at the merge commit | None (no such path there: a deletion)}. Only ids are read, never a
    blob's content. Every answer must name the merge commit itself (else a read error: never guessed absent)."""
    blobs = {}
    for i in range(0, len(paths), BLOB_BATCH):
        part = paths[i:i + BLOB_BATCH]
        got = read(repo, blob_query(len(part)), dict({f'e{j}': f'{merge_oid}:{p}' for j, p in enumerate(part)},
                                                     c=merge_oid), root, budget)
        commit = got.get('c')
        if not isinstance(commit, dict) or commit.get('oid') != merge_oid:
            raise RuntimeError('merge commit unreadable')
        for j, path in enumerate(part):
            value = got.get(f'b{j}', 'missing')
            if value is None:
                blobs[path] = None
            elif isinstance(value, dict) and isinstance(value.get('oid'), str) and OID.fullmatch(value['oid']):
                blobs[path] = value['oid']
            else:
                raise RuntimeError('merge commit blob unreadable')
    return blobs


def by_number(repo, number, node, root, budget, read, listed_at, sleep):
    """The record of a PR read by number (catch-up, vanished PRs): its row with its current (or final) file list, and
    for a PR that is not open into main its state (row['gone']). r9 (P1-8): a PR the read did not return, or returned
    malformed, is a read error (the step fails and the site is invalidated), never an absence. r9 (P1-3): a merged
    PR's list and blobs are read after the merge (final); it is recorded at its merge commit's blobs."""
    if not isinstance(node, dict) or node.get('number') != number or node.get('state') not in (
            'OPEN', 'CLOSED', 'MERGED') or not isinstance(node.get('baseRefName'), str):
        raise RuntimeError(f'PR #{number} unreadable by number')
    row = pr_row(repo, node, root, budget, read, listed_at, sleep)
    if node['state'] == 'OPEN' and node['baseRefName'] == 'main':
        return row
    if node['state'] == 'MERGED' and node['baseRefName'] == 'main':
        state, merged_at, oid = pr_state(node, number)
        if state != 'MERGED':
            raise RuntimeError(f'merged PR #{number} without its merge commit')
        gone = dict(state='MERGED', merged_at=iso_ms(merged_at), merge_oid=oid)
        if row.get('reason') is None:
            blobs = merged_blobs(repo, oid, [f['path'] for f in row['files']], root, budget, read)
            # recorded at the merge commit (head = merge oid): the blob of (pr, head, path) is that commit's
            row['head'] = oid
            row['files'] = [dict(path=f['path'], blob=blobs[f['path']],
                                 reason='merged-present' if blobs[f['path']] else 'merged-absent')
                            for f in row['files']]
    else:   # closed, open into another branch, or merged into another branch: held as it is
        gone = dict(state='CLOSED' if node['state'] != 'OPEN' else 'OPEN', merged_at=None, merge_oid=None)
    return dict(row, gone=gone)


# --- sweep (039's own page API) ---------------------------------------------------------------------------------------
def sweep_page(root, repo, budget, read, db, pager, main, clock=utc_now, owner=None):
    """One ascending page of the 039 sweep. Returns ('page' | 'complete', [PR numbers recorded]). A failure is not
    counted in 039 (no pr_ingest_fail): the ledger never turns lenient and never resets the sweep's cursor.
    owner (r14, P1-2): the Sender, told the store generations around the page's write (Sender.wrote)."""
    state = json.loads(db(ingest.STATE))
    if state.get('scan_started') is None:   # the sweep starts BEFORE its first read (r15: one of this sender's own
        # writes, through write(): 040 r9 moves the store generation on any write to the state row too)
        state.update(json.loads(write(db, f"SELECT merger_handoff.pr_ingest_begin({int(state['generation'])});",
                                      owner)))
    listed_at = certified_now(db, clock)   # r10 (P1-3)
    response = pager.list(read, repo, root, budget, LIST_QUERY,
                          dict(cursor=state.get('cursor'), field='CREATED_AT', dir='ASC'))
    edges, info = ingest.connection(response.get('pullRequests'), 'edges')
    last = ingest.timestamp(state['last_created']) if state.get('last_created') else None
    rows, numbers, truncated = [], set(), False
    for edge in edges:
        node = checked_node(edge)
        created = ingest.timestamp(node.get('createdAt'))
        if node['number'] in numbers or last is not None and created < last:
            raise ValueError('PR listing is not in creation order')
        numbers.add(node['number'])
        last = created
        try:
            row = pr_row(repo, node, root, budget, read, listed_at, pager.sleep)
        except ingest.OverBudget:
            truncated = True
            break
        rows.append(dict(row, cursor=edge['cursor']))
    if not rows and truncated:
        raise ingest.OverBudget('no PR fits this run')
    complete = not truncated and not info['hasNextPage']
    next_cursor = rows[-1]['cursor'] if truncated else info['endCursor'] if info['hasNextPage'] else None
    payload = dict(generation=state['generation'], cursor=state.get('cursor'), main=main, complete=complete,
                   next_cursor=next_cursor, prs=[{k: v for k, v in r.items() if k != 'cursor'} for r in rows],
                   listed_at=iso_ms(listed_at))   # r10 (P1-3): 040 bounds the sweep's tail by its first page's
    answer = write(db, f'SELECT merger_handoff.pr_ingest_page({literal(json.dumps(payload))}::jsonb);', owner)
    print(f'PR ledger: sweep {answer}: {len(rows)} PRs, {sum(len(r["files"]) for r in rows)} paths, '
          f'page size {pager.n}', flush=True)
    return answer, [r['pr'] for r in rows]


# --- catch-up (UPDATED_AT descending down to the watermark) and by-number records ------------------------------------
# One write path for every PR read by number (the catch-up and the vanished-PR reads): pr_ingest_page's row rules
# (040: listed_at, the filing rule, absent paths) without its cursor (which belongs to the sweep). Under the state
# row's lock; the generation moves (a sweep page read before this is refused by 039, never interleaved). through_at
# only rises. Only on a complete sweep from pr_ingest_ledger.from_sweep on.
#   - gone (absent: open into main): the PR's state when it is not open into main, recorded at its new observed_at
#     with its files of the same read (r9, P1-3: for MERGED, its final list and merge-commit blobs). r10 (P1-7): a PR
#     the ledger never recorded is recorded in every state (a PR opened and closed between two catch-ups is held: it
#     can be reopened). A PR already recorded final as MERGED is left as it is (a later comment moves updatedAt, not
#     the merge). r11 (P1-D): a PR an operator released is recorded again whatever its state (it was updated: a
#     reopen and close in between cannot be told from a comment), which ends the release. r13 (policy): a CLOSED PR
#     holds nothing (LIVE_SQL); one recorded closed or released and now read open (or merged) is filed anew.
#   - filing (r9 P1-7, r10 P1-7, r11 P1-A): floor = pr_ingest_ledger.caught_up_through + 1 ms, the last claim a
#     committed catch-up certified (a tie with a claim counts as later; NULL until the first catch-up, so the first
#     seed files every PR at its createdAt; never this catch-up's own new bound). New PR: greatest(createdAt, floor)
#     for every path; r14 (P1-1): a PR recorded closed (or released) and read again open or merged: the same,
#     greatest(createdAt, floor), for every path (never its old filings); a path new to a PR seen with a complete list,
#     or back after a complete list did not show it: greatest(createdAt, that listing - 120 s, floor).
#   - sweep (catch-up's last chunk): caught_up_sweep rises to it (r9, P1-2: no put after a complete sweep until a
#     catch-up begun after it has committed), and caught_up_through to the catch-up's claim (r11). r12 (P1-3): the
#     first one also sets coverage_from, the store's watermark it started from (its floor): every PR open into main
#     at or after it was listed by a sweep or by that catch-up; a PR closed or merged before it never was (seeds
#     carry it as from_at: the site reads a receipt before it as unknown).
RECORD_SQL = '''DO $ledger$
DECLARE
    s merger_handoff.pr_ingest_state;
    l merger_handoff.pr_ingest_ledger;
    old merger_handoff.pr_ingest_pr;
    page jsonb := %s::jsonb;
    p jsonb;
    f jsonb;
    gstate text;
    known boolean;
    reopened boolean;
    seen timestamptz := clock_timestamp();
    created timestamptz;
    filed timestamptz;
    bound timestamptz;
BEGIN
    SELECT * INTO s FROM merger_handoff.pr_ingest_state WHERE singleton FOR UPDATE;
    SELECT * INTO l FROM merger_handoff.pr_ingest_ledger WHERE singleton FOR UPDATE;
    IF s.through_at IS NULL OR l.from_sweep IS NULL OR s.complete_sweep < greatest(1, l.from_sweep) THEN
        RAISE EXCEPTION 'no watermark to extend';
    END IF;
    IF coalesce(page->>'main', '') !~ '^[0-9a-f]{40}$' OR jsonb_typeof(page->'prs') IS DISTINCT FROM 'array' THEN
        RAISE EXCEPTION 'invalid record';
    END IF;
    bound := l.caught_up_through + interval '1 millisecond';   -- r11 (P1-A): the certified floor (NULL: none)
    FOR p IN SELECT value FROM jsonb_array_elements(page->'prs') LOOP
        created := (p->>'created_at')::timestamptz;
        gstate := CASE WHEN jsonb_typeof(p->'gone') = 'object' THEN p->'gone'->>'state' END;
        IF created IS NULL OR (p->>'pr')::integer IS NULL OR jsonb_typeof(p->'files') IS DISTINCT FROM 'array'
           OR jsonb_typeof(p->'draft') IS DISTINCT FROM 'boolean' OR p->>'head' IS NULL AND p->>'reason' IS NULL
           OR (p->>'listed_at')::timestamptz IS NULL
           OR p ? 'gone' AND gstate IS DISTINCT FROM 'OPEN' AND gstate IS DISTINCT FROM 'CLOSED'
              AND gstate IS DISTINCT FROM 'MERGED'
           OR gstate = 'MERGED' AND ((p->'gone'->>'merged_at')::timestamptz IS NULL
                                     OR coalesce(p->'gone'->>'merge_oid', '') !~ '^[0-9a-f]{40}$') THEN
            RAISE EXCEPTION 'invalid record PR';
        END IF;
        SELECT * INTO old FROM merger_handoff.pr_ingest_pr WHERE pr = (p->>'pr')::integer;
        known := FOUND;
        CONTINUE WHEN gstate = 'MERGED' AND known AND EXISTS (
            SELECT FROM merger_handoff.pr_ingest_gone g
            WHERE g.pr = old.pr AND g.observed_at = old.observed_at AND g.state = 'MERGED');
        -- r13 (policy): recorded closed (or released) and now read in another state: a new hold. r14 (P1-1): filed as
        -- a PR never seen, from the previous certified claim on (the reopen came after it), never at the read's time
        reopened := known AND gstate IS DISTINCT FROM 'CLOSED' AND EXISTS (
            SELECT FROM merger_handoff.pr_ingest_gone g WHERE g.pr = old.pr AND g.observed_at = old.observed_at
                AND (g.state = 'CLOSED' OR g.released_at IS NOT NULL));
        IF reopened OR NOT known THEN
            filed := greatest(created, bound);
        ELSIF old.reason IS NOT NULL OR old.head IS NULL OR old.listed_at IS NULL THEN
            filed := created;
        ELSE
            filed := greatest(created, old.listed_at - interval '120 seconds', bound);
        END IF;
        INSERT INTO merger_handoff.pr_ingest_pr(pr, created_at, first_seen, observed_at, head, draft, sweep, reason,
                                                listed_at)
            VALUES ((p->>'pr')::integer, created, seen, seen, (p->>'head')::merger_handoff.oid, (p->>'draft')::boolean,
                    CASE WHEN gstate IS NULL THEN s.sweep ELSE least(s.sweep, s.complete_sweep - 1) END,
                    p->>'reason', (p->>'listed_at')::timestamptz)
            ON CONFLICT (pr) DO UPDATE SET observed_at = excluded.observed_at, head = excluded.head,
                draft = excluded.draft, sweep = excluded.sweep, reason = excluded.reason,
                listed_at = excluded.listed_at;
        FOR f IN SELECT value FROM jsonb_array_elements(p->'files') LOOP
            IF p->>'head' IS NULL OR coalesce(f->>'path', '') = ''
               OR f->>'reason' IS DISTINCT FROM 'listing-only' AND gstate IS DISTINCT FROM 'MERGED'
               OR gstate = 'MERGED' AND NOT (f->>'reason' = 'merged-present' AND coalesce(f->>'blob', '') ~ '^[0-9a-f]{40}$'
                                             OR f->>'reason' = 'merged-absent' AND f->>'blob' IS NULL) THEN
                RAISE EXCEPTION 'invalid record file';
            END IF;
            -- a path new to the PR, or back after a complete list did not show it, is filed now (r9, P1-7)
            INSERT INTO merger_handoff.pr_ingest_path(pr, path, first_seen, filing_at)
                VALUES ((p->>'pr')::integer, f->>'path', seen, filed)
                ON CONFLICT (pr, path) DO UPDATE SET filing_at = excluded.filing_at, first_seen = excluded.first_seen,
                    absent_at = NULL
                WHERE merger_handoff.pr_ingest_path.absent_at IS NOT NULL OR reopened;
            INSERT INTO merger_handoff.pr_ingest_file(pr, head, path, blob, mode, reason, observed_at, main)
                VALUES ((p->>'pr')::integer, (p->>'head')::merger_handoff.oid, f->>'path',
                        (f->>'blob')::merger_handoff.oid, NULL, f->>'reason', seen, (page->>'main')::merger_handoff.oid)
                ON CONFLICT (pr, head, path) DO UPDATE SET
                    blob = CASE WHEN excluded.reason LIKE 'merged-%%' THEN excluded.blob
                                ELSE merger_handoff.pr_ingest_file.blob END,
                    reason = excluded.reason, observed_at = excluded.observed_at, main = excluded.main;
        END LOOP;
        IF p->>'reason' IS NULL THEN   -- a complete list: what it does not show is absent (a re-add is filed anew)
            UPDATE merger_handoff.pr_ingest_path a SET absent_at = seen
                WHERE a.pr = (p->>'pr')::integer AND a.absent_at IS NULL
                  AND a.path NOT IN (SELECT x->>'path' FROM jsonb_array_elements(p->'files') x);
        END IF;
        IF gstate IS NOT NULL THEN
            INSERT INTO merger_handoff.pr_ingest_gone(pr, observed_at, state, merged_at, merge_oid, checked_at,
                                                      released_at)
                VALUES ((p->>'pr')::integer, seen, gstate, (p->'gone'->>'merged_at')::timestamptz,
                        (p->'gone'->>'merge_oid')::merger_handoff.oid, (p->>'listed_at')::timestamptz, NULL)
                ON CONFLICT (pr) DO UPDATE SET observed_at = excluded.observed_at, state = excluded.state,
                    merged_at = excluded.merged_at, merge_oid = excluded.merge_oid, checked_at = excluded.checked_at,
                    released_at = NULL, retired_at = NULL, retired_main = NULL, retire_checked_at = NULL;
        END IF;
    END LOOP;
    UPDATE merger_handoff.pr_ingest_state SET generation = generation + 1,
        through_at = greatest(through_at, (page->>'through_at')::timestamptz) WHERE singleton;
    -- r14 (P1-2): every record moves the store generation (an empty catch-up chunk too: it moves the claim)
    UPDATE merger_handoff.pr_ingest_ledger SET store_gen = store_gen + 1 WHERE singleton;
    IF page->>'sweep' IS NOT NULL THEN
        UPDATE merger_handoff.pr_ingest_ledger
            SET caught_up_sweep = greatest(caught_up_sweep, least((page->>'sweep')::bigint, s.complete_sweep)),
                caught_up_through = greatest(caught_up_through, (page->>'through_at')::timestamptz),
                coverage_from = coalesce(coverage_from, s.through_at)   -- r12: the bootstrap catch-up's floor
            WHERE singleton;
    END IF;
END $ledger$;'''
# {pr: recorded final as MERGED} of the PRs listed (a PR not in the store is absent)
KNOWN_SQL = ("SELECT coalesce(json_object_agg(r.pr, coalesce(g.state = 'MERGED', false)), '{}') "
             'FROM merger_handoff.pr_ingest_pr r LEFT JOIN merger_handoff.pr_ingest_gone g '
             'ON g.pr = r.pr AND g.observed_at = r.observed_at '
             'WHERE r.pr IN (SELECT value::integer FROM json_array_elements_text(%s::json));')


def ledger_state(db):
    """039's state row with 040's from_sweep and caught_up_sweep; complete_sweep reads 0 until a sweep from
    from_sweep on completed."""
    state = json.loads(db(LEDGER_STATE))
    if state.get('from_sweep') is None or int(state.get('complete_sweep') or 0) < max(1, int(state['from_sweep'])):
        state['complete_sweep'] = 0
    return state


def swept(state):
    """A ledger_state() with a complete sweep (from from_sweep on) and its watermark: what a catch-up extends. False
    during the first sweep (or the first after from_sweep moved): a bootstrap, with nothing to catch up yet."""
    return bool(state.get('through_at') and state.get('complete_sweep'))


def record(db, main, rows, through_at=None, sweep=None, owner=None):
    """Write by-number records (RECORD_SQL), CHUNK PRs per transaction; through_at and sweep go with the last.
    owner (r14, P1-2): the Sender, told the store generations around each chunk's write."""
    chunks = [rows[i:i + CHUNK] for i in range(0, len(rows), CHUNK)] or [[]]
    for i, part in enumerate(chunks):
        last = i + 1 == len(chunks)
        page = dict(main=main, prs=part, through_at=iso_ms(through_at) if last and through_at else None,
                    sweep=sweep if last else None)
        write(db, RECORD_SQL % literal(json.dumps(page)), owner)


def catch_up(root, repo, budget, read, db, pager, main, clock=utc_now, requests=CATCHUP_REQUESTS, sleep=None,
             owner=None):
    """Every PR into main updated, and every PR merged, since the store's watermark. Returns (claim, [PR numbers])
    once written, None when nothing could be proven (no complete sweep yet, no settled pass within the passes or
    requests, the budget): the caller treats None as a failed step (the site is invalidated). A read error raises.

    Pass k keeps every PR with updatedAt >= floor_s(bound_k - MARGIN), where bound_1 is the last certified claim
    (caught_up_through, r12; the store's through_at before the first catch-up) (and
    the store's first catch-up also lists down to MERGE_LOOKBACK before that, for merges; r10 P2: only that one, so
    later catch-ups do not pay for 64 min of history) and bound_k the start of pass k-1. A pass of several requests is
    followed, PASS_PAUSE later, by another (r9, P2: a burst of more than 100 updates moves out of the window instead of
    stalling every pass). A PR listed by several passes is read once, by number, after the last pass: open and closed
    ones (r10, P1-7: a closed PR the store never saw is held too: it can be reopened); merged ones not recorded final
    yet. Every pass start and listing time is certified (r10, P1-3).
    owner (r14, P1-2): the Sender, told the store generations around each of its writes (Sender.wrote)."""
    sleep = sleep or pager.sleep
    state = ledger_state(db)
    if not swept(state):
        return None
    sweep = int(state['complete_sweep'])
    # r12 (P1-1): from the last claim a catch-up certified, never from a watermark a sweep page raised past it (a PR
    # opened and closed or merged in between is listed by no sweep page); the store's watermark only at bootstrap
    floor = ingest.timestamp(state.get('caught_up_through') or state['through_at'])
    open_lower = floor_s(floor - timedelta(seconds=MARGIN))
    bootstrap = int(state.get('caught_up_sweep') or 0) < max(1, int(state.get('from_sweep') or 1))
    merged_lower = floor_s(floor - timedelta(seconds=MARGIN + MERGE_LOOKBACK)) if bootstrap else open_lower
    lower, found, spent, claim = merged_lower, {}, 0, None
    for attempt in range(CATCHUP_PASSES):
        if attempt:
            sleep(PASS_PAUSE)
        start, cursor, pages = certified_now(db, clock), None, 0
        while True:
            if spent >= requests:
                print('PR ledger: catch-up over its request bound: watermark kept', flush=True)
                return None
            response = pager.list(read, repo, root, budget, CATCHUP_QUERY, dict(cursor=cursor))
            spent, pages = spent + 1, pages + 1
            edges, info = ingest.connection(response.get('pullRequests'), 'edges')
            done = False
            for edge in edges:
                node = checked_node(edge, light=True)
                if ingest.timestamp(node['updatedAt']) < lower:
                    done = True
                    break
                found[node['number']] = node   # a later pass's view replaces an earlier one (dedupe)
            if done or not info['hasNextPage']:
                break
            cursor = info['endCursor']
        if pages == 1:   # one request: an atomic view of everything updated since the previous bound - MARGIN
            claim = floor_ms(start - timedelta(seconds=MARGIN))
            break
        lower = floor_s(start - timedelta(seconds=MARGIN))
    if claim is None:
        print('PR ledger: catch-up did not settle: watermark kept', flush=True)
        return None
    known = json.loads(db(KNOWN_SQL % literal(json.dumps(sorted(found))))) if found else {}
    wanted = sorted(n for n, node in found.items()
                    if node['state'] == 'MERGED' and known.get(str(n)) is not True
                    or node['state'] in ('OPEN', 'CLOSED') and ingest.timestamp(node['updatedAt']) >= open_lower)
    rows = []
    try:
        for i in range(0, len(wanted), NODE_BATCH):
            part = wanted[i:i + NODE_BATCH]
            if spent >= requests:
                print('PR ledger: catch-up over its request bound: watermark kept', flush=True)
                return None
            listed_at = certified_now(db, clock)
            nodes = read_nodes(repo, part, root, budget, read, sleep)
            spent += 1
            rows += [by_number(repo, n, nodes[n], root, budget, read, listed_at, sleep) for n in part]
    except ingest.OverBudget:   # r15 review (P2, f): the run's budget (or the hour's cap) is spent: the run stops,
        print('PR ledger: catch-up over budget: watermark kept', flush=True)   # exit 4 (r14 swallowed it: exit 0)
        raise
    record(db, main, rows, through_at=claim, sweep=sweep, owner=owner)
    merged = sum(1 for r in rows if r.get('gone', {}).get('state') == 'MERGED')
    print(f'PR ledger: catch-up: {len(rows)} PRs ({merged} merged), watermark {iso_ms(max(claim, floor))}',
          flush=True)
    return claim, [r['pr'] for r in rows]


# --- vanished PRs: read by number, with their files, before anything is put (040 pr_ingest_gone) ---------------------
# r9: no automatic release. A PR is live unless an operator released it (pr_ingest_gone.released_at at its current
# observed_at; docs/pr-ledger-put.md section 8) or (r10, P1-9) it is MERGED and retired: the site's usable main (a
# probe's mainSha, same cycle) contains its merge commit (Sender.bind_main). Until then the SITE frees its paths once
# its usable main has the PR's final blobs. r13 (policy): a PR read CLOSED holds nothing (a reopen is a new hold).
LIVE_SQL = '''SELECT r.* FROM merger_handoff.pr_ingest_pr r WHERE NOT EXISTS (SELECT FROM merger_handoff.pr_ingest_gone g
    WHERE g.pr = r.pr AND g.observed_at = r.observed_at
      AND (g.state = 'CLOSED' OR g.released_at IS NOT NULL OR g.retired_at IS NOT NULL))'''
# a PR the last complete sweep did not list, whose state and files were not read since (no gone row at observed_at)
UNREAD_SQL = ('r.sweep < s.complete_sweep AND NOT EXISTS (SELECT FROM merger_handoff.pr_ingest_gone g '
              'WHERE g.pr = r.pr AND g.observed_at = r.observed_at)')
VANISHED_SQL = ("SELECT coalesce(json_agg(x.pr ORDER BY x.pr), '[]') FROM (SELECT r.pr "
                'FROM merger_handoff.pr_ingest_pr r CROSS JOIN merger_handoff.pr_ingest_state s '
                f'WHERE s.complete_sweep >= 1 AND {UNREAD_SQL} ORDER BY r.pr LIMIT {GONE_PER_CYCLE}) x;')


def pr_state(value, number):
    """(state, merged_at, merge_oid) of one pullRequest answer; UNKNOWN unless the answer is whole."""
    if not isinstance(value, dict) or value.get('number') != number or value.get('state') not in (
            'OPEN', 'CLOSED', 'MERGED'):
        return 'UNKNOWN', None, None
    if value['state'] == 'MERGED' or value.get('merged') is True:
        commit = value.get('mergeCommit')
        oid = commit.get('oid') if isinstance(commit, dict) else None
        try:
            merged = ingest.timestamp(value.get('mergedAt'))
        except ValueError:
            return 'UNKNOWN', None, None
        if not isinstance(oid, str) or not OID.fullmatch(oid):
            return 'UNKNOWN', None, None
        return 'MERGED', merged, oid
    return value['state'], None, None


def read_vanished(root, repo, budget, read, db, main, clock=utc_now, sleep=None, owner=None):
    """Read the PRs the last complete sweep did not list (GONE_PER_CYCLE a cycle) by number, with their files, and
    record them with their state. Returns their numbers. Any read that fails raises (the step fails: the site is
    invalidated); until every vanished PR is read the store is not publishable (store_view: vanished-unread)."""
    sleep = sleep or time.sleep
    if not ledger_state(db).get('complete_sweep'):
        return []
    numbers = json.loads(db(VANISHED_SQL))
    if not numbers:
        return []
    listed_at = certified_now(db, clock)
    nodes = read_nodes(repo, numbers, root, budget, read, sleep)
    rows = [by_number(repo, n, nodes.get(n), root, budget, read, listed_at, sleep) for n in numbers]
    record(db, main, rows, owner=owner)
    states = {}
    for r in rows:
        key = r.get('gone', {}).get('state', 'OPEN into main')
        states[key] = states.get(key, 0) + 1
    print(f'PR ledger: vanished PRs read: {len(rows)} ({states})', flush=True)
    return [r['pr'] for r in rows]


# --- what the store proves ----------------------------------------------------------------------------------------
# r12 (P1-1): the claim is the last one a catch-up certified (caught_up_through), never s.through_at: a page of the next
# sweep raises that past PRs opened and closed (or merged) since the catch-up, which no sweep page lists
STORE_VIEW = ("SELECT json_build_object('through_at', l.caught_up_through, 'complete_sweep', s.complete_sweep, "
              "'from_sweep', l.from_sweep, 'caught_up_sweep', l.caught_up_sweep, 'coverage_from', l.coverage_from, "
              "'store_gen', l.store_gen, 'rewind_hold', l.rewind_hold, "
              "'hidden', coalesce((SELECT json_agg(json_build_object('pr', r.pr, 'reason', coalesce(r.reason, "
              "CASE WHEN r.head IS NULL THEN 'no-head' ELSE 'vanished-unread' END)) ORDER BY r.pr) "
              f'FROM ({LIVE_SQL}) r WHERE r.reason IS NOT NULL OR r.head IS NULL OR {UNREAD_SQL}), \'[]\')) '
              'FROM merger_handoff.pr_ingest_state s LEFT JOIN merger_handoff.pr_ingest_ledger l ON l.singleton;')


def store_view(db):
    """What the store can publish: dict(through (None; r12: the last claim a catch-up certified), complete_sweep (0
    until a sweep from 040's from_sweep on completed), caught_up (a catch-up begun after that sweep committed),
    since (r12: the coverage start, None before the first catch-up), hidden [live PRs whose paths are not all
    known: a PR-level reason, no head, or vanished and not read since]). Only a store with through, complete_sweep,
    caught_up, since and nothing hidden is put; anything else invalidates the site's copy. store_gen (r14): the
    store generation (040 store_gen; every store write moves it). rewind_hold (r18, review P1-3): 040's
    pr_ingest_ledger.rewind_hold, read in the same snapshot as the rows a put publishes (snapshot()): set, nothing is
    published (unpublishable: 'rewind-hold'), whenever another run set it."""
    return view_of(json.loads(db(STORE_VIEW)))


def view_of(got):
    """store_view()'s dict from STORE_VIEW's answer."""
    complete = int(got['complete_sweep'])
    if got.get('from_sweep') is None or complete < max(1, int(got['from_sweep'])):
        complete = 0
    return dict(through=ingest.timestamp(got['through_at']) if got.get('through_at') else None,
                complete_sweep=complete,
                caught_up=complete > 0 and int(got.get('caught_up_sweep') or 0) >= complete,
                since=ingest.timestamp(got['coverage_from']) if got.get('coverage_from') else None,
                hidden=got['hidden'], store_gen=got.get('store_gen'),
                # r18 (review P1-3): anything but an explicit false (no ledger row: null) holds
                rewind_hold=got.get('rewind_hold') is not False,
                # r16: what decides a bootstrap doubt (Sender.invalidate's phase rule)
                phase=[got.get(k) for k in ('from_sweep', 'caught_up_sweep', 'through_at', 'coverage_from')])


def unpublishable(view):
    """Why a store_view() cannot be put (the invalidate's reason), None when it can. r18 (review P1-3): a rewind hold
    first (another run set it after this one's start-up check): checked in the very snapshot each put is built from."""
    if view.get('rewind_hold'):
        return 'rewind-hold'
    if view['complete_sweep'] < 1:
        return 'no-complete-sweep'
    if not view['caught_up'] or view['through'] is None or view.get('since') is None:
        return 'not-caught-up'
    return 'hidden' if view['hidden'] else None


def ledger_rows(db, prs=None):
    """The rows to put. prs None (a seed): one row per path some live PR holds (contract 10: a seed REPLACES the site's
    rows, so it carries no null rows and stays the size of the holds; r10, P1-9). prs (a delta): every path those PRs
    ever had, null when nothing holds it any more.
    Per path (r10, P1-5/P1-9): filing and pr are the earliest live hold. merged is true only when every live hold is a
    merged PR's AND the latest of those merges (mergedAt, whole seconds) is one merge, or several that leave the same
    blob; blob is then that blob (None: deleted). Merges in the same second with different blobs (order unknown), or
    any open or closed hold beside them, are a plain filing: held until the merged ones retire (bind_main).
    r12 (P1-5): such a plain filing beside a merged hold is filed at the earlier of (the earliest hold, the coverage
    start), with the merged PR: the site holds an unlanded merged row whatever its filing time (contract 11, section
    6), and a plain filing must not drop that; filed no later than the coverage start, it holds every receipt the
    site can read (from_at) until the merged PR retires, and the row then falls back to the other holds' filings.
    r13 (P1-4): a merge before the coverage start (found by the bootstrap catch-up's merge lookback) is never put as
    merged: the site's main may lack it for good (a main rewound before the run's checkout), and a blob there must not
    free it. It is such a plain filing (held, no later than the coverage start) until a verified main contains its
    merge commit (bind_main retires it). Merges older than the lookback are not in the store (docs section 8)."""
    return rows_of(json.loads(db(rows_sql(prs), timeout=120)))


def rows_sql(prs=None):
    """ledger_rows()'s query (one JSON answer)."""
    scope = '' if prs is None else (f' AND pr IN (SELECT value::integer FROM '
                                     f'json_array_elements_text({literal(json.dumps(sorted(prs)))}::json))')
    return (
        f'WITH live AS ({LIVE_SQL}), '
        "hold AS (SELECT json_build_object('path', f.path, 'pr', r.pr, "
        "'filing_at', coalesce(a.filing_at, r.created_at), 'merged_at', g.merged_at, 'blob', f.blob, "
        "'merged', coalesce(g.state = 'MERGED' AND f.reason IN ('merged-present', 'merged-absent'), false)) AS h "
        'FROM live r JOIN merger_handoff.pr_ingest_file f ON f.pr = r.pr AND f.head = r.head '
        'AND f.observed_at = r.observed_at '
        'LEFT JOIN merger_handoff.pr_ingest_path a ON a.pr = r.pr AND a.path = f.path '
        'LEFT JOIN merger_handoff.pr_ingest_gone g ON g.pr = r.pr AND g.observed_at = r.observed_at '
        f"WHERE r.reason IS NULL AND f.path ~ '{PATH_SQL}'), "
        f"paths AS (SELECT DISTINCT path FROM merger_handoff.pr_ingest_path WHERE path ~ '{PATH_SQL}'{scope}) "
        "SELECT json_build_object('holds', coalesce((SELECT json_agg(h) FROM hold"
        + ('' if prs is None else " WHERE h->>'path' IN (SELECT path FROM paths)") + "), '[]'), "
        "'paths', " + ("'[]'::json" if prs is None else "coalesce((SELECT json_agg(path) FROM paths), '[]')") + ', '
        "'since', (SELECT coverage_from FROM merger_handoff.pr_ingest_ledger WHERE singleton));")


def rows_of(got):
    """ledger_rows()'s rows from rows_sql()'s answer."""
    since = ingest.timestamp(got['since']) if got.get('since') else EPOCH   # r12: the coverage start
    holds = {}
    for h in got['holds']:
        if PATH.fullmatch(h['path']):
            holds.setdefault(h['path'], []).append(h)
    rows = []
    for path in sorted(set(holds) | {p for p in got['paths'] if PATH.fullmatch(p)}):
        held = holds.get(path)
        if not held:
            rows.append(dict(path=path, filing_at=None, pr=None, merged=False, blob=None))
            continue
        first = min(held, key=lambda h: (ingest.timestamp(h['filing_at']), h['pr']))
        filed, pr = ingest.timestamp(first['filing_at']), first['pr']
        merged, blob = False, None
        if any(h['merged'] for h in held):
            last = max(ingest.timestamp(h['merged_at']) for h in held if h['merged'])
            blobs = {h['blob'] for h in held if h['merged'] and ingest.timestamp(h['merged_at']) == last}
            if all(h['merged'] and ingest.timestamp(h['merged_at']) >= since for h in held) and len(blobs) == 1:
                merged, blob = True, blobs.pop()
            else:   # r12 (P1-5): the merged hold is kept: held for every receipt the site reads (>= since)
                latest = min(h['pr'] for h in held if h['merged'] and ingest.timestamp(h['merged_at']) == last)
                if filed > since:
                    filed, pr = since, latest
        if blob is not None and not (isinstance(blob, str) and OID.fullmatch(blob)):
            raise ValueError('invalid merged blob')
        rows.append(dict(path=path, filing_at=filed, pr=pr, merged=merged, blob=blob))
    return rows


# r15 (review P1-2): everything a put is built from, read in ONE snapshot. r14 read the store view (generation, claim,
# coverage start, hidden PRs) and the rows in separate transactions: another writer's commit in between (a PR recorded
# too-many-files, a foreign merge) went out as a delta of the earlier generation (a tombstone for a hidden PR, or an
# empty delta while the store had moved on), and its paths read free.
SNAPSHOT_BEGIN = 'BEGIN ISOLATION LEVEL REPEATABLE READ, READ ONLY;\n'


def snapshot(db, prs=None):
    """(store_view(), ledger_rows(prs)) from one REPEATABLE READ, READ ONLY transaction: the rows are exactly the
    store at the view's store generation. Anything but two answers is a read error."""
    out = db(SNAPSHOT_BEGIN + STORE_VIEW + '\n' + rows_sql(prs) + '\nCOMMIT;', timeout=120)
    lines = [line for line in (out or '').strip().splitlines() if line.strip()]
    if len(lines) != 2:
        raise ValueError('store snapshot: not two answers')
    return view_of(json.loads(lines[0])), rows_of(json.loads(lines[1]))


# --- the site's main: verified chain and merged PRs retired against it (r10, P1-8 / P1-9) --------------------------
MAIN_STATE_SQL = ("SELECT json_build_object('verified', l.verified_main, "
                  # r11 (P1-C): the bootstrap catch-up (with its merge lookback) has committed
                  "'history', l.from_sweep IS NOT NULL AND l.caught_up_sweep >= greatest(1, l.from_sweep), "
                  "'merged', coalesce((SELECT json_agg(x) FROM "
                  "(SELECT g.pr, g.merge_oid AS oid FROM merger_handoff.pr_ingest_gone g "
                  'JOIN merger_handoff.pr_ingest_pr r ON r.pr = g.pr AND r.observed_at = g.observed_at '
                  "WHERE g.state = 'MERGED' AND g.retired_at IS NULL AND g.released_at IS NULL "
                  f'ORDER BY g.retire_checked_at NULLS FIRST, g.pr LIMIT {COMPARES}) x), \'[]\')) '
                  'FROM merger_handoff.pr_ingest_ledger l WHERE l.singleton;')
BIND_SQL = '''DO $bind$
DECLARE
    b jsonb := %s::jsonb;
BEGIN
    UPDATE merger_handoff.pr_ingest_ledger SET verified_main = (b->>'main')::merger_handoff.oid,
        store_gen = store_gen + 1   -- r14 (P1-2)
        WHERE singleton AND verified_main IS NOT DISTINCT FROM (b->>'verified')::merger_handoff.oid;
    IF NOT FOUND THEN
        RAISE EXCEPTION 'verified main moved';
    END IF;
    UPDATE merger_handoff.pr_ingest_gone g SET retire_checked_at = clock_timestamp(),
        retired_at = CASE WHEN g.pr IN (SELECT value::integer FROM jsonb_array_elements_text(b->'retired'))
                          THEN clock_timestamp() END,
        retired_main = CASE WHEN g.pr IN (SELECT value::integer FROM jsonb_array_elements_text(b->'retired'))
                            THEN (b->>'main')::merger_handoff.oid END
        WHERE g.pr IN (SELECT value::integer FROM jsonb_array_elements_text(b->'checked'))
          AND g.state = 'MERGED' AND g.retired_at IS NULL;
END $bind$;'''


def main_state(db):
    """dict(verified: the last site main verified (None: none since 040), history: the store's bootstrap catch-up
    committed, merged: [dict(pr, oid)] up to COMPARES unretired merged PRs, least recently checked first)."""
    return json.loads(db(MAIN_STATE_SQL))


def bind_store(db, verified, main, checked, retired, owner=None):
    write(db, BIND_SQL % literal(json.dumps(dict(
        verified=verified, main=main, checked=sorted(checked), retired=sorted(retired)))), owner)


# --- the site ---------------------------------------------------------------------------------------------------------
def oidc_token():
    url, bearer = os.environ.get('ACTIONS_ID_TOKEN_REQUEST_URL'), os.environ.get('ACTIONS_ID_TOKEN_REQUEST_TOKEN')
    if not url or not bearer:
        raise SiteRefused('no GitHub Actions OIDC token (id-token: write)')
    req = urllib.request.Request(audience_url(url), headers={'Authorization': f'bearer {bearer}'})
    with urllib.request.urlopen(req, timeout=20) as answer:
        return json.load(answer)['value']


def audience_url(url):
    """The token request URL with audience=AUDIENCE as its only audience (r9, P2: not a blind '&audience=')."""
    parts = urllib.parse.urlsplit(url)
    query = [(k, v) for k, v in urllib.parse.parse_qsl(parts.query, keep_blank_values=True) if k != 'audience']
    return urllib.parse.urlunsplit(parts._replace(query=urllib.parse.urlencode(query + [('audience', AUDIENCE)])))


def site_url(site=None):
    """https://host[:port] only (r9, P2: OMA_SITE cannot send the OIDC token over plain http or to a path)."""
    site = site or os.environ.get('OMA_SITE') or SITE
    if not SITE_URL.fullmatch(site):
        raise SiteRefused('OMA_SITE must be https://host[:port]')
    return f'{site}/api/queue'


def site_post(body, site=None, token=oidc_token):
    """POST {action: pr_ledger_put, oidc, ...body} to /api/queue; the answer's JSON, or SiteOff / SiteRefused /
    SiteConflict / SiteBusy (docs/pr-ledger-put.md section 5)."""
    url = site_url(site)
    try:
        data = json.dumps(dict(body, action='pr_ledger_put', oidc=token())).encode()
    except (OSError, ValueError, KeyError) as error:
        raise SiteBusy(f'OIDC token: {type(error).__name__}') from None
    req = urllib.request.Request(url, data=data, method='POST', headers={'Content-Type': 'application/json'})
    try:
        with urllib.request.urlopen(req, timeout=60) as answer:
            got = json.load(answer)
    except urllib.error.HTTPError as error:
        if error.code == 404:
            # r18 (review P1): NO 404 is an answer, whatever its body (SiteOff is a SiteBusy: owed, exit 7). The
            # receiver's own shadow-off body is only named in the log: its branch does not touch the ledger
            if site_off_body(error):
                raise SiteOff('HTTP 404 accept_shadow_disabled: the site\'s shadow is off and its ledger untouched '
                              '(an old seed reads again once shadow is on): not an acknowledgement') from None
            raise SiteOff('HTTP 404 (not the receiver\'s answer): not an acknowledgement') from None
        if error.code == 409:
            try:
                code = json.load(error).get('error')
            except (OSError, ValueError, AttributeError):
                code = None
            raise SiteConflict(f'the site refused the chunk order, generation or base (409 {code})', code) from None
        if error.code in (400, 401, 403, 413):
            raise SiteRefused(f'the site refused the put (HTTP {error.code})') from None
        raise SiteBusy(f'HTTP {error.code}') from None
    except (OSError, ValueError) as error:
        raise SiteBusy(type(error).__name__) from None
    if not isinstance(got, dict) or got.get('ok') is not True:
        raise SiteBusy('unexpected answer')
    return got


def site_off_body(error):
    """True only when an HTTP error's body is strict JSON (review_patch.bounded_json: no duplicate key, at most 1 MiB)
    equal to SITE_OFF_404. r18: for the log only (a 404 is never an acknowledgement, either way)."""
    try:
        return bounded_json(error) == SITE_OFF_404
    except (OSError, ValueError, AttributeError, TypeError):
        return False


ANSWER = ('ok', 'contract', 'applied', 'throughAt', 'seeded', 'gen', 'doneGen', 'mainSha', 'epoch')


def answer_state(got):
    """The site's state from a 200 answer (docs/pr-ledger-put.md section 4): dict(through, seeded, gen, done_gen,
    main, applied, epoch). Every field is required. contract != 12 (r12, P1-6: a receiver without the seed's base
    check or the coverage start, from_at; r14, P1-4: a contract-11 receiver also takes an r12/r13 sender's chunks)
    raises SiteRefused: no put at all; a malformed field raises SiteBusy: never guessed."""
    if not isinstance(got, dict) or got.get('contract') != CONTRACT:
        raise SiteRefused(f'the site is not on the pr_ledger_put contract {CONTRACT} (contract '
                          f'{got.get("contract") if isinstance(got, dict) else None!r})')
    if any(k not in got for k in ANSWER):
        raise SiteBusy('answer: a field is missing')
    at, seeded, gen, done, main = got['throughAt'], got['seeded'], got['gen'], got['doneGen'], got['mainSha']
    try:
        at = ingest.timestamp(at) if at is not None else None
    except ValueError:
        raise SiteBusy('answer: throughAt') from None
    if (type(seeded) is not bool or type(gen) is not int or type(done) is not int or not 0 <= done <= gen
            or type(got['applied']) is not int or got['applied'] < 0
            or type(got['epoch']) is not int or got['epoch'] < 0
            or main is not None and not (isinstance(main, str) and OID.fullmatch(main))):
        raise SiteBusy('answer: seeded / gen / doneGen / applied / mainSha / epoch')
    return dict(through=at, seeded=seeded, gen=gen, done_gen=done, main=main, applied=got['applied'],
                epoch=got['epoch'])


def parts_of(rows):
    """Chunks of at most ROWS_MAX rows and BODY_MAX bytes; at least one (an empty final chunk)."""
    parts, cur, cur_bytes = [], [], 0
    for r in rows:
        size = len(json.dumps(wire(r))) + 2   # json.dumps separates list items with ', '
        if cur and (len(cur) >= ROWS_MAX or cur_bytes + size > BODY_MAX):
            parts.append(cur)
            cur, cur_bytes = [], 0
        cur.append(r)
        cur_bytes += size
    parts.append(cur)
    return parts


def wire(row):
    held = row['filing_at'] is not None
    merged = held and row.get('merged') is True
    return dict(path=row['path'], filing_at=iso_ms(row['filing_at']) if held else None,
                pr=row['pr'] if held else None, merged=merged, blob=row.get('blob') if merged else None)


class Sender:
    """The site's copy of the ledger (contract: docs/pr-ledger-put.md). site: the state the site last answered.
    contains(ancestor, descendant): GitHub ancestry (REST compare), bound by run(); None: nothing can be verified.
    anchor (r12, P1-3): the run's own main (its trusted checkout), bound by run(): the first verified site main must
    contain it. reserve (sweep speed, bound by run() once 040 is usable: Pace.site): every post is reserved in the
    store's hourly site cap before it is made. monotonic (bound by run()): the clock of the busy back-off (r15 review
    P2, c: after a busy answer a put waits SITE_BACKOFF, doubling; an invalidate never waits)."""
    def __init__(self, post=site_post, clock=utc_now, contains=None, anchor=None, reserve=None, monotonic=None):
        self.clock, self.contains, self.anchor, self.reserve = clock, contains, anchor, reserve
        self.monotonic = monotonic
        self.urgent = False        # an invalidate (and the probe it needs) is in progress: see Pace.site
        self.backoff, self.backoff_until = 0.0, None   # the busy back-off (seconds, monotonic end)
        self.urgent_backoff, self.urgent_until = 0.0, None   # r17: the invalidates' own back-off (URGENT_BACKOFF)

        def reserved(body):
            urgent = self.urgent
            # r17 (review P2): an invalidate (and its probe) waits out its OWN back-off, set only by an unanswered
            # invalidate or probe: under a persistent 5xx / 429 they back off too (r16: every cycle, 15-30 s apart,
            # for the whole run), and the debt stays owed (exit 7); a busy chunk never delays one
            until, wait = (self.urgent_until, self.urgent_backoff) if urgent else (self.backoff_until, self.backoff)
            if until is not None and self.monotonic is not None and self.monotonic() < until:
                raise SiteBackoff(f'the site was busy: no {"invalidate" if urgent else "put"} for {wait:.0f} s')
            if self.reserve is not None:
                self.reserve(urgent=urgent)
            if 'probe' not in body:   # r18c: a site write (a chunk or an invalidate) is about to go out
                self.writes += 1
            if 'gen' in body:   # r18d: a chunk: until its generation is acknowledged, nothing is vouched for
                self.vouched = None
            try:
                got = post(body)
                self.check_epoch(got)   # r18b: an epoch below one already seen (a restored site) is no answer
            except SiteCapped:
                raise
            except SiteBusy:
                self.backoff = min(SITE_BACKOFF[1], max(SITE_BACKOFF[0], self.backoff * 2))
                if urgent:
                    self.urgent_backoff = min(URGENT_BACKOFF[1], max(URGENT_BACKOFF[0], self.urgent_backoff * 2))
                if self.monotonic is not None:
                    self.backoff_until = self.monotonic() + self.backoff
                    if urgent:
                        self.urgent_until = self.monotonic() + self.urgent_backoff
                raise
            if urgent:   # an answered invalidate or probe ends the invalidates' back-off
                self.urgent_backoff, self.urgent_until = 0.0, None
            # a probe answered says nothing of the put after it: only a chunk that went through ends the back-off.
            # r18d: nor does an invalidate (urgent): a shadow-off receiver answers invalidates and 404s every chunk,
            # and the publish-failed fence (send) must not turn that into a seed + invalidate every cycle
            if 'probe' not in body and not urgent:
                self.backoff, self.backoff_until = 0.0, None
            return got
        self.post = reserved
        self.site = None           # None: not probed yet this run (or re-probe after a conflict or a lost answer)
        self.full_sent = False     # False: the next put is a seed (every held path)
        self.dirty = set()         # PRs re-recorded since the last put
        self.stopped = None        # why puts stopped for this run
        self.owed = None           # r11 (P1-E): an invalidate this run needed and the site did not acknowledge
        self.ancestry = {}         # (ancestor, descendant) -> bool, read this run (r10)
        self.mine = None           # r13 (P1-2): (gen, epoch) of this sender's last complete put, as the site answered
        self.own = None            # r14 (P1-2): the store generation this sender's own last put or write left
        self.epoch_seen = None     # r14 (P1-3): the greatest epoch any answer showed this sender
        self.quiet = None          # r15 (P2): the last acknowledged invalidate of a lasting doubt: dict(why, epoch,
                                   # gen, done_gen); the same doubt again posts only when a probe shows the site
                                   # could have been seeded since (run_cycles pauses 15-30 s between such cycles);
                                   # r16: and store_gen / phase, the store it was posted for (read before posting)
        self.conflict = None       # r16: the last 409's error code (guard)
        self.writes = 0            # r18c: site writes attempted (chunks, invalidates: every post but a probe)
        self.vouched = None        # r18d: what the site's current state is, as far as this sender can vouch for it:
                                   # 'put' (its last exchange: an acknowledged put, no chunk since), 'invalidated'
                                   # (an acknowledged invalidate, no chunk since), None (a chunk not acknowledged,
                                   # or nothing yet this run: an earlier run's seed is not vouched for)
        self.reseed_owed = False   # r18d (r18c review P2): a 409 seed_required whose immediate reseed failed: owed
                                   # (exit 7) until a SEED is acknowledged (an acknowledged invalidate does not pay it)
        self.sent_view = None      # r18d: the store view send() read before its probe (the fence's store check)
        self.cycle_from = 0        # r18c: self.writes when the current cycle began (begin_cycle)

    def begin_cycle(self):
        """r18c: a new cycle (run_cycles) or the run's start (run): the site writes counted from here on are this
        cycle's (wrote_this_cycle)."""
        self.cycle_from = self.writes

    def wrote_this_cycle(self):
        """r18c: True when a site write (a chunk, an invalidate; answered or not) was attempted since begin_cycle."""
        return self.writes != self.cycle_from

    def quiet_deadline(self):
        """r18c (site owner's r18b review, P2, availability): a Deadline stop needs no invalidate when nothing was
        written to the site in this cycle and nothing is owed: the site then holds exactly what it held at the last
        acknowledged exchange, as when a run ends at its time limit, and freshness (60 min) ages it out. A seed is
        never left half readable: its chunks are site posts with no GitHub request between them (no Deadline inside
        one), and a generation in flight (gen != done_gen, an abandoned seed included) reads UNKNOWN on the site
        until a later seed completes (docs section 6). Any write this cycle (or a debt) keeps r18's doubt."""
        if self.owed or self.wrote_this_cycle():
            return False
        print('PR ledger: the run\'s deadline came before any site write this cycle: no invalidate (the last '
              'acknowledged site state stays; freshness ages it out)', flush=True)
        return True

    @property
    def site_main(self):
        return self.site['main'] if self.site else None

    def uncertain(self, why):
        """A store write may have landed without its answer: the next put is a seed."""
        if self.full_sent:
            print(f'PR ledger: {why}: the next put carries every path', flush=True)
        self.full_sent, self.own = False, None

    def forget(self):
        """The site's state is unknown (a lost answer, a conflict): probe again and seed next. r10 (P1-1): whatever was
        posted may have landed (a seed's final chunk included); r14: every doubt invalidates anyway."""
        self.full_sent, self.site, self.quiet = False, None, None

    def wrote(self, before, after):
        """r14 (P1-2): one of this sender's own store writes moved the store generation from `before` to `after` (read
        in the write's own transaction, under the writers' locks). Its dirty set accounts for that write only when
        `before` is the generation it already accounted for (own): any other write in between (another sender's
        records, page, catch-up chunk, vanished read, binding; an operator's release) leaves `own` unset, and the
        next put a seed."""
        self.own = after if before is not None and after is not None and before == self.own else None

    def check_epoch(self, got):
        """r18b: the site's epoch only rises (receiver item 25: every move is max(epoch + 1, now_ms)), so an answer
        whose epoch is below the greatest this sender has seen comes from a site restored from a backup (or a stale
        replica): nothing it says counts (no put on it, no acknowledgement), and the site must be invalidated afresh
        (docs section 10, item 20). The doubt 'epoch-rewound' is owed (exit 7 unless a later invalidate is
        acknowledged with an epoch above every one seen), and this answer is busy (the urgent back-off applies).
        r18d (r18c review P2): the contract is checked FIRST (an answer off contract 12 is a refusal, SiteRefused,
        whatever its epoch): r18b/r18c read the epoch of an answer whose contract it then refused."""
        if not isinstance(got, dict) or got.get('contract') != CONTRACT:
            answer_state(got)   # r18d (r18c review P2): the contract first (SiteRefused), then the epoch
        epoch = got.get('epoch')
        if type(epoch) is int and self.epoch_seen is not None and epoch < self.epoch_seen:
            self.owed = self.owed or 'epoch-rewound'
            print(f'ALERT PR ledger: the site answered epoch {epoch}, below {self.epoch_seen} already seen (restored '
                  'from a backup?): not an answer; owed until a fresh invalidate is acknowledged', flush=True)
            raise SiteBusy(f'epoch went back ({epoch} < {self.epoch_seen})')

    def absorb(self, got):
        self.check_epoch(got)   # (also checked in post(); a post replaced in a test still gets it)
        self.site = answer_state(got)
        if self.epoch_seen is None or self.site['epoch'] > self.epoch_seen:
            self.epoch_seen = self.site['epoch']
            # r18e: every new site epoch is logged, so a D1 restore can be checked against the highest epoch any
            # run saw (docs/pr-ledger-put.md section 8)
            print(f'PR ledger: site epoch {self.epoch_seen}', flush=True)
        return self.site

    def probe(self):
        self.site = None
        return self.absorb(self.post(dict(probe=True)))

    def guard(self, action):
        """Run one exchange with the site; the outcome name, or None when it went through."""
        self.conflict = None
        try:
            action()
        except SiteRefused as error:
            self.stopped = 'refused'
            # r13 (P2): the site may still read the last seed, and this run can neither update nor invalidate it:
            # owed (exit 7), whatever the store says later
            self.owed = self.owed or 'refused'
            print(f'ALERT PR ledger: {error}: no more puts this run', flush=True)
            return self.stopped
        except SiteConflict as error:
            self.forget()
            self.conflict = getattr(error, 'code', None)
            print(f'PR ledger: {error}: a new seed after a fresh probe', flush=True)
            return 'conflict'
        except SiteCapped as error:
            # sweep speed (review): a hard cap: nothing more is posted this run (no request was made); a doubt from
            # here on stays owed (exit 7), as after a refusal; the listing stops too (run_cycles: 'budget')
            self.forget()
            self.stopped = 'site-cap'
            print(f'ALERT PR ledger: {error}: no more site exchanges this run', flush=True)
            return self.stopped
        except SiteBusy as error:
            self.forget()   # a chunk (even the final) may have landed unanswered
            print(f'PR ledger: site exchange not made ({error}); a seed next cycle', flush=True)
            return 'busy'
        return None

    def invalidate(self, why, probed=False, view=None):
        """r9 (P1-4): make the site read unknown now. Kept until a later seed completes (docs section 3.3); the site's
        epoch moves, so no chunk prepared before it can land after it (contract 10). Acknowledged only by an answer
        with seeded: false and an epoch greater than any this sender has seen (r11, P1-E: a probe first when it has
        seen none); otherwise it is owed (run() exits 7). r14 (P1-3): EVERY doubt posts its own invalidate; no earlier
        acknowledgement is ever reused (another sender may have staged part of a seed at that epoch since, and its
        final chunk would make the site readable: only a new epoch voids it).
        r15 (review P2): a lasting doubt (the same store reason as the last acknowledged invalidate, nothing owed)
        probes (unless probed: send() did, this cycle) and posts again only when the site could have been seeded
        since that acknowledgement: seeded, another epoch, or its gen or doneGen moved (another sender's chunk, part
        0 of a seed included). Nothing is cached: every such doubt reads the site's state first. Any other doubt
        posts as r14. run_cycles pauses 15-30 s after a cycle that ended on a persistent store doubt (no post per
        sweep page).
        r16 (r15 review P1): the probe alone cannot see a seed still in flight: another sender may have probed this
        very epoch and snapshotted a publishable store since (the store moved: hidden, then not, then hidden again),
        and its chunks land after a quiet cycle. So the same doubt stays quiet only when the store has not moved
        either: view (the snapshot this doubt was read from, BEFORE any post) has the store_gen recorded with the
        acknowledged invalidate (also read before it was posted). A bootstrap doubt (BOOTSTRAP: no complete sweep, not
        caught up) may instead keep the same phase (from_sweep, caught_up_sweep, caught_up_through, coverage_from):
        caught_up_sweep only rises within one from_sweep, so the store stayed unpublishable for every sender
        throughout (its sweep pages move store_gen, and must not each post). No view: never quiet.
        r18 (review P1-2): only QUIET doubts may stay quiet: the bootstrap (phase rule) and 'hidden' read from this
        cycle's post-probe snapshot (probed, store_gen rule). no-usable-main, main-behind, main-unverified and
        claim-before-coverage are not caused by the store (an unmoved store_gen says nothing of them): they post every
        time. r18 (review P1-1): no 404 is an acknowledgement (SiteOff is busy): owed."""
        # r12 (P1-7): puts stopped (refused) does not pay a doubt: it stays owed (exit 7). r15 review (P2, a): the
        # hour's site cap (site-cap) stops puts only: an invalidate is still posted (counted past the cap, Pace.site)
        if self.stopped and self.stopped != 'site-cap':
            self.owed = self.owed or why
            return self.stopped
        # r18 (review P1-2): quiet only for QUIET: a bootstrap doubt (its phase, or an unmoved store) and 'hidden' read
        # from THIS cycle's post-probe snapshot (probed, its store_gen). Every other doubt posts, every time
        quiet = self.quiet if why in QUIET and not self.owed else None
        if quiet is not None and quiet['why'] == why and view is not None and (
                why == 'hidden' and probed and view.get('store_gen') is not None
                and view['store_gen'] == quiet['store_gen']
                or why in BOOTSTRAP and (view.get('store_gen') is not None and view['store_gen'] == quiet['store_gen']
                                         or view.get('phase') is not None and view['phase'] == quiet['phase'])):
            if not (probed and self.site):
                self.urgent = True
                try:
                    failed = self.guard(self.probe)
                finally:
                    self.urgent = False
                if failed:
                    self.owed = why
                    return failed
            site = self.site
            if (not site['seeded'] and site['epoch'] == quiet['epoch'] and site['gen'] == quiet['gen']
                    and site['done_gen'] == quiet['done_gen']):
                print(f'PR ledger: {why}: still invalidated (unseeded at epoch {site["epoch"]}, nothing staged '
                      'since, the store unmoved): no new post', flush=True)
                return why   # nothing could have been seeded since the acknowledgement: no new post
        self.quiet = None
        self.urgent = True
        try:
            if self.epoch_seen is None:
                failed = self.guard(self.probe)
                if failed:
                    self.owed = why
                    return failed
            before = self.epoch_seen

            def post():
                got = self.absorb(self.post(dict(invalidate=True, reason=why, contract=CONTRACT)))
                if got['seeded'] or got['epoch'] <= before:
                    raise SiteBusy('invalidate answered seeded or without a new epoch')
            failed = self.guard(post)
        finally:
            self.urgent = False
        if failed:   # r18 (review P1-1): a 404 too (SiteOff is busy): only an answered invalidate clears the debt
            self.owed = why
            print(f'ALERT PR ledger: {why}: the invalidate was not acknowledged ({failed})', flush=True)
            return failed
        self.full_sent, self.owed, self.vouched = False, None, 'invalidated'
        if why in QUIET:   # r15 (P2): the pause before the same doubt posts again (r18: QUIET only)
            self.quiet = dict(why=why, epoch=self.site['epoch'], gen=self.site['gen'], done_gen=self.site['done_gen'],
                              store_gen=(view or {}).get('store_gen'), phase=(view or {}).get('phase'))
        # r12 (P1-7): said only once the site acknowledged it
        print(f'ALERT PR ledger: {why}: the site is invalidated at epoch {self.site["epoch"]} (reads unknown until '
              'the next complete seed)', flush=True)
        return why

    def shutdown(self, why):
        """r11 (P1-E): before the ledger stops (a mode other than shadow, the step before a 040 reset): True once the
        site reads unknown, acknowledged (r17 also took the receiver's 404 accept_shadow_disabled: no more, r18).
        r12 (P1-8): always an invalidate (an epoch bump the
        site acknowledged), never a probe alone: an unseeded site may still have a seed in flight (a generation part
        way, or a chunk still on the wire) whose final chunk would make it readable; the new epoch refuses it.
        r13/r14 (P1-3): never an earlier acknowledgement either; invalidate() always posts. A fresh sender (the
        workflow's off mode) probes first, for the epoch it must see exceeded: 2 requests (r14 review P2: a probe
        alone that shows seeded: false cannot tell a chunk still on the wire, so it is kept).
        r18 (review P1-1): True ONLY on an acknowledged invalidate; any 404 (the receiver's accept_shadow_disabled
        included: its shadow-off branch leaves the ledger, and so an old seed, as it was) is False, exit 7. The
        off-mode shutdown must therefore run while the site's shadow is ON (docs, rollout step 1)."""
        got = self.invalidate(why)
        return got == why

    def bind_main(self, db, main):
        """r10 (P1-8, P1-9), on the site's main of a probe made this cycle: None when bound, else why the site must
        read unknown. The site's usable main must contain the last one verified (pr_ingest_ledger.verified_main; a
        rewound main fails, so merges the store never recorded because a usable main had them cannot read free);
        then it becomes the verified one, and every unretired merged PR (COMPARES a cycle, rotating) whose merge
        commit it contains is retired: it can land nothing more, its paths are put again (dirty).
        r11 (P1-C): the first main is verified only once the store's history is complete (the bootstrap catch-up, with
        its merge lookback, has committed): a main seen before that proves nothing about the merges the store has not
        recorded yet. Until then nothing is bound or retired (and the store is not publishable: store_view
        invalidates). r11 (P2): GitHub's limits (Throttled, OverBudget) are the run's doubts 'throttled' / 'budget'
        (invalidate and stop, as in the listing), not a main that failed verification.
        r12 (P1-3): the first main verified must also contain the run's own main (anchor, its trusted checkout, older
        than the bootstrap catch-up's merge lookback): a site main without an old merge (rewound, or not synced) that
        the store never recorded (before the lookback) would read its paths free. Until it does: 'main-behind'."""
        if main is None:
            return 'no-usable-main'   # the site reads unknown anyway; it must not become readable unverified
        state = main_state(db)
        verified, merged = state.get('verified'), state.get('merged') or []
        if verified is None and not state.get('history'):
            return None
        fresh = []

        def ancestor(a, d):   # ancestry of two fixed commits never changes: each pair is read once a run
            if a == d:
                return True
            if (a, d) not in self.ancestry:
                if self.contains is None:
                    raise RuntimeError('no ancestry reader')
                self.ancestry[(a, d)] = self.contains(a, d)
                fresh.append((a, d))
            return self.ancestry[(a, d)]
        try:
            if verified is None and self.anchor is not None and not ancestor(self.anchor, main):
                print(f'PR ledger: the site main {main} does not contain this run\'s main {self.anchor} yet: unknown '
                      'until it does', flush=True)
                return 'main-behind'
            if verified is not None and not ancestor(verified, main):
                print(f'ALERT PR ledger: the site main {main} does not contain the verified main {verified} '
                      '(rewound?): unknown until it does, or an operator re-anchors (docs section 8)', flush=True)
                return 'main-not-descendant'
            retired = [m['pr'] for m in merged if self.contains is not None and ancestor(m['oid'], main)]
        except Deadline:
            return 'deadline'
        except ingest.Throttled:
            return 'throttled'
        except ingest.OverBudget:
            return 'budget'
        except READ_ERRORS as error:
            print(f'PR ledger: site main not verified ({type(error).__name__})', flush=True)
            return 'main-unverified'
        if verified != main or fresh or retired:
            checked = [m['pr'] for m in merged if (m['oid'], main) in self.ancestry or m['oid'] == main]
            bind_store(db, verified, main, checked, retired, owner=self)
        if retired:
            print(f'PR ledger: {len(retired)} merged PR(s) retired: their merge commits are in the site main {main}',
                  flush=True)
        self.dirty.update(retired)
        return None

    def vouches(self, view):
        """r18d (r18c review P1): True when this sender can vouch that the site's current state is still right
        without a new publication: its last site exchange was an acknowledged invalidate (the site reads unknown) and
        no chunk went out since, or an acknowledged put with no chunk since, nothing dirty and the store (view, read
        this send before its probe) at the generation that put (and this sender's own writes since) left. Anything
        else (a chunk unacknowledged, a store moved by anyone, an earlier run's seed, no view): False."""
        if self.owed or self.vouched is None:
            return False
        if self.vouched == 'invalidated':
            return True
        return (not self.dirty and isinstance(view, dict) and view.get('store_gen') is not None
                and self.own is not None and view['store_gen'] == self.own)

    def send(self, db, full=False, doubt=None):
        """One put (one generation, possibly chunked), or an invalidate when the store cannot be published or a step of
        this cycle failed (doubt). Returns what happened, for the log and the tests. r16 (r15 review P2): a 409
        seed_required (the site unseeded at the epoch the put read: it reads unknown) is answered at once by a fresh
        probe and a seed of the store as it is now (still checked publishable), once; r15 left it to a later cycle,
        and a run ending there exited 0 with the site unseeded.
        r18d (r18c review P1, Codex): the publish-failed fence. A publication that was not acknowledged (its probe or
        a chunk busy, a 404, a 409, a partial answer, the cap) left the site as it was: an older seed of this or an
        earlier run, still readable known/free, while the store has moved on (r18c: owed nothing, exit 0, the old
        seed readable; only the shutdown made a debt). Unless the sender can vouch for the site's current state
        (vouches(): no chunk since an acknowledged put on an unmoved store, or since an acknowledged invalidate), the
        doubt 'publish-failed' is owed and its invalidate is posted at once (urgent: its own back-off and cap, as every
        invalidate); not acknowledged by the run's end: exit 7. A pure back-off of a cycle with nothing new since the
        last acknowledgement stays quiet. A failed immediate reseed is 'reseed-failed' (owed the same way) and, on top,
        reseed_owed: exit 7 until a seed is acknowledged."""
        self.sent_view = None
        got = self.send_once(db, full, doubt)
        why = 'publish-failed'
        if got == 'conflict' and self.conflict == 'seed_required' and not self.stopped:
            print('PR ledger: the site needs a seed (409 seed_required): a fresh probe and a seed now', flush=True)
            got = self.send_once(db, True)
            # r18 (review P2): a reseed that did not go through (no answer, another 409, a partial answer, the cap)
            # is owed (exit 7, and the next cycle invalidates first): r17 exited 0 with the site unseeded. r18d: and
            # stays owed (reseed_owed) until a seed is acknowledged: an acknowledged invalidate leaves the site
            # unseeded, which is what the debt reports
            if got in PUBLISH_FAILED or got == 'refused':
                self.reseed_owed, why = True, 'reseed-failed'
                self.owed = self.owed or why
                print(f'ALERT PR ledger: the seed the site asked for did not go through ({got}): owed', flush=True)
        if got in PUBLISH_FAILED and (self.owed == why or not self.owed and not self.vouches(self.sent_view)):
            self.owed = self.owed or why
            print(f'ALERT PR ledger: a publication was not acknowledged ({got}) and the site may still read an older '
                  f'seed: {why} is owed, invalidating now', flush=True)
            if not self.stopped or self.stopped == 'site-cap':   # refused: owed (exit 7), nothing posted
                self.invalidate(why)   # acknowledged: the debt is paid (owed None); else owed (exit 7)
        return got   # the publication's own outcome (the invalidate's is in owed and the log)

    def send_once(self, db, full=False, doubt=None):
        """send()'s one attempt."""
        if self.stopped:
            return self.invalidate(doubt) if doubt else self.stopped   # r12 (P1-7): an unpaid doubt stays owed
        if full:
            self.full_sent = False
        if doubt:   # r10 (P1-2): before any database read (the database may be what failed)
            return self.invalidate(doubt)
        try:
            # sweep speed: the store first. One that cannot be published whatever the site's main (no complete sweep,
            # no catch-up after it: nothing is bound or retired before the bootstrap catch-up, bind_main) needs no
            # probe: it posts its own invalidate (r14: every doubt does; invalidate() probes only when this sender has
            # seen no epoch yet), owed (exit 7) when not acknowledged
            first = self.sent_view = store_view(db)
            early = unpublishable(first)
            if early in BOOTSTRAP:
                return self.invalidate(early, view=first)
            if early == 'rewind-hold':   # r18 (review P1-3): another run set the hold: nothing more is published
                return self.invalidate(early)
            # every cycle that may publish: a fresh epoch and main (r10); the main binding and retirements come
            # first, so a retired merged PR (one over the file cap included) no longer hides the store
            failed = self.guard(self.probe)
            if failed:
                if early:   # review (P1-4): a store already seen unpublishable
                    self.owed = self.owed or early         # ('hidden') owes its invalidate when the probe fails
                return failed
            why = self.bind_main(db, self.site['main'])
            if why == 'deadline' and self.quiet_deadline():   # r18c: nothing written to the site this cycle
                return why
            if why:
                # r18 (review P1-2): a site main doubt is not caused by the store: an unmoved store_gen says nothing
                # of it (r16/r17 kept it quiet on the PRE-probe view: another sender's delayed seed then landed). It
                # is never quiet (not in QUIET): no view, a fresh invalidate every cycle (LASTING pauses between).
                # r18 (Neon P2): a site main that does not descend from the verified one sets the rewind hold first
                if why == 'main-not-descendant':
                    try:
                        if db(SET_HOLD_SQL).strip() != 't':
                            raise RuntimeError('rewind hold not set')
                    except Exception as error:   # pylint: disable=broad-except  (the invalidate still goes out)
                        print(f'ALERT PR ledger: the rewind hold could not be set ({type(error).__name__})',
                              flush=True)
                got = self.invalidate(why, probed=True)
                # r12 (P2): GitHub's limits stop the run (run_cycles) whether or not the invalidate went through
                if why in ('throttled', 'budget', 'deadline'):
                    return why
                # r15: a site main that does not descend from the verified one is a rewind: fail closed (exit 6)
                return 'main-rewound' if why == 'main-not-descendant' else got
            # review (P1-1): ALWAYS read again after the probe and the binding (as r13/r14): a PR that turned hidden,
            # or a 040 reset, while the probe was on the wire must never be published from the earlier view.
            # r15 (P1-2): and read it with the rows, in ONE snapshot (snapshot()). A delta only when the site's state
            # is this sender's own (as r13/r14) and the snapshot's store generation is the one its own last write or
            # put left; otherwise the rows are read again, as a seed, in a new snapshot (and checked again)
            site = self.site
            seed = (not self.full_sent or not site['seeded'] or site['gen'] != site['done_gen']
                    or site['through'] is None or self.mine != (site['done_gen'], site['epoch'])
                    or self.own is None)
            dirty = set(self.dirty)
            while True:
                view, rows = snapshot(db, None if seed else dirty)
                why = unpublishable(view)
                if why == 'hidden':
                    shown = ', '.join(f"#{h['pr']} ({h['reason']})" for h in view['hidden'][:5])
                    print(f"PR ledger: {len(view['hidden'])} live PR(s) whose paths are not all known: {shown}",
                          flush=True)
                if why:
                    return self.invalidate(why, probed=True, view=view)
                # never past now - MARGIN, whatever either clock says (r10, P1-3: certified)
                claim = floor_ms(min(view['through'], certified_now(db, self.clock) - timedelta(seconds=MARGIN)))
                if claim < view['since']:
                    # r15 (P2): a runner whose clock is behind the one that set the coverage start: the site would
                    # 400 a seed whose from_at is after its through_at (exit 7). Unknown until the clock passes it
                    print(f'PR ledger: claim {iso_ms(claim)} before the coverage start {iso_ms(view["since"])}: '
                          'nothing to put yet', flush=True)
                    return self.invalidate('claim-before-coverage', probed=True, view=view)
                if seed or view.get('store_gen') is not None and view['store_gen'] == self.own and (
                        claim >= site['through']):
                    break
                seed = True   # r9 (P1-1) / r14 (P1-2): a store behind the site, or another writer: a seed
            return self.put(claim, view, rows, seed, dirty)
        except READ_ERRORS as error:   # r10 (P1-2): the store cannot be read: the site must not stay readable
            print(f'PR ledger: store unreadable ({type(error).__name__})', flush=True)
            return self.invalidate('store-unreadable')

    def put(self, claim, view, rows, seed, dirty):
        """One generation. r12 (contract 11): a seed names the doneGen it replaces (base_gen: P1-2, another sender's
        seed in between is refused, 409 base_gen) and its final chunk carries from_at = since, the coverage start
        (P1-3: the site reads a receipt before it as unknown). r13 (P1-2): a delta only on this sender's own last
        generation and epoch (mine: another sender's seed or delta since, even one with an older coverage start, is
        not what our dirty set builds on) and (r14, P1-2) on the store generation (store_gen) this sender's own last
        put or write left (own: any other write, another sender's committed chunk included, may have recorded PRs our
        dirty set lacks). r14 (P1-4): every chunk carries contract: 12. r15 (P1-2): claim, view (since, store_gen),
        rows and seed all come from one snapshot (send()); dirty: the PRs the delta's rows were read for."""
        since, store_gen = view['since'], view.get('store_gen')
        state = dict(rows=[], parts=[], seed=True, dirty=set())

        def put():
            site = self.site
            if not seed and not dirty and claim <= site['through']:
                state['result'] = 'not-newer'
                return
            parts = parts_of(rows)
            gen = max(site['gen'] + 1, int(self.clock().timestamp() * 1000))
            base, before, epoch = site['done_gen'], site['done_gen'], site['epoch']   # r12: seeds name it too
            for i, part in enumerate(parts):
                final = i + 1 == len(parts)
                got = self.absorb(self.post(dict(gen=gen, part=i, parts=len(parts), seed=seed, base_gen=base,
                                                 final=final, through_at=iso_ms(claim) if final else None,
                                                 from_at=iso_ms(since) if final and seed else None,
                                                 rows=[wire(r) for r in part], epoch=epoch, contract=CONTRACT)))
                if (got['applied'] != len(part) or got['gen'] != gen or got['epoch'] != epoch
                        or got['done_gen'] != (gen if final else before)
                        or final and not got['seeded']):
                    self.forget()
                    print(f'ALERT PR ledger: the site applied {got["applied"]} of {len(part)} rows (gen '
                          f'{got["gen"]}, doneGen {got["done_gen"]}, epoch {got["epoch"]}, our gen {gen}, epoch '
                          f'{epoch}): the next put is a seed', flush=True)
                    state['result'] = 'partial'
                    return
            state.update(rows=rows, parts=parts, seed=seed, dirty=dirty, result='put', mine=(gen, epoch))
        failed = self.guard(put)
        if failed:
            return failed
        if state['result'] != 'put':
            return state['result']
        self.full_sent, self.owed, self.mine, self.own, self.quiet = True, None, state['mine'], store_gen, None
        self.vouched = 'put'
        if state['seed'] and self.reseed_owed:   # r18d: only an acknowledged seed pays a failed reseed
            self.reseed_owed = False
            print('PR ledger: the seed the site asked for is acknowledged: the reseed debt is paid', flush=True)
        self.dirty -= state['dirty']
        lag = (self.clock() - claim).total_seconds()
        print(f'PR ledger: put {len(state["rows"])} rows ({"seed" if state["seed"] else "delta"}) in '
              f'{len(state["parts"])} request(s), through {iso_ms(claim)}, epoch {self.site["epoch"]}'
              f'{" (ALERT: older than 60 min, the site reads unknown)" if lag > MAX_LAG else ""}', flush=True)
        return 'put'


# --- the run ----------------------------------------------------------------------------------------------------------
def guarded(sender, why, fn, *args, **kwargs):
    """fn may write the store; if it raises, its writes may have landed unseen: the next put is a seed."""
    try:
        return fn(*args, **kwargs)
    except BaseException:
        if sender:
            sender.uncertain(why)
        raise


def run(root, repo, minutes, main, read=github, db=store, sender=None, clock=utc_now,
        monotonic=time.monotonic, sleep=time.sleep, budget=None):
    budget = budget or LedgerBudget()
    sleep = paused_sleep(sleep)   # sweep speed: no psql session is held open through a wait
    pager, light, answers = Pager(sleep=sleep), Pager(LIGHT_START, sleep, LIGHT_MIN, LIGHT_MAX), []
    end = monotonic() + minutes * 60
    # r15 review (P2, c): every GitHub request start, by wall clock; r17: no back-off sleep past the run's end
    read = spaced(read, Spacing(monotonic, sleep, end=end))
    if sender and sender.monotonic is None:
        sender.monotonic = monotonic
    if sender and sender.contains is None:   # r10: the sender's ancestry reads share this run's budget and pauses
        sender.contains = lambda a, d: contains(read, repo, root, budget, a, d)
    if sender and sender.anchor is None:     # r12 (P1-3): the first verified site main must contain this run's main
        sender.anchor = main
    with (Path(root) / 'pr-ingest.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return ['busy']
        try:
            usable = db(NEEDS_040).strip() == 't' and db(REVISION_040).strip() == 't'
        except READ_ERRORS:
            usable = None
        if not usable:
            print('ALERT PR ledger: migration 040 (r16, revision 10) is not applied or not granted, or the store is '
                  'unreadable: nothing runs', flush=True)
            if sender:   # r10 (P1-2): the site must not stay readable on a store this run cannot vouch for
                # r15 review (P2, a): reserved too when the pace columns exist (never refused; without them, or the
                # store unreadable, the invalidate goes out anyway: Pace.site, urgent)
                if sender.reserve is None:
                    sender.reserve = Pace(db, budget).site
                answers.append(sender.send(db, doubt='no-040' if usable is False else 'store-unreadable'))
            return answers + ['no-040' if usable is False else 'read-errors'] + unacked(sender)
        # sweep speed (review): every GitHub request and every site exchange from here on is reserved in the store's
        # hourly caps before it is made
        pace = Pace(db, budget)
        if hasattr(budget, 'pace'):
            budget.pace = pace
        if sender:
            sender.reserve = pace.site
            # r15: the main-tip descent fence (fail closed): this run's main must descend from the last one a run
            # verified (pr_ingest_ledger.main_tip), else main was rewound (docs section 8): invalidate, exit 6
            # r18c: a main behind (or off) the tip is checked against GitHub's live main first (a re-run's stale
            # GITHUB_SHA); the run then goes on from the live main (its anchor too)
            followed = []
            sender.begin_cycle()
            try:
                why = main_tip(db, main, sender.contains, live=lambda: live_main(read, repo, root, budget),
                               follow=followed.append)
            except Deadline:   # r18c: before any site write: the run ends, nothing invalidated (quiet_deadline)
                why = 'deadline'
            except ingest.Throttled:
                why = 'throttled'
            except ingest.OverBudget:
                why = 'budget'
            except READ_ERRORS as error:
                print(f'PR ledger: main tip not verified ({type(error).__name__})', flush=True)
                why = 'main-unverified'
            if followed:
                if sender.anchor == main:
                    sender.anchor = followed[-1]
                main = followed[-1]
            if why == 'deadline' and sender.quiet_deadline():
                return answers + ['deadline'] + unacked(sender)
            if why:
                if why == 'main-rewound':
                    print(f'ALERT PR ledger: this run\'s main {main} does not descend from the last main tip a run '
                          'verified (rewound?): the ledger stops until the incident procedure (docs section 8)',
                          flush=True)
                if why == 'rewind-hold':
                    print('ALERT PR ledger: a rewind of main is not resolved (pr_ingest_ledger.rewind_hold): nothing '
                          'runs until the rewind\'s holds are imported (docs section 8, step 3)', flush=True)
                answers.append(sender.send(db, doubt=why))
                return answers + [{'main-unverified': 'read-errors'}.get(why, why)] + unacked(sender)
        try:
            return run_cycles(root, repo, main, read, db, sender, clock, monotonic, sleep, budget, pager, light,
                              answers, end) + unacked(sender)
        except BaseException:   # r10 (P1-2): an error, a signal (SIGTERM is SystemExit): unknown, then out
            if sender:
                try:
                    sender.send(db, doubt='run-aborted')
                except Exception:   # pylint: disable=broad-except
                    pass
            raise


def main_tip(db, main, contains, live=None, follow=None):
    """r15: None when `main` (this run's own main) is the store's last verified main tip or descends from it (GitHub
    ancestry, contains), and is then recorded as the tip; 'main-rewound' when it does not (the tip is kept). A read
    error raises (the run invalidates and stops).
    r16 (the rewind import as a precondition the sender checks): 'rewind-hold' while pr_ingest_ledger.rewind_hold is
    set (no GitHub read). A main that does not descend from the tip and that the tip does not descend from either
    (diverged: a rewind) sets the hold, which 040's reset keeps and only the import of docs section 8 clears; a main
    the tip descends from (an old job's checkout, behind) stops only this run. r18 (Neon P2): behind sets the hold
    too (a force-push to an ancestor looks the same); only the operator clears it.
    r18c (site owner's r18b review, P2): a "Re-run failed jobs" keeps the old run's GITHUB_SHA, so r18 set a hold
    only an operator clears on a main that was never rewound. Before the hold, GitHub's LIVE main (live(): one REST
    read through the run's budget, pace and deadline) is read: equal to the tip or descending from it, the run's main
    was a stale GITHUB_SHA (logged), and the run goes on from the live main (follow(live main); recorded as the tip
    when it moved). Only a live main that is not the tip and does not descend from it (truly rewound) sets the hold.
    A live read that fails (no reader, an error, a rate limit, the budget, the deadline, an answer that is not a
    commit id), or an ancestry read about it that fails, sets the hold as r18 did (fail safe), logged with why."""
    got = json.loads(db(MAIN_TIP_SQL))
    tip = got.get('tip')
    if got.get('hold'):
        return 'rewind-hold'
    if tip == main:
        return None
    if tip is not None and not contains(tip, main):
        # r18 (Neon P2): a main BEHIND the tip sets the hold too (a pure force-push to an ancestor is a rewind that
        # ancestry cannot tell from an old checkout: fail toward unknown; the operator clears the hold, docs section
        # 8). r18c: unless GitHub's live main still is the tip or descends from it (a re-run's stale GITHUB_SHA)
        try:
            if live is None:
                raise RuntimeError('no live main reader')
            now = live()
            stale = now == tip or now != main and contains(tip, now)   # (main itself: already read, no)
        except Exception as error:   # pylint: disable=broad-except  (fail safe: the hold, as r18)
            print(f'ALERT PR ledger: this run\'s main {main} does not descend from the main tip {tip}, and GitHub\'s '
                  f'live main could not be read ({type(error).__name__}: {error}): the rewind hold is set (fail safe)',
                  flush=True)
            stale, now = False, None
        if not stale:
            if now is not None:
                print(f'ALERT PR ledger: GitHub\'s live main {now} does not descend from the main tip {tip} either: '
                      'main was rewound, the rewind hold is set', flush=True)
            if db(SET_HOLD_SQL).strip() != 't':
                raise RuntimeError('rewind hold not set')
            return 'main-rewound'
        print(f'PR ledger: stale GITHUB_SHA (re-run?): this run\'s main {main} does not descend from the main tip '
              f'{tip}, GitHub\'s live main {now} does: the run goes on from the live main, no hold', flush=True)
        if follow is not None:
            follow(now)
        main = now
        if main == tip:
            return None
    if db(SET_TIP_SQL.format(main=literal(main), tip='NULL' if tip is None else literal(tip))).strip() != 't':
        raise RuntimeError('main tip moved')
    return None


def paused_sleep(sleep):
    """sleep, after closing the cycle's psql session (writer_admission.release): a wait (a retry, a catch-up pass
    pause, the pace, the pause between cycles) never holds a connection the server or a network path may drop."""
    def pause(seconds):
        release()
        sleep(seconds)
    return pause


def bootstrap_pending(db, state=None):
    """r13 (P1-1): a sweep from from_sweep on has completed and the bootstrap catch-up has not committed yet."""
    state = state or ledger_state(db)
    return bool(state.get('complete_sweep')) and int(state.get('caught_up_sweep') or 0) < max(
        1, int(state.get('from_sweep') or 1))


def sweep_rest(state, now):
    """Seconds before the next sweep may begin (review: the cadence is anchored to a sweep's START): SWEEP_EVERY from
    the first page of the last complete sweep (pr_ingest_ledger.sweep_listed_at, so across runs too). 0 while a sweep
    is in flight, or when none has completed from from_sweep on (the bootstrap: BOOTSTRAP_PAGE_EVERY paces it)."""
    if (state.get('scan_started') or not state.get('complete_sweep') or not state.get('sweep_listed_at')
            or state.get('sweep_of') != state.get('complete_sweep')):
        return 0.0
    began = ingest.timestamp(state['sweep_listed_at'])
    return max(0.0, SWEEP_EVERY - (now - began).total_seconds())


def page_rest(state, now):
    """r15 review (P2, d): seconds before the next sweep page may start: pr_ingest_ledger.pace_page_at (written before
    each page, so a restarted run or another runner keeps the spacing) - now, at most PAGE_EVERY (a clock ahead
    elsewhere never stops the listing for longer)."""
    at = state.get('pace_page_at') if state else None
    if not at:
        return 0.0
    return max(0.0, min(float(PAGE_EVERY), (ingest.timestamp(at) - now).total_seconds()))


def unacked(sender):
    """r11 (P1-E): ['unacked'] (exit 7) when the run ends owing the site an acknowledged invalidate."""
    if sender and sender.owed:
        print(f'ALERT PR ledger: the invalidate ({sender.owed}) was not acknowledged: the site may read the last seed '
              'until it ages out', flush=True)
        return ['unacked']
    if sender and sender.reseed_owed:   # r18d: a failed reseed is paid only by an acknowledged seed
        print('ALERT PR ledger: the seed the site asked for (409 seed_required) was never acknowledged: the site reads '
              'unknown', flush=True)
        return ['unacked']
    return []


def run_cycles(root, repo, main, read, db, sender, clock, monotonic, sleep, budget, pager, light, answers, end):
    """run()'s cycles, under its lock: the invalidate a store that cannot be published owes (first), catch-up and
    vanished reads, one sweep page, the put."""

    def catch_up_and_read():
        """The catch-up, then the vanished PRs. True when the catch-up proved its claim, False when it proved nothing
        (a failed step), None in a bootstrap: no complete sweep yet, so nothing to catch up and nothing to prove (not a
        failure: the store is not publishable anyway, and gate() invalidated the site before this cycle read
        anything)."""
        got = guarded(sender, 'catch-up not acknowledged', catch_up, root, repo, budget, read, db, light, main,
                      clock, sleep=sleep, owner=sender)
        answers.append('catch-up' if got else 'catch-up-none')
        bootstrap = got is None and not swept(ledger_state(db))
        if got and sender:
            sender.dirty.update(got[1])
        read_prs = guarded(sender, 'vanished-PR records not acknowledged', read_vanished, root, repo, budget,
                           read, db, main, clock, sleep, owner=sender)
        if sender:
            sender.dirty.update(read_prs)
        if bootstrap:
            return None
        return got is not None

    def gate():
        """review (P1-3, P1-4): FIRST in every cycle, before any GitHub request and any wait: a store that cannot be
        published for want of a complete sweep or of the catch-up after it (a bootstrap; also a run resumed at
        complete_sweep 1, caught_up_sweep 0, before its whole first catch-up), or an invalidate this run still owes,
        posts its invalidate (r14: its own, needing a new epoch). (the store's reason or None, acknowledged): until the
        site acknowledges it, the cycle reads nothing (it pauses and retries, as r10 did; owed: exit 7). A store
        hidden-only is send()'s (its probe and main binding may retire what hides it).
        r15 review (P2, e): the outcome is 'acked' (go on), 'held' (no answer, busy: pause and retry) or 'stop'. r18
        (review P1-1): a 404 (any body) is busy: held, owed, nothing read (r15-r17 opened the gate on the receiver's
        accept_shadow_disabled 404 while its old seed was kept). r18 (review P1-3): a rewind hold set since this run
        started (another run's, read in the store view) invalidates and stops the run (exit 6).
        A refusal (the receiver answered 400/401/403/413 or off the contract: SiteRefused) can never be acknowledged
        in this run: the invalidate stays owed (ALERT), nothing more is read, the run ends (exit 7).
        r16 (r15 review P2): also a refusal anywhere else (a probe or a chunk answered 401, say): r15's gate opened
        on a stopped sender and the next cycles read GitHub while the old seed could still be readable."""
        if sender and sender.stopped == 'refused':
            return None, 'stop'
        if not sender or sender.stopped:
            return None, 'acked'
        view = store_view(db)
        why = unpublishable(view)
        if why == 'rewind-hold':
            print('ALERT PR ledger: a rewind of main is not resolved (pr_ingest_ledger.rewind_hold, set since this run '
                  'began): nothing more is read or published (docs section 8)', flush=True)
            answers.append(sender.invalidate(why))
            answers.append('rewind-hold')
            return why, 'stop'
        why = why if why in BOOTSTRAP else None
        if not (why or sender.owed):
            return None, 'acked'
        reason = why or sender.owed
        got = sender.invalidate(reason, view=view if reason == why else None)
        answers.append(got)
        if got == reason:
            return why, 'acked'
        if got == 'refused':
            return why, 'stop'
        return why, 'held'

    next_catch, next_page, failures, listing = 0.0, 0.0, 0, True
    try:
        while monotonic() < end:
            full, doubt, wait, held, gated, changed, stepped = False, None, False, False, None, False, False
            quiet_end = False   # r18c: a deadline before any site write this cycle: the run ends, no invalidate
            if sender:
                sender.begin_cycle()
            # one psql session a cycle (writer_admission.persistent, for the default store): a cycle made ~5 psql
            # connections (TLS and authentication each); the session is closed before any wait (paused_sleep) and
            # not reused after SESSION_IDLE unused
            with persistent(idle=SESSION_IDLE):
                if listing:
                    try:
                        ingest.paused(root)
                        gated, status = gate()
                        held = status != 'acked'
                        if status == 'stop':   # r15 review (P2, e): a refused invalidate: owed (exit 7), nothing read
                            if gated != 'rewind-hold':   # r18: or a rewind hold (exit 6, 7 when owed)
                                print('ALERT PR ledger: the site refused the sender: the listing stops (exit 7)',
                                      flush=True)
                            listing = False
                        elif held:
                            pass   # nothing is read while the site may still read an older seed: pause, retry
                        elif monotonic() >= next_catch:
                            started = monotonic()   # review: the cadence is anchored to each catch-up's START
                            got = catch_up_and_read()
                            stepped = True
                            if got:
                                next_catch, changed = started + CATCHUP_EVERY, True
                            elif got is None:   # a bootstrap: not a failed step, the sweep page goes on below
                                next_catch = started + CATCHUP_RETRY
                            else:
                                doubt, next_catch = 'catch-up-unproven', started + CATCHUP_RETRY
                        # r10 (P2): one sweep page a cycle, each followed by the put (publication never waits for
                        # the next catch-up behind a long sweep). r13 (P1-1): none between the first complete sweep
                        # and the bootstrap catch-up (040 refuses it too): its floor and the coverage start stay that
                        # sweep's own bound, never a later page's (which lists no PR closed in between)
                        due = not held and not doubt and monotonic() < min(end, next_catch)
                        state = ledger_state(db) if due else None
                        if due and bootstrap_pending(db, state):
                            answers.append('bootstrap-wait')
                            wait = True
                        elif due and sweep_rest(state, certified_now(db, clock)) > 0:
                            # review: a new sweep begins SWEEP_EVERY after the last one BEGAN (not after it ended):
                            # a faster sweep never makes sweeps, and so requests, more frequent
                            answers.append('sweep-rest')
                            wait = True
                        elif due:
                            # r15 review (P1, d): EVERY page (the steady state too, r14 spaced the bootstrap's only)
                            # starts PAGE_EVERY after the previous one's start, also the previous run's: its slot is
                            # in the store (pace_page_at), claimed before the page's first request
                            now = certified_now(db, clock)
                            rest = page_rest(state, now)
                            if rest > 0:
                                sleep(rest)
                                now = now + timedelta(seconds=rest)
                            # r18 (review P2): the slot is claimed atomically; another runner holding it: no page
                            if db(page_sql()).strip() != 't':
                                answers.append('page-slot-taken')
                                next_page = monotonic() + PAGE_EVERY
                            else:
                                started = monotonic()
                                answer, prs = guarded(sender, 'sweep page not acknowledged', sweep_page, root, repo,
                                                      budget, read, db, pager, main, clock, owner=sender)
                                answers.append(answer)
                                stepped = True
                                next_page = started + PAGE_EVERY
                                if sender:
                                    sender.dirty.update(prs)
                                if answer == 'complete':
                                    full, changed, wait = True, True, True
                                    # the seed after a complete sweep waits for a catch-up begun after it (r9, P1-2:
                                    # required to succeed, and persisted as caught_up_sweep)
                                    started = monotonic()
                                    if catch_up_and_read():
                                        next_catch = started + CATCHUP_EVERY
                                    else:
                                        doubt, next_catch = 'catch-up-unproven', started + CATCHUP_RETRY
                        if stepped:   # a cycle that read nothing (held, resting) proves nothing either
                            failures = 0
                    except ingest.OverBudget as error:
                        print(f'PR ledger: listing stops ({error})', flush=True)
                        answers.append('budget')
                        listing, doubt = False, 'budget'
                    except Deadline as error:   # r18 (review P2): no GitHub request past the deadline
                        print(f'PR ledger: listing stops ({error})', flush=True)
                        answers.append('deadline')
                        listing = False
                        # r18c (site owner's r18b review, P2): the doubt only when this cycle wrote to the site (or
                        # owes an invalidate); otherwise the run ends as at its time limit (Sender.quiet_deadline)
                        if sender and sender.quiet_deadline():
                            quiet_end = True
                        else:
                            doubt = 'deadline'
                    except ingest.Throttled:
                        print('PR ledger: stopped (rate limited, refused or paused)', flush=True)
                        answers.append('throttled')
                        listing, doubt = False, 'throttled'
                    except READ_ERRORS as error:
                        failures += 1
                        print(f'PR ledger: step failed ({type(error).__name__})', flush=True)
                        answers.append('failed')
                        doubt = 'step-failed'
                        if failures >= 5:
                            print('ALERT PR ledger: 5 failed cycles in a row: the run stops', flush=True)
                            answers.append('read-errors')
                            listing = False
                # r9 (P1-4): a failed step, or a store that cannot be published, invalidates the site's copy. A
                # cycle whose gate() just posted the invalidate (acknowledged or not) and changed nothing the store
                # can publish (no complete sweep, no catch-up proven, no failed step) sends nothing more
                if sender and not quiet_end and (doubt or not (held or gated and not changed)):
                    answers.append(sender.send(db, full, doubt))
                    if answers[-1] in ('throttled', 'budget', 'deadline', 'main-rewound', 'rewind-hold'):
                        break   # r11 (P2): GitHub limited the main binding: stop; r15: a rewound site main stops the
                        # run (exit 6); r18: so does a rewind hold another run set (read in the put's snapshot)
            if sender and sender.stopped == 'site-cap':   # the hour's site exchanges are spent: stop (exit 4/7)
                answers.append('budget')
                break
            if not listing:
                break
            # r15 (review P2): a cycle that ended on a persistent store doubt (hidden, a claim before the coverage
            # start) pauses like a failed one: the next cycle (a sweep page, its probe) is 15-30 s later, never one a
            # page with no sleep
            # r18 (review P1-2): and the site main doubts, which now post every cycle (LASTING)
            lasting = bool(sender and not gated and answers and answers[-1] in LASTING)
            # every wait comes after the cycle's invalidate (gate(), send()): pacing never delays one
            if held or doubt or lasting:
                sleep(retry_delay())   # no tight retry after a failed cycle or an unacknowledged invalidate
            elif monotonic() < next_page:
                sleep(max(0.0, min(next_page, end) - monotonic()))   # the page spacing (PAGE_EVERY)
            elif wait and monotonic() < next_catch:
                sleep(max(0.0, min(next_catch, end) - monotonic()))   # a new sweep waits for the next cycle
    finally:
        if budget.reset_at:
            try:
                (Path(root) / RESET_FILE).write_text(f'{budget.reset_at}\n')
            except OSError:
                pass
        try:
            ingest.alert(db)
        except Exception:   # pylint: disable=broad-except
            print('ALERT PR ledger: coverage lag unknown (store unreadable)', flush=True)
    return answers


def shutdown_off(db=store, sender=None):
    """The workflow's off mode (r11, P1-E): the site invalidated, acknowledged. r15 review (P2, a): its probe and
    invalidate are reserved in the store's hourly site count too (urgent: up to URGENT_SITE_CAP, r17; pr-ingest.yml
    r17 gives this step the writer store, r16's had none and so never reserved; a store without 040 or
    unreadable does not stop them)."""
    sender = sender or Sender()
    if sender.reserve is None:
        sender.reserve = Pace(db).site
    return sender.shutdown('ledger-off')


def exit_code(answers):
    # r12 (P1-7): an unacknowledged invalidate first: the site may still read the last seed, whatever else happened
    for name in ('unacked', 'throttled', 'budget', 'read-errors', 'no-040', 'main-rewound', 'rewind-hold'):
        if name in answers:
            return EXIT[name]
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('repository')
    parser.add_argument('--minutes', type=int, default=45)
    parser.add_argument('--main', default='')
    parser.add_argument('--no-put', action='store_true')
    args = parser.parse_args()
    if not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', args.repository) or not 1 <= args.minutes <= 340:
        parser.error('invalid repository or minutes')
    current = ingest.mode(args.root)
    if current != 'shadow':
        print(f"PR ledger: {current}: nothing runs (shadow records and puts)")
        # r11 (P1-E): a stop (and the step before a 040 reset) leaves the site reading unknown, acknowledged
        if not args.no_put and not shutdown_off():
            print('ALERT PR ledger: the site did not acknowledge the invalidate: it may read the last seed until it '
                  'ages out', flush=True)
            return EXIT['unacked']
        return 2 if current == 'use' else 0
    head = args.main or subprocess.run(['git', '-C', str(args.root / 'base'), 'rev-parse', 'HEAD'],
                                       capture_output=True, text=True, timeout=30).stdout.strip()
    if not OID.fullmatch(head):
        parser.error('main: 40 hex')
    # r10 (P1-2): a cancelled or timed-out job (SIGTERM) leaves through run()'s abort path: the site is invalidated
    signal.signal(signal.SIGTERM, lambda signum, frame: sys.exit(143))
    try:
        (args.root / RESET_FILE).unlink(missing_ok=True)
        answers = run(args.root, args.repository, args.minutes, head, sender=None if args.no_put else Sender())
    except Exception as error:   # pylint: disable=broad-except
        print(f'PR ledger: stopped ({type(error).__name__})', file=sys.stderr)
        return 1
    print(f'PR ledger: {len(answers)} steps: ' + ' '.join(answers[-20:]), flush=True)
    return exit_code(answers)   # 7 unacked (first), 3 limited, 4 budget, 5 read errors, 6 no 040 or main rewound


if __name__ == '__main__':
    sys.exit(main())
