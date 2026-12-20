-- 040: PR ledger holds, sweep margin, filing times and the r16 rescan (pr-ingest r16). 20 Dec 2026. PENDING REVIEW,
-- NOT APPLIED. Revision 10. Needs 039 (applied live; 039 itself is not edited). Idempotent; also upgrades a database
-- that has r7's to r15's 040 (revision 1 to 9), which then gets the same reset as 039 alone.
-- r16: pr_ingest_ledger.rewind_hold (the r15 review: the rewind import of docs section 8 is a precondition the sender
--    checks). tools/pr_ledger.py sets it when a run's main has diverged from main_tip (a rewind); while it is set every
--    run invalidates the site and exits 6 before reading anything. The reset below KEEPS it (the incident procedure
--    resets the store, then imports the holds, and only the import's final statement clears it). A store write (the
--    ledger row trigger bumps store_gen). The reset below (first application of revision 10) restarts the coverage.
-- r15: store_gen moves once per TRANSACTION (review P2: r14's statement triggers updated the one ledger row once per
--    statement, thousands of times per chunk inside PL/pgSQL loops) and on every write that changes what a put
--    publishes (review P1-2: r14 had no bump for the ledger's and the state's own columns: coverage_from moved by
--    hand went out as a delta keeping the old coverage start). The statement triggers (now on pr_ingest_state too)
--    bump only on a transaction's first write (a transaction-local marker, oma.store_gen_xact = its txid); the row
--    trigger pr_ingest_ledger_gen (BEFORE UPDATE on pr_ingest_ledger) bumps on any change of a column other than
--    store_gen and the pace_* reservations, and turns a second explicit bump in the same transaction into none. A
--    reader that sees a transaction's writes sees its bump (the same commit). pr_ingest_ledger.main_tip: the last main
--    tip a run of tools/pr_ledger.py verified (every later run's main must descend from it, else it stops: exit 6);
--    the reset clears it. The reset below (first application of revision 9) restarts the coverage again.
-- r14: pr_ingest_ledger.store_gen (review P1-2), a store generation that every write moves: tools/pr_ledger.py
--    RECORD_SQL and BIND_SQL and pr_ingest_page bump it, and a statement trigger on pr_ingest_pr, pr_ingest_path,
--    pr_ingest_file and pr_ingest_gone bumps it for any other write (an operator's release included). The sender puts
--    a delta only on the generation its own last write left (else a seed: another sender's committed rows are never
--    missing from a delta). A PR recorded closed (or released) and read again open or merged is filed at
--    greatest(createdAt, floor) (review P1-1: the previous certified claim + 1 ms; r13 used that read's listed_at -
--    120 s, after receipts made while the PR was already reopened). The reset below (first application of revision 8)
--    restarts the coverage again.
-- Sweep speed (on revision 8, no revision bump and no reset of its own): pr_ingest_ledger.pace_hour, pace_github and
--    pace_site, the hour's request reservations of every ledger runner together (tools/pr_ledger.py RESERVE_SQL: one
--    atomic UPDATE before each GitHub request or site exchange, refused past 1,500 / 3,000 an hour). Additive columns
--    (add column if not exists), no trigger: a reservation never moves store_gen. The rollback drops them with the
--    table. On revision 9 (sweep speed r15, still no revision bump and no reset): pace_page_at, the earliest start of
--    the next sweep page (tools/pr_ledger.py PAGE_SQL, written before each page: kept across runs and restarts), also
--    a pace column (pr_ingest_ledger_gen ignores it); RESERVE_SQL takes the row lock before it reads the clock, and a
--    reservation's hour never moves back (greatest(the clock's hour, pace_hour)).
-- r13: pr_ingest_page refuses a ledger page (one with listed_at) after the first complete sweep from from_sweep and
--    before the bootstrap catch-up committed (caught_up_sweep < from_sweep) (P1-1): such a page raised through_at,
--    the bootstrap catch-up's floor and the coverage start, past PRs closed in between that no sweep page lists. The
--    reset (first application of revision 7) restarted the coverage again: an r12 store may hold that floor.
-- r13 policy: a CLOSED PR holds nothing (tools/pr_ledger.py LIVE_SQL); a PR recorded closed (pr_ingest_gone state
--    CLOSED, or released, at its observed_at) and listed open again is filed anew, never at its old filings (r14: at
--    greatest(createdAt, floor), as a PR never seen).
-- r12: pr_ingest_ledger.coverage_from (P1-3): the floor of the first catch-up after the reset (tools/pr_ledger.py
--    RECORD_SQL sets it once, with the first caught_up_through): every PR open into main at or after it was listed by
--    a sweep or by that catch-up, a PR closed or merged before it never was. Every seed carries it (contract 11
--    from_at): the site reads a receipt before it as unknown. The ledger's claim is caught_up_through (P1-1, the
--    sender's STORE_VIEW), never through_at, which a page of the next sweep raises past PRs it cannot list. The
--    reset below (first application of revision 6) restarts the coverage: r11's seeds claimed what they never read.
-- r11: the filing floor (P1-A) is pr_ingest_ledger.caught_up_through + 1 ms: the last claim a committed catch-up
--    certified (tools/pr_ledger.py RECORD_SQL raises it with caught_up_sweep), NULL until the first one. r10 used the
--    store's watermark, which a complete sweep raises before any catch-up certified it: the first seed filed every
--    PR the catch-up found (merged, closed) at that bound + 1 ms instead of its createdAt. The reset below (first
--    application of revision 5) clears r10's filings.
-- r10 (kept): (a) certified time (P1-3): a ledger page carries listed_at = min(runner clock, this database's clock), and a
--    ledger sweep's tail is least(scan_started, the sweep's first page listed_at) - 120 s (pr_ingest_ledger.sweep_of /
--    sweep_listed_at); a ledger page of a sweep whose first page carried no listed_at raises no watermark;
--    (b) the filing floor never vanishes and a tie counts as later (P1-4; r11: caught_up_through); (c) a PR an
--    operator released and
--    that is listed again (reopened) is filed anew from the floor (P1-7); (d) pr_ingest_gone.retired_at /
--    retired_main: a merged PR whose merge commit the site's usable main contains (tools/pr_ledger.py, P1-9);
--    pr_ingest_ledger.verified_main: the site main every later one must contain (P1-8); (e) MERGED needs merge_oid.
-- Switch .github/pr-ingest to off and let a running pr-ingest.yml end before applying (the lock below also waits for
-- a writer in flight, in the writers' own order, so it cannot deadlock with one: r9, P2). r11 (P1-E): the first run
-- after the switch (mode off) must end green: tools/pr_ledger.py then has the site's acknowledged invalidate (the
-- site reads unknown); exit 7 means it did not, and the old seed stays readable until it ages out (60 min).
--
-- 1. pr_ingest_gone: the state of a PR that is not open into main (closed, merged, open into another branch), read by
--    number together with its file list (one transaction), tied to the PR's observed_at at that moment. r9: nothing
--    is released on a state. OPEN holds (a retarget is always possible); CLOSED held until r13 (r13 policy: it
--    holds nothing, and a reopen is filed anew); MERGED holds, recorded
--    at its merge commit with the blob of each path there (its final blobs, read after the merge): the SITE frees a
--    path held only by merged PRs once its usable main has that blob (docs/pr-ledger-put.md). released_at is set by
--    an operator only (docs/pr-ledger-put.md section 8). retired_at / retired_main (r10): set by tools/pr_ledger.py
--    when the site's usable main contains the merge commit; a retired PR holds nothing (it can land nothing more).
--    A row is valid only while observed_at equals the PR's own.
--    A PR the last complete sweep did not list and that has no row at its observed_at is unread: the ledger is not
--    published (tools/pr_ledger.py invalidates the site) until it is read.
-- 2. pr_ingest_pr.listed_at: when the ledger's listing (or by-number read) that recorded the PR's current files was
--    requested (NULL from the merger's blob mode). pr_ingest_path.absent_at: a complete list of the PR did not show
--    the path (set by the ledger's complete lists only); a path that comes back is filed anew.
--    Filing time of a path (r9 P1-7, r10 P1-7, r11 P1-A): the floor is pr_ingest_ledger.caught_up_through + 1 ms
--    (only rises; NULL, no floor, until the first catch-up commits). A new PR: greatest(createdAt, floor) for every
--    path (a PR not open into main at a certified claim began after it: a retarget or reopen). r14: a PR recorded
--    closed (or released) and listed again: the same, greatest(createdAt, floor), for every path (never its old
--    filings). A path new to a PR whose previous observation was a
--    complete list, or back after one: greatest(createdAt, that listing - 120 s, floor). Otherwise (a PR-level reason,
--    no head, blob mode): createdAt. Never later than the push, always later than a time the ledger already claimed.
-- 3. pr_ingest_ledger (one row): from_sweep, the first sweep the ledger may build on; caught_up_sweep, the last
--    complete sweep a catch-up begun after it has certified (r9, P1-2: nothing is put after a complete sweep until
--    then); caught_up_through (r11), the filing floor and (r12) the claim; coverage_from (r12); store_gen (r14);
--    revision (10); main_tip (r15); rewind_hold (r16). Applying this file to a database whose row is missing or older (039 alone, r7-r15's 040)
--    invalidates everything
--    recorded before: the sweep in flight is abandoned (cursor, scan_started and
--    last_created cleared: a pre-migration sweep cannot complete into the watermark), from_sweep = the next sweep,
--    through_at is cleared (039's readers read unknown until that sweep completes), every filing_at is reset to its
--    PR's createdAt after being copied to pr_ingest_path_040_backup (the rollback restores it), listed_at and
--    absent_at are cleared, pr_ingest_gone is emptied (every vanished PR is read again).
-- 4. pr_ingest_page: 039's except (a) the complete-sweep tail: through_at = date_trunc('second', scan_started) -
--    120 s (039: 5 s), the catch-up's MARGIN; (b) listed_at, the filing rule and absent_at of 2. The merger's blob
--    mode calls the same function; it sends no listed_at (filing = createdAt, no absent marks).
-- Grants: none to PUBLIC. Re-run the grant block of docs/durable-publisher.md (the ledger's role needs SELECT, INSERT,
-- UPDATE on pr_ingest_gone and pr_ingest_ledger; tools/pr_ledger.py exits 6 without them).
-- Rollback: 040_pr_ledger_holds_rollback.sql (restores 039's pr_ingest_page and the backed-up filing times).
begin;
do $$
begin
    if to_regprocedure('merger_handoff.pr_ingest_page(jsonb)') is null then raise exception '040 needs 039'; end if;
end $$;
-- r9 (P2): every lock first, in the writers' order (pr_ingest_page and tools/pr_ledger.py lock the state row, then
-- write pr / path / file): a writer in flight finishes first, and none can hold a later table while waiting for ours
lock table merger_handoff.pr_ingest_state, merger_handoff.pr_ingest_pr, merger_handoff.pr_ingest_path,
    merger_handoff.pr_ingest_file in access exclusive mode;
do $$
begin
    if to_regclass('merger_handoff.pr_ingest_ledger') is not null then
        lock table merger_handoff.pr_ingest_ledger in access exclusive mode;
    end if;
    if to_regclass('merger_handoff.pr_ingest_gone') is not null then
        lock table merger_handoff.pr_ingest_gone in access exclusive mode;
    end if;
end $$;

create table if not exists merger_handoff.pr_ingest_gone (
    pr integer primary key references merger_handoff.pr_ingest_pr(pr),
    observed_at timestamptz not null,        -- pr_ingest_pr.observed_at when the state was read
    state text not null check (state in ('OPEN', 'CLOSED', 'MERGED', 'UNKNOWN')),   -- r9 writes no UNKNOWN
    merged_at timestamptz,
    merge_oid merger_handoff.oid,
    checked_at timestamptz not null,         -- when the state was read (the ledger's clock)
    released_at timestamptz,                 -- an operator's release only (r9); null: the PR's paths stay held
    retired_at timestamptz,                  -- r10: MERGED and its merge commit is in the site's usable main
    retired_main merger_handoff.oid,         -- r10: that main
    retire_checked_at timestamptz,           -- r10: the last ancestry read for it (the reads rotate)
    check (state <> 'MERGED' or merged_at is not null),
    check (released_at is null or state in ('CLOSED', 'MERGED'))
);
alter table merger_handoff.pr_ingest_gone drop column if exists compared_at;   -- r8's ancestry compares are gone
alter table merger_handoff.pr_ingest_gone add column if not exists retired_at timestamptz;
alter table merger_handoff.pr_ingest_gone add column if not exists retired_main merger_handoff.oid;
alter table merger_handoff.pr_ingest_gone add column if not exists retire_checked_at timestamptz;
alter table merger_handoff.pr_ingest_pr add column if not exists listed_at timestamptz;
alter table merger_handoff.pr_ingest_path add column if not exists absent_at timestamptz;

create table if not exists merger_handoff.pr_ingest_ledger (
    singleton boolean primary key default true check (singleton),
    from_sweep bigint not null,              -- tools/pr_ledger.py builds only on complete_sweep >= from_sweep
    applied_at timestamptz not null
);
alter table merger_handoff.pr_ingest_ledger add column if not exists caught_up_sweep bigint not null default 0;
alter table merger_handoff.pr_ingest_ledger add column if not exists revision integer not null default 2;
alter table merger_handoff.pr_ingest_ledger add column if not exists verified_main merger_handoff.oid;
alter table merger_handoff.pr_ingest_ledger add column if not exists sweep_of bigint;
alter table merger_handoff.pr_ingest_ledger add column if not exists sweep_listed_at timestamptz;
alter table merger_handoff.pr_ingest_ledger add column if not exists caught_up_through timestamptz;   -- r11
alter table merger_handoff.pr_ingest_ledger add column if not exists coverage_from timestamptz;       -- r12
alter table merger_handoff.pr_ingest_ledger add column if not exists store_gen bigint not null default 0;   -- r14
alter table merger_handoff.pr_ingest_ledger add column if not exists pace_hour timestamptz;           -- sweep speed
alter table merger_handoff.pr_ingest_ledger add column if not exists pace_github integer not null default 0;
alter table merger_handoff.pr_ingest_ledger add column if not exists pace_site integer not null default 0;
alter table merger_handoff.pr_ingest_ledger add column if not exists pace_page_at timestamptz;   -- sweep speed r15
alter table merger_handoff.pr_ingest_ledger add column if not exists main_tip merger_handoff.oid;     -- r15
alter table merger_handoff.pr_ingest_ledger add column if not exists rewind_hold boolean not null default false;  -- r16
create table if not exists merger_handoff.pr_ingest_path_040_backup (
    pr integer not null,
    path text not null,
    filing_at timestamptz not null,          -- the filing time before 040 first reset it (restored by the rollback)
    primary key (pr, path)
);
do $$
begin
    if not exists (select from merger_handoff.pr_ingest_ledger where revision >= 10) then
        -- first application of revision 10 (039 alone, r7-r15's 040): nothing recorded before may be built on
        -- (r16: rewind_hold is kept: only the import of docs section 8 clears it)
        insert into merger_handoff.pr_ingest_path_040_backup (pr, path, filing_at)
            select pr, path, filing_at from merger_handoff.pr_ingest_path on conflict do nothing;
        update merger_handoff.pr_ingest_state set cursor = null, scan_started = null, last_created = null,
            through_at = null, generation = generation + 1 where singleton;
        insert into merger_handoff.pr_ingest_ledger (singleton, from_sweep, applied_at, caught_up_sweep, revision)
            select true, s.sweep + 1, clock_timestamp(), 0, 10 from merger_handoff.pr_ingest_state s where s.singleton
            on conflict (singleton) do update set from_sweep = excluded.from_sweep, applied_at = excluded.applied_at,
                caught_up_sweep = 0, revision = 10, verified_main = null, sweep_of = null, sweep_listed_at = null,
                caught_up_through = null, coverage_from = null, main_tip = null,
                store_gen = merger_handoff.pr_ingest_ledger.store_gen + 1;
        update merger_handoff.pr_ingest_path a set filing_at = r.created_at, absent_at = null
            from merger_handoff.pr_ingest_pr r
            where r.pr = a.pr and (a.filing_at is distinct from r.created_at or a.absent_at is not null);
        update merger_handoff.pr_ingest_pr set listed_at = null where listed_at is not null;
        delete from merger_handoff.pr_ingest_gone;
    end if;
    -- r10 (P2): a MERGED row names its merge commit
    if not exists (select from pg_constraint where conname = 'pr_ingest_gone_merge_oid'
                   and conrelid = 'merger_handoff.pr_ingest_gone'::regclass) then
        alter table merger_handoff.pr_ingest_gone add constraint pr_ingest_gone_merge_oid
            check (state <> 'MERGED' or merge_oid is not null);
    end if;
end $$;

create or replace function merger_handoff.pr_ingest_page(page jsonb)
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    s pr_ingest_state;
    p jsonb;
    f jsonb;
    old pr_ingest_pr;
    filed timestamptz;
    seen timestamptz := clock_timestamp();
    created timestamptz;
    last_at timestamptz;
    complete boolean;
    tail timestamptz;
    bound timestamptz;
    l pr_ingest_ledger;
    watermark timestamptz;
    known boolean;
    reopened boolean;
    ledger_page boolean := page ? 'listed_at';
begin
    select * into s from pr_ingest_state where singleton for update;
    select * into l from pr_ingest_ledger where singleton for update;
    -- r11 (P1-A): nothing new is filed at or before the last claim a committed catch-up certified (a tie counts as
    -- later; it only rises). NULL until the first catch-up: never a bound no catch-up certified yet (r10 used
    -- through_at, which the complete sweep raises before its catch-up: the first seed's finds were misdated).
    watermark := l.caught_up_through + interval '1 millisecond';
    if s.scan_started is null or s.generation is distinct from (page->>'generation')::bigint
       or s.cursor is distinct from page->>'cursor' then raise exception 'stale intake page'; end if;
    -- r10 (P1-3): a ledger page's listed_at is min(runner, database) clock, never ahead of this database's clock
    if ledger_page and ((page->>'listed_at')::timestamptz is null or (page->>'listed_at')::timestamptz > seen) then
        raise exception 'invalid intake page listed_at';
    end if;
    -- r13 (P1-1): no ledger page between the first complete sweep and the bootstrap catch-up: the catch-up's floor
    -- and the coverage start must stay that sweep's own bound (a later page raised through_at past PRs it cannot list)
    if ledger_page and s.complete_sweep >= greatest(1, l.from_sweep) and l.caught_up_sweep < greatest(1, l.from_sweep)
    then
        raise exception 'no ledger sweep page before the bootstrap catch-up';
    end if;
    if ledger_page and page->>'cursor' is null then   -- a ledger sweep's first page: its certified start
        update pr_ingest_ledger set sweep_of = s.sweep, sweep_listed_at = (page->>'listed_at')::timestamptz
            where singleton;
        l.sweep_of := s.sweep;
        l.sweep_listed_at := (page->>'listed_at')::timestamptz;
    end if;
    complete := (page->>'complete')::boolean;
    if jsonb_typeof(page->'prs') is distinct from 'array' or jsonb_array_length(page->'prs') > 100
       or complete is null or coalesce(page->>'main', '') !~ '^[0-9a-f]{40}$'
       or not complete and (jsonb_array_length(page->'prs') = 0
           or page->>'next_cursor' is null or page->>'next_cursor' = s.cursor) then
        raise exception 'invalid intake page';
    end if;
    last_at := s.last_created;
    for p in select value from jsonb_array_elements(page->'prs') loop
        created := (p->>'created_at')::timestamptz;
        if created is null or created < last_at or (p->>'pr')::integer is null
           or jsonb_typeof(p->'files') is distinct from 'array' or jsonb_typeof(p->'draft') is distinct from 'boolean'
           or p->>'head' is null and p->>'reason' is null then
            raise exception 'invalid or unordered intake PR';
        end if;
        last_at := created;
        -- 040: a path new to a known PR whose previous file list was complete was pushed after that listing
        -- (less the 120 s listing lag) and after the publishable watermark; a new PR's paths: createdAt, not before
        -- the publishable watermark; otherwise the PR's createdAt
        select * into old from pr_ingest_pr where pr = (p->>'pr')::integer;
        known := found;
        -- r10 (P1-7): a PR an operator released, listed open again (reopened): filed anew, every path. r13 (policy):
        -- any PR recorded closed and listed open again (never its old filings). r14 (P1-1): filed as a new PR,
        -- at greatest(createdAt, floor): the reopen came after the last certified claim (a catch-up that read it
        -- open would have recorded it so), so it holds every receipt after that claim, never one the claim covered
        reopened := known and exists (select from pr_ingest_gone g where g.pr = old.pr
                                      and g.observed_at = old.observed_at
                                      and (g.state = 'CLOSED' or g.released_at is not null));
        if reopened or not known then
            filed := greatest(created, watermark);
        elsif old.reason is not null or old.head is null or old.listed_at is null then
            filed := created;
        else
            filed := greatest(created, old.listed_at - interval '120 seconds', watermark);
        end if;
        insert into pr_ingest_pr(pr, created_at, first_seen, observed_at, head, draft, sweep, reason, listed_at)
            values ((p->>'pr')::integer, created, seen, seen, (p->>'head')::oid, (p->>'draft')::boolean,
                    s.sweep, p->>'reason', (p->>'listed_at')::timestamptz)
            on conflict (pr) do update set observed_at = excluded.observed_at, head = excluded.head,
                draft = excluded.draft, sweep = excluded.sweep, reason = excluded.reason,
                listed_at = excluded.listed_at;
        for f in select value from jsonb_array_elements(p->'files') loop
            if p->>'head' is null or coalesce(f->>'path', '') = ''
               or f->>'reason' is null and (f->>'blob' is null or f->>'mode' is null) then
                raise exception 'invalid intake file';
            end if;
            insert into pr_ingest_path(pr, path, first_seen, filing_at)
                values ((p->>'pr')::integer, f->>'path', seen, filed)
                on conflict (pr, path) do update set filing_at = excluded.filing_at,
                    first_seen = excluded.first_seen, absent_at = null
                where pr_ingest_path.absent_at is not null or reopened;
            insert into pr_ingest_file(pr, head, path, blob, mode, reason, observed_at, main)
                values ((p->>'pr')::integer, (p->>'head')::oid, f->>'path', (f->>'blob')::oid,
                        f->>'mode', f->>'reason', seen, (page->>'main')::oid)
                on conflict (pr, head, path) do update set
                    blob = coalesce(pr_ingest_file.blob, excluded.blob),
                    mode = coalesce(excluded.mode, pr_ingest_file.mode),
                    reason = excluded.reason, observed_at = excluded.observed_at, main = excluded.main;
        end loop;
        -- r9 (P1-7): the ledger's complete list (listed_at, no reason): a path it does not show is absent, and is
        -- filed anew if it comes back
        if p->>'listed_at' is not null and p->>'reason' is null then
            update pr_ingest_path a set absent_at = seen
                where a.pr = (p->>'pr')::integer and a.absent_at is null
                  and a.path not in (select x->>'path' from jsonb_array_elements(p->'files') x);
        end if;
    end loop;
    -- 040: the listing lags writes (and createdAt is whole seconds): 120 s, as the ledger's catch-up (MARGIN).
    tail := date_trunc('second', s.scan_started) - interval '120 seconds';
    -- r10 (P1-3): a ledger sweep's tail is also bounded by its first page's certified listed_at (a fast database
    -- clock cannot claim a time not listed yet); without one (a sweep begun by another writer) no watermark is raised
    if ledger_page then
        if l.sweep_of is distinct from s.sweep or l.sweep_listed_at is null then
            tail := null;
        else
            tail := least(tail, date_trunc('second', l.sweep_listed_at) - interval '120 seconds');
        end if;
    end if;
    if tail is null then
        bound := null;
    elsif complete then
        bound := tail;
    else
        bound := least(last_at - interval '1 microsecond', tail);
    end if;
    -- r14 (P1-2): every page moves the store generation (a sender's delta builds only on its own last write)
    update pr_ingest_ledger set store_gen = store_gen + 1 where singleton;
    update pr_ingest_state set cursor = case when complete then null else page->>'next_cursor' end,
        generation = generation + 1, failures = 0, progress_at = seen,
        scan_started = case when complete then null else s.scan_started end,
        last_created = case when complete then null else last_at end,
        complete_sweep = case when complete then s.sweep else s.complete_sweep end,
        through_at = greatest(s.through_at, bound)
        where singleton;
    return case when complete then 'complete' else 'page' end;
end $$;

-- r14 (review P1-2): any other write to the ledger's tables (an operator's release, a manual fix) moves the store
-- generation too: a sender then seeds instead of a delta that lacks it (statement level, after the write; it locks
-- the ledger row after the written table, so an operator's write may deadlock with a writer in flight: retry it).
-- r15 (review P2): once per transaction. The first write of a transaction bumps; the ledger row's trigger records the
-- bump in a transaction-local marker (oma.store_gen_xact = the transaction's id; a subtransaction rolled back takes
-- the marker and the bump back together), and later writes of the same transaction only compare it. The writes of a
-- transaction become visible in the same commit as its bump, so one bump covers all of them. r15 (review P1-2): on
-- pr_ingest_state too (complete_sweep, through_at and the sweep's cursor change what a put may publish).
create or replace function merger_handoff.pr_ingest_store_gen_bump()
returns trigger language plpgsql set search_path = merger_handoff, pg_catalog as $$
begin
    if to_regclass('merger_handoff.pr_ingest_ledger') is not null   -- never blocks a write without 040's table
       and current_setting('oma.store_gen_xact', true) is distinct from txid_current()::text then
        update pr_ingest_ledger set store_gen = store_gen + 1 where singleton;
    end if;
    return null;
end $$;
-- r15 (review P1-2, P2): the ledger row itself. Any change of a column other than store_gen and the hourly pace
-- reservations (pace_hour, pace_github, pace_site: RESERVE_SQL; pace_page_at: PAGE_SQL; never a store write) is a
-- store write: the transaction's one bump (coverage_from, caught_up_through, caught_up_sweep, verified_main,
-- from_sweep, main_tip, revision, ... set by hand included). An explicit bump (store_gen + 1: RECORD_SQL, BIND_SQL, pr_ingest_page, the
-- statement triggers) is that bump too, once: a second one in the same transaction is kept at the first.
create or replace function merger_handoff.pr_ingest_ledger_gen()
returns trigger language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    pace constant text[] := array['store_gen', 'pace_hour', 'pace_github', 'pace_site', 'pace_page_at'];
begin
    if new.store_gen is not distinct from old.store_gen and (to_jsonb(new) - pace) = (to_jsonb(old) - pace) then
        return new;   -- a pace reservation (or no change): not a store write
    end if;
    if current_setting('oma.store_gen_xact', true) is distinct from txid_current()::text then
        new.store_gen := old.store_gen + 1;
        perform set_config('oma.store_gen_xact', txid_current()::text, true);
    else
        new.store_gen := old.store_gen;   -- this transaction has bumped already
    end if;
    return new;
end $$;
drop trigger if exists pr_ingest_store_gen on merger_handoff.pr_ingest_pr;
drop trigger if exists pr_ingest_store_gen on merger_handoff.pr_ingest_path;
drop trigger if exists pr_ingest_store_gen on merger_handoff.pr_ingest_file;
drop trigger if exists pr_ingest_store_gen on merger_handoff.pr_ingest_gone;
drop trigger if exists pr_ingest_store_gen on merger_handoff.pr_ingest_state;
drop trigger if exists pr_ingest_ledger_gen on merger_handoff.pr_ingest_ledger;
create trigger pr_ingest_store_gen after insert or update or delete or truncate on merger_handoff.pr_ingest_pr
    for each statement execute function merger_handoff.pr_ingest_store_gen_bump();
create trigger pr_ingest_store_gen after insert or update or delete or truncate on merger_handoff.pr_ingest_path
    for each statement execute function merger_handoff.pr_ingest_store_gen_bump();
create trigger pr_ingest_store_gen after insert or update or delete or truncate on merger_handoff.pr_ingest_file
    for each statement execute function merger_handoff.pr_ingest_store_gen_bump();
create trigger pr_ingest_store_gen after insert or update or delete or truncate on merger_handoff.pr_ingest_gone
    for each statement execute function merger_handoff.pr_ingest_store_gen_bump();
create trigger pr_ingest_store_gen after insert or update or delete or truncate on merger_handoff.pr_ingest_state
    for each statement execute function merger_handoff.pr_ingest_store_gen_bump();
create trigger pr_ingest_ledger_gen before update on merger_handoff.pr_ingest_ledger
    for each row execute function merger_handoff.pr_ingest_ledger_gen();

do $$
begin
    if to_regclass('merger_handoff.schema_version') is not null then
        insert into merger_handoff.schema_version (migration, revision) values ('040', 10)
            on conflict (migration) do update
            set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);
    end if;
end $$;
revoke all on merger_handoff.pr_ingest_gone, merger_handoff.pr_ingest_ledger,
    merger_handoff.pr_ingest_path_040_backup from public;
revoke execute on function merger_handoff.pr_ingest_page(jsonb) from public;
revoke execute on function merger_handoff.pr_ingest_store_gen_bump() from public;
revoke execute on function merger_handoff.pr_ingest_ledger_gen() from public;
commit;
