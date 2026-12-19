-- 040: PR ledger holds, sweep margin, filing times and the r9 rescan (pr-ingest r9). 19 Dec 2026. PENDING REVIEW,
-- NOT APPLIED. Revision 3. Needs 039 (applied live; 039 itself is not edited). Idempotent; also upgrades a database
-- that has r7's or r8's 040 (revision 1 or 2), which then gets the same reset as 039 alone.
-- Switch .github/pr-ingest to off and let a running pr-ingest.yml end before applying (the lock below also waits for
-- a writer in flight, in the writers' own order, so it cannot deadlock with one: r9, P2).
--
-- 1. pr_ingest_gone: the state of a PR that is not open into main (closed, merged, open into another branch), read by
--    number together with its file list (one transaction), tied to the PR's observed_at at that moment. r9: nothing
--    is released on a state. CLOSED and OPEN hold (a reopen or retarget is always possible); MERGED holds, recorded
--    at its merge commit with the blob of each path there (its final blobs, read after the merge): the SITE frees a
--    path held only by merged PRs once its usable main has that blob (docs/pr-ledger-put.md). released_at is set by
--    an operator only (docs/pr-ledger-put.md section 8). A row is valid only while observed_at equals the PR's own.
--    A PR the last complete sweep did not list and that has no row at its observed_at is unread: the ledger is not
--    published (tools/pr_ledger.py invalidates the site) until it is read.
-- 2. pr_ingest_pr.listed_at: when the ledger's listing (or by-number read) that recorded the PR's current files was
--    requested (NULL from the merger's blob mode). pr_ingest_path.absent_at: a complete list of the PR did not show
--    the path (set by the ledger's complete lists only); a path that comes back is filed anew.
--    Filing time of a path (r9, P1-7): a new PR: its createdAt, but not before the store's watermark once that is
--    publishable (caught_up_sweep >= complete_sweep >= from_sweep): a PR never listed before the claim began after it
--    (a retarget or reopen). A path new to a PR whose previous observation was a complete list, or back after one:
--    greatest(createdAt, that listing - 120 s, the publishable watermark). Otherwise (a PR-level reason, no head,
--    blob mode): createdAt. Never later than the push, never earlier than a time the ledger already claimed.
-- 3. pr_ingest_ledger (one row): from_sweep, the first sweep the ledger may build on; caught_up_sweep, the last
--    complete sweep a catch-up begun after it has certified (r9, P1-2: nothing is put after a complete sweep until
--    then); revision (3). Applying this file to a database whose row is missing or older (039 alone, r7's or r8's
--    040) invalidates everything recorded before: the sweep in flight is abandoned (cursor, scan_started and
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
    check (state <> 'MERGED' or merged_at is not null),
    check (released_at is null or state in ('CLOSED', 'MERGED'))
);
alter table merger_handoff.pr_ingest_gone drop column if exists compared_at;   -- r8's ancestry compares are gone
alter table merger_handoff.pr_ingest_pr add column if not exists listed_at timestamptz;
alter table merger_handoff.pr_ingest_path add column if not exists absent_at timestamptz;

create table if not exists merger_handoff.pr_ingest_ledger (
    singleton boolean primary key default true check (singleton),
    from_sweep bigint not null,              -- tools/pr_ledger.py builds only on complete_sweep >= from_sweep
    applied_at timestamptz not null
);
alter table merger_handoff.pr_ingest_ledger add column if not exists caught_up_sweep bigint not null default 0;
alter table merger_handoff.pr_ingest_ledger add column if not exists revision integer not null default 2;
create table if not exists merger_handoff.pr_ingest_path_040_backup (
    pr integer not null,
    path text not null,
    filing_at timestamptz not null,          -- the filing time before 040 first reset it (restored by the rollback)
    primary key (pr, path)
);
do $$
begin
    if not exists (select from merger_handoff.pr_ingest_ledger where revision >= 3) then
        -- first application of revision 3 (039 alone, r7's or r8's 040): nothing recorded before may be built on
        insert into merger_handoff.pr_ingest_path_040_backup (pr, path, filing_at)
            select pr, path, filing_at from merger_handoff.pr_ingest_path on conflict do nothing;
        update merger_handoff.pr_ingest_state set cursor = null, scan_started = null, last_created = null,
            through_at = null, generation = generation + 1 where singleton;
        insert into merger_handoff.pr_ingest_ledger (singleton, from_sweep, applied_at, caught_up_sweep, revision)
            select true, s.sweep + 1, clock_timestamp(), 0, 3 from merger_handoff.pr_ingest_state s where s.singleton
            on conflict (singleton) do update set from_sweep = excluded.from_sweep, applied_at = excluded.applied_at,
                caught_up_sweep = 0, revision = 3;
        update merger_handoff.pr_ingest_path a set filing_at = r.created_at, absent_at = null
            from merger_handoff.pr_ingest_pr r
            where r.pr = a.pr and (a.filing_at is distinct from r.created_at or a.absent_at is not null);
        update merger_handoff.pr_ingest_pr set listed_at = null where listed_at is not null;
        delete from merger_handoff.pr_ingest_gone;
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
begin
    select * into s from pr_ingest_state where singleton for update;
    select * into l from pr_ingest_ledger where singleton;
    -- r9 (P1-7): once the store's watermark is publishable, nothing new is filed before it
    if l.from_sweep is not null and s.complete_sweep >= greatest(1, l.from_sweep)
       and l.caught_up_sweep >= s.complete_sweep then
        watermark := s.through_at;
    end if;
    if s.scan_started is null or s.generation is distinct from (page->>'generation')::bigint
       or s.cursor is distinct from page->>'cursor' then raise exception 'stale intake page'; end if;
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
        if not known then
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
                where pr_ingest_path.absent_at is not null;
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
    if complete then
        bound := tail;
    else
        bound := least(last_at - interval '1 microsecond', tail);
    end if;
    update pr_ingest_state set cursor = case when complete then null else page->>'next_cursor' end,
        generation = generation + 1, failures = 0, progress_at = seen,
        scan_started = case when complete then null else s.scan_started end,
        last_created = case when complete then null else last_at end,
        complete_sweep = case when complete then s.sweep else s.complete_sweep end,
        through_at = greatest(s.through_at, bound)
        where singleton;
    return case when complete then 'complete' else 'page' end;
end $$;

do $$
begin
    if to_regclass('merger_handoff.schema_version') is not null then
        insert into merger_handoff.schema_version (migration, revision) values ('040', 3)
            on conflict (migration) do update
            set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);
    end if;
end $$;
revoke all on merger_handoff.pr_ingest_gone, merger_handoff.pr_ingest_ledger,
    merger_handoff.pr_ingest_path_040_backup from public;
revoke execute on function merger_handoff.pr_ingest_page(jsonb) from public;
commit;
