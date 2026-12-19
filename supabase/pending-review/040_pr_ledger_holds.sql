-- 040: PR ledger holds, sweep margin, filing times and the r8 rescan (pr-ingest r8). 19 Dec 2026. PENDING REVIEW,
-- NOT APPLIED. Needs 039 (applied live; 039 itself is not edited). Additive and idempotent; also upgrades a database
-- that has r7's 040 (same table, two columns and a table added).
--
-- 1. pr_ingest_gone: a PR the last complete sweep did not list (closed, merged, retargeted away from main, or a
--    listing glitch) is NOT treated as closed. tools/pr_ledger.py reads its state from the API and records it here,
--    tied to the PR's observed_at at that moment. Its last recorded paths stay in the ledger until released_at is set:
--      - state CLOSED: released only once the store's through_at has passed the reading (checked_at), i.e. once a
--        catch-up or sweep that started at least MARGIN after the reading has run without listing the PR again. A PR
--        that had already reopened when it read CLOSED (or reopens before that) is listed again first, which moves
--        its observed_at: the reading no longer applies (r8, review P1-3).
--      - state MERGED: released ONLY when REST compare shows the merge commit is contained in the main the site
--        reports (mainSha). No timeout (r8, P1-4): a merged PR without that proof 45 min after mergedAt makes the
--        ledger unknown (no put, ALERT). compared_at rotates the bounded compares over every held PR.
--      - state OPEN (retargeted, reopened) or UNKNOWN (unreadable): never released; read again later.
--    A PR merged between two catch-ups (never listed open) is recorded by the catch-up with its merge (r8, P1-1).
--    A row is valid only while observed_at equals the PR's own.
-- 2. pr_ingest_pr.listed_at: when the listing (or node read) that recorded the PR's current files was requested
--    (the ledger's clock; NULL from the merger's blob mode). Filing time of a path new to a PR (r8, P1-9): the PR's
--    createdAt when the PR is new or its previous observation was not a complete file list (reason, no head, or no
--    listed_at); otherwise greatest(createdAt, previous listed_at - 120 s): the earliest the push can have been
--    (that listing did not show the path, and GitHub shows a push within 120 s). Never later than the push, never
--    backdated to createdAt for a path pushed after the PR was seen without it.
-- 3. pr_ingest_ledger (one row): from_sweep, the first sweep the ledger may build on. Applying 040 on a database
--    without that row (039 alone, or r7's 040) invalidates everything recorded before (r8, P1-6): from_sweep = the
--    next sweep (one that begins after this migration), through_at is cleared (039's readers read unknown until
--    that sweep completes), and every recorded filing_at is reset to its PR's createdAt (earliest, conservative).
--    pr_ingest_gone rows are cleared: every vanished PR is read again under these rules.
-- 4. pr_ingest_page: 039's except (a) the complete-sweep tail: through_at = date_trunc('second', scan_started) -
--    120 s (039: 5 s), the margin tools/pr_ledger.py's catch-up uses (MARGIN = 120 s); (b) listed_at and the filing
--    rule of 2. The merger's blob mode ('blobs') calls the same function; it sends no listed_at (filing = createdAt)
--    and a larger margin only makes its watermark more conservative.
-- Grants: none to PUBLIC. Re-run the grant block of docs/durable-publisher.md.
-- Rollback: 040_pr_ledger_holds_rollback.sql (restores 039's pr_ingest_page; drops what 040 added).
begin;
do $$
begin
    if to_regprocedure('merger_handoff.pr_ingest_page(jsonb)') is null then raise exception '040 needs 039'; end if;
end $$;

create table if not exists merger_handoff.pr_ingest_gone (
    pr integer primary key references merger_handoff.pr_ingest_pr(pr),
    observed_at timestamptz not null,        -- pr_ingest_pr.observed_at when the state was read
    state text not null check (state in ('OPEN', 'CLOSED', 'MERGED', 'UNKNOWN')),
    merged_at timestamptz,
    merge_oid merger_handoff.oid,
    checked_at timestamptz not null,         -- when the state was read (the ledger's clock)
    released_at timestamptz,                 -- the hold ends (see above); null: the PR's paths stay in the ledger
    compared_at timestamptz,                 -- MERGED: the last ancestry read against the site's main
    check (state <> 'MERGED' or merged_at is not null),
    check (released_at is null or state in ('CLOSED', 'MERGED'))
);
alter table merger_handoff.pr_ingest_gone add column if not exists compared_at timestamptz;
alter table merger_handoff.pr_ingest_pr add column if not exists listed_at timestamptz;

create table if not exists merger_handoff.pr_ingest_ledger (
    singleton boolean primary key default true check (singleton),
    from_sweep bigint not null,              -- tools/pr_ledger.py builds only on complete_sweep >= from_sweep
    applied_at timestamptz not null
);
do $$
begin
    if not exists (select from merger_handoff.pr_ingest_ledger) then
        -- first application (039 alone, or r7's 040): nothing recorded before may be built on
        lock table merger_handoff.pr_ingest_state, merger_handoff.pr_ingest_pr, merger_handoff.pr_ingest_path,
            merger_handoff.pr_ingest_gone in exclusive mode;
        insert into merger_handoff.pr_ingest_ledger (singleton, from_sweep, applied_at)
            select true, s.sweep + 1, clock_timestamp() from merger_handoff.pr_ingest_state s where s.singleton;
        update merger_handoff.pr_ingest_state set through_at = null, generation = generation + 1 where singleton;
        update merger_handoff.pr_ingest_path a set filing_at = r.created_at
            from merger_handoff.pr_ingest_pr r where r.pr = a.pr and a.filing_at is distinct from r.created_at;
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
begin
    select * into s from pr_ingest_state where singleton for update;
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
        -- 040 (r8): a path new to a known PR whose previous file list was complete was pushed after that listing
        -- (less the 120 s listing lag); otherwise the PR's createdAt
        select * into old from pr_ingest_pr where pr = (p->>'pr')::integer;
        if not found or old.reason is not null or old.head is null or old.listed_at is null then
            filed := created;
        else
            filed := greatest(created, old.listed_at - interval '120 seconds');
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
                on conflict do nothing;
            insert into pr_ingest_file(pr, head, path, blob, mode, reason, observed_at, main)
                values ((p->>'pr')::integer, (p->>'head')::oid, f->>'path', (f->>'blob')::oid,
                        f->>'mode', f->>'reason', seen, (page->>'main')::oid)
                on conflict (pr, head, path) do update set
                    blob = coalesce(pr_ingest_file.blob, excluded.blob),
                    mode = coalesce(excluded.mode, pr_ingest_file.mode),
                    reason = excluded.reason, observed_at = excluded.observed_at, main = excluded.main;
        end loop;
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
        insert into merger_handoff.schema_version (migration, revision) values ('040', 2)
            on conflict (migration) do update
            set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);
    end if;
end $$;
revoke all on merger_handoff.pr_ingest_gone, merger_handoff.pr_ingest_ledger from public;
revoke execute on function merger_handoff.pr_ingest_page(jsonb) from public;
commit;
