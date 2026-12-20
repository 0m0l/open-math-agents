-- 039: PR intake ledger, shadow only. 17 Dec 2026. PENDING REVIEW, NOT APPLIED.
-- Needs 028 (schema merger_handoff, domain oid). Additive and idempotent: four new
-- tables, one view and four new functions. No 028/035/036/037 object (review,
-- review_file, offer, eligible, the publisher row lock) is read, changed or locked,
-- so the ledger cannot hold, rank, withdraw or publish anything. (038 belongs to
-- landing-batch; the two are independent.)
--
-- tools/pr_ingest.py lists open PRs into main in creation order, one resumable
-- page at a time, and records here what each PR's files would be: one row per
-- (pr, head, path) with blob and mode, or the reason it is excluded (on main, not
-- shorter, unsupported, not a regular file, head unfetchable...). Every listed PR
-- is recorded, with a PR-level reason when its files cannot be (too many files,
-- truncated list), so coverage never passes an unrecorded PR. through_at is the
-- watermark: every open PR whose createdAt is <= through_at has been recorded.
-- pr_ingest_through() returns it only while it lags now by at most max_lag
-- (default 60 minutes), else NULL: a future consumer that holds later filings
-- behind it degrades to today's behaviour instead of holding site receipts.
--
-- 'use' (a barrier in eligible() and checked reservations) is NOT part of this
-- migration: the tool refuses it until a per-file checker consumes
-- pr_ingest_pending and the reject paths (verdict_one, close-rejected) are wired.
-- Grants: none to PUBLIC. Re-run the grant block of docs/durable-publisher.md.
-- Rollback: 039_pr_ingest_rollback.sql.
begin;
do $$
begin
    if to_regtype('merger_handoff.oid') is null then raise exception '039 needs 028'; end if;
end $$;

create table if not exists merger_handoff.pr_ingest_state (
    singleton boolean primary key default true check (singleton),
    generation bigint not null default 0,     -- compare-and-set token for every write
    sweep bigint not null default 0,          -- the sweep in progress (or the last one)
    complete_sweep bigint not null default 0, -- the last sweep that reached the end of the listing
    cursor text,                              -- GitHub's cursor after the last recorded PR
    scan_started timestamptz,                 -- set before the sweep's first read
    last_created timestamptz,                 -- createdAt of the last recorded PR of this sweep
    through_at timestamptz,                   -- the watermark; never decreases
    progress_at timestamptz,                  -- the last acknowledged page
    failures integer not null default 0       -- consecutive unacknowledged attempts at this cursor
);
insert into merger_handoff.pr_ingest_state default values on conflict do nothing;

create table if not exists merger_handoff.pr_ingest_pr (
    pr integer primary key check (pr > 0),
    created_at timestamptz not null,
    first_seen timestamptz not null,
    observed_at timestamptz not null,
    head merger_handoff.oid,
    draft boolean not null,
    sweep bigint not null,                    -- the last sweep that listed it open
    reason text check (reason ~ '^[a-z][a-z0-9-]{0,39}$')  -- the whole PR is excluded
);
create table if not exists merger_handoff.pr_ingest_path (
    pr integer not null references merger_handoff.pr_ingest_pr(pr),
    path text not null,
    first_seen timestamptz not null,
    filing_at timestamptz not null,           -- createdAt, or first_seen for a path seen late
    primary key (pr, path)
);
create table if not exists merger_handoff.pr_ingest_file (
    pr integer not null,
    head merger_handoff.oid not null,
    path text not null,
    blob merger_handoff.oid,                  -- immutable for (pr, head, path)
    mode text check (mode in ('new', 'replace')),
    reason text check (reason ~ '^[a-z][a-z0-9-]{0,39}$'),
    observed_at timestamptz not null,
    main merger_handoff.oid not null,
    primary key (pr, head, path),
    foreign key (pr, path) references merger_handoff.pr_ingest_path(pr, path),
    check (reason is not null or blob is not null and mode is not null)
);

create or replace function merger_handoff.pr_ingest_begin(expected bigint)
returns jsonb language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare s pr_ingest_state;
begin
    select * into s from pr_ingest_state where singleton for update;
    if s.generation is distinct from expected then raise exception 'stale intake scan'; end if;
    if s.scan_started is null then
        update pr_ingest_state set scan_started = clock_timestamp(), sweep = sweep + 1,
            generation = generation + 1 where singleton returning * into s;
    end if;
    return to_jsonb(s);
end $$;

-- An attempt that could not be acknowledged. After 6 in a row at one cursor
-- (a stale cursor, a listing GitHub keeps refusing) the sweep starts over; the
-- client itself records PRs it cannot read as exclusions from the 3rd on.
create or replace function merger_handoff.pr_ingest_fail(expected bigint)
returns jsonb language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare s pr_ingest_state;
begin
    select * into s from pr_ingest_state where singleton for update;
    if s.generation is distinct from expected then return to_jsonb(s); end if;
    if s.failures + 1 >= 6 then
        update pr_ingest_state set cursor = null, scan_started = null, last_created = null,
            failures = 0, generation = generation + 1 where singleton returning * into s;
    else
        update pr_ingest_state set failures = failures + 1, generation = generation + 1
            where singleton returning * into s;
    end if;
    return to_jsonb(s);
end $$;

-- One page: PRs in creation order, each with its files or a reason. Only the
-- client's own structure (CAS, order, shape) can raise; recorded data never does.
create or replace function merger_handoff.pr_ingest_page(page jsonb)
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    s pr_ingest_state;
    p jsonb;
    f jsonb;
    known boolean;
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
        known := exists (select from pr_ingest_pr where pr = (p->>'pr')::integer);
        -- createdAt never changes; the first recorded value is kept.
        insert into pr_ingest_pr(pr, created_at, first_seen, observed_at, head, draft, sweep, reason)
            values ((p->>'pr')::integer, created, seen, seen, (p->>'head')::oid, (p->>'draft')::boolean,
                    s.sweep, p->>'reason')
            on conflict (pr) do update set observed_at = excluded.observed_at, head = excluded.head,
                draft = excluded.draft, sweep = excluded.sweep, reason = excluded.reason;
        for f in select value from jsonb_array_elements(p->'files') loop
            if p->>'head' is null or coalesce(f->>'path', '') = ''
               or f->>'reason' is null and (f->>'blob' is null or f->>'mode' is null) then
                raise exception 'invalid intake file';
            end if;
            -- A path first listed after its PR, or a PR first listed after the
            -- watermark passed its creation, is filed when it was first seen.
            insert into pr_ingest_path(pr, path, first_seen, filing_at)
                values ((p->>'pr')::integer, f->>'path', seen,
                        case when not known and (s.through_at is null or created > s.through_at)
                             then created else seen end)
                on conflict do nothing;
            -- The blob of (pr, head, path) is immutable; its mode (ADDED vs MODIFIED
            -- against a moving main, a stacked PR) and its reason are refreshed.
            insert into pr_ingest_file(pr, head, path, blob, mode, reason, observed_at, main)
                values ((p->>'pr')::integer, (p->>'head')::oid, f->>'path', (f->>'blob')::oid,
                        f->>'mode', f->>'reason', seen, (page->>'main')::oid)
                on conflict (pr, head, path) do update set
                    blob = coalesce(pr_ingest_file.blob, excluded.blob),
                    mode = coalesce(excluded.mode, pr_ingest_file.mode),
                    reason = excluded.reason, observed_at = excluded.observed_at, main = excluded.main;
        end loop;
    end loop;
    -- createdAt is truncated to the second and the listing lags writes: a PR
    -- created in the seconds before the scan started may be missing from it.
    tail := date_trunc('second', s.scan_started) - interval '5 seconds';
    if complete then
        bound := tail;
    else
        -- PRs created in the boundary second may continue on the next page.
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

-- The watermark while it is fresh; NULL (hold nothing) once it lags now by more
-- than max_lag: coverage can never hold later filings indefinitely.
create or replace function merger_handoff.pr_ingest_through(max_lag interval default interval '60 minutes')
returns timestamptz language sql volatile set search_path = merger_handoff, pg_catalog as $$
    select through_at from pr_ingest_state
    where singleton and through_at >= clock_timestamp() - max_lag;
$$;

-- What a per-file checker would take: admissible files of each PR's current
-- head, for open, ready PRs. A draft, a PR the last complete sweep did not list
-- (closed, merged, retargeted, deleted), a superseded head or a file the PR's
-- latest listing dropped (observed_at older than the PR's) holds nothing.
create or replace view merger_handoff.pr_ingest_pending with (security_invoker = true) as
    select f.pr, f.head, f.path, f.blob, f.mode, p.filing_at
    from merger_handoff.pr_ingest_file f
    join merger_handoff.pr_ingest_pr r on r.pr = f.pr and r.head = f.head
    join merger_handoff.pr_ingest_path p on p.pr = f.pr and p.path = f.path
    cross join merger_handoff.pr_ingest_state s
    where f.reason is null and r.reason is null and not r.draft and r.sweep >= s.complete_sweep
      and f.observed_at = r.observed_at;

do $$
begin
    if to_regclass('merger_handoff.schema_version') is not null then
        insert into merger_handoff.schema_version (migration, revision) values ('039', 1)
            on conflict (migration) do update
            set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);
    end if;
end $$;
revoke all on merger_handoff.pr_ingest_state, merger_handoff.pr_ingest_pr, merger_handoff.pr_ingest_path,
    merger_handoff.pr_ingest_file, merger_handoff.pr_ingest_pending from public;
revoke execute on function merger_handoff.pr_ingest_begin(bigint), merger_handoff.pr_ingest_fail(bigint),
    merger_handoff.pr_ingest_page(jsonb), merger_handoff.pr_ingest_through(interval) from public;
commit;
