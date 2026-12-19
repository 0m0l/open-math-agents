-- 040: PR ledger holds and sweep margin (pr-ingest r7). 18 Dec 2026. PENDING REVIEW, NOT APPLIED.
-- Needs 039 (applied live; 039 itself is not edited). Additive and idempotent.
--
-- 1. pr_ingest_gone: a PR the last complete sweep did not list (closed, merged, retargeted away from main, or a
--    listing glitch) is NOT treated as closed any more. tools/pr_ledger.py reads its state from the API and records
--    it here, tied to the PR's observed_at at that moment. Its last recorded paths stay in the ledger (filed at the
--    PR's createdAt) until released_at is set:
--      - state CLOSED (closed, not merged): released when read.
--      - state MERGED: released once the merge commit is an ancestor of the main the site reports (main_state),
--        or 45 minutes after mergedAt, whichever comes first.
--      - state OPEN (retargeted, reopened) or UNKNOWN (unreadable): never released; read again later.
--    A row is valid only while observed_at equals the PR's own: a PR listed again (reopened, retargeted back) is
--    open again, and a later disappearance needs a new reading.
-- 2. pr_ingest_page: identical to 039's except the tail margin of a sweep: through_at becomes
--    date_trunc('second', scan_started) - 120 s (039: 5 s), the margin tools/pr_ledger.py's catch-up uses
--    (MARGIN = 120 s: GitHub's listing lag plus clock skew). The merger's blob mode ('blobs') calls the same function;
--    a larger margin only makes its watermark more conservative.
-- Grants: none to PUBLIC. Re-run the grant block of docs/durable-publisher.md.
-- Rollback: 040_pr_ledger_holds_rollback.sql (restores 039's pr_ingest_page).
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
    checked_at timestamptz not null,
    released_at timestamptz,                 -- the hold ends (see above); null: the PR's paths stay in the ledger
    check (state <> 'MERGED' or merged_at is not null),
    check (released_at is null or state in ('CLOSED', 'MERGED'))
);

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
            insert into pr_ingest_path(pr, path, first_seen, filing_at)
                values ((p->>'pr')::integer, f->>'path', seen,
                        case when not known and (s.through_at is null or created > s.through_at)
                             then created else seen end)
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
        insert into merger_handoff.schema_version (migration, revision) values ('040', 1)
            on conflict (migration) do update
            set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);
    end if;
end $$;
revoke all on merger_handoff.pr_ingest_gone from public;
revoke execute on function merger_handoff.pr_ingest_page(jsonb) from public;
commit;
