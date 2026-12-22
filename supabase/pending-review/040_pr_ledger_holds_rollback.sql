-- Rollback of 040_pr_ledger_holds.sql (revision 10; also undoes revisions 1-9). PENDING REVIEW, NOT APPLIED. Idempotent.
-- r14: drops the store-generation triggers and their function first (they write pr_ingest_ledger, dropped below).
-- r15: also the one on pr_ingest_state (039's table, which stays) and the ledger row's own trigger function.
-- Restores the filing times 040 first reset (pr_ingest_path_040_backup: 039's own, or r7's / r8's 040's when 040 was
-- upgraded from those), drops pr_ingest_gone, pr_ingest_ledger, the backup, pr_ingest_pr.listed_at and
-- pr_ingest_path.absent_at, and restores 039's pr_ingest_page (5 s sweep tail), byte for byte from 039. A path
-- recorded after 040 keeps its 040 filing (no earlier one exists). through_at stays as it is (NULL right after 040:
-- 039's readers read unknown until a sweep completes).
-- Switch .github/pr-ingest to off and wait for a pr-ingest.yml run that ends green in that mode first (r13: its
-- shutdown posted an invalidate the site acknowledged with a new epoch; exit 7 means it did not, and the last seed may
-- stay readable for up to 60 min): tools/pr_ledger.py needs 040, and nothing here reaches the site. Rolling back the
-- site's receiver is a separate step with its own invalidation (docs/pr-ledger-put.md section 10, item 12).
-- r12 (P2): every lock first, in the writers' order, as 040 itself: the state row's tables, then pr_ingest_ledger,
-- then pr_ingest_gone (tools/pr_ledger.py BIND_SQL writes the ledger row, then pr_ingest_gone; r11 dropped
-- pr_ingest_gone before it locked the ledger: a binding in flight and this rollback deadlocked).
begin;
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
do $$
begin
    if to_regclass('merger_handoff.pr_ingest_path_040_backup') is not null then
        update merger_handoff.pr_ingest_path a set filing_at = b.filing_at
            from merger_handoff.pr_ingest_path_040_backup b
            where b.pr = a.pr and b.path = a.path and a.filing_at is distinct from b.filing_at;
    end if;
end $$;
drop trigger if exists pr_ingest_store_gen on merger_handoff.pr_ingest_pr;
drop trigger if exists pr_ingest_store_gen on merger_handoff.pr_ingest_path;
drop trigger if exists pr_ingest_store_gen on merger_handoff.pr_ingest_file;
drop trigger if exists pr_ingest_store_gen on merger_handoff.pr_ingest_state;
do $$
begin
    if to_regclass('merger_handoff.pr_ingest_gone') is not null then
        drop trigger if exists pr_ingest_store_gen on merger_handoff.pr_ingest_gone;
    end if;
end $$;
drop function if exists merger_handoff.pr_ingest_store_gen_bump();
do $$
begin
    if to_regclass('merger_handoff.pr_ingest_ledger') is not null then
        drop trigger if exists pr_ingest_ledger_gen on merger_handoff.pr_ingest_ledger;
    end if;
end $$;
drop function if exists merger_handoff.pr_ingest_ledger_gen();
drop table if exists merger_handoff.pr_ingest_path_040_backup;
drop table if exists merger_handoff.pr_ingest_gone;
drop table if exists merger_handoff.pr_ingest_ledger;
alter table merger_handoff.pr_ingest_pr drop column if exists listed_at;
alter table merger_handoff.pr_ingest_path drop column if exists absent_at;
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
revoke execute on function merger_handoff.pr_ingest_page(jsonb) from public;
do $$
begin
    if to_regclass('merger_handoff.schema_version') is not null then
        delete from merger_handoff.schema_version where migration = '040';
    end if;
end $$;
commit;
