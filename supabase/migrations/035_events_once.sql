-- The Supabase Postgres (public.oma_events, public.oma_log): a 'formalized' or 'shorter' event is logged once per problem
-- and detail, also under concurrent sweeps (r3 review P2). 017_shortest_proof.sql (as 005_statements.sql) checked with
-- SELECT ... EXISTS, then INSERTed: two sweeps logging the same event at once both passed the check, and the event was
-- written twice (no unique key). Now a unique index decides it: the INSERT ... ON CONFLICT DO NOTHING of the second one
-- writes nothing and answers {ok, duplicate}, as before; a 'formalized' event settles the problem's active leases only
-- when it was written. Applied migrations are never edited: this one replaces oma_log (same signature, same answers).
-- Idempotent (run twice: the same state).
--
-- Order and transaction (review of 19 Dec 21:07Z): the duplicates are deleted FIRST and the unique index built AFTER,
-- in ONE transaction, with oma_events locked against writes from before the delete until the commit, so that no
-- duplicate can be written between the two. Apply the file as one transaction (`psql -1 -v ON_ERROR_STOP=1 -f`, or the
-- Supabase CLI, which runs a migration file in one transaction); outside a transaction the LOCK below fails and nothing
-- is changed. Never build this index CONCURRENTLY: that cannot run in a transaction, and built before the delete it
-- fails while duplicates exist. The lock holds back oma_log writers for the few seconds the file takes (readers go on).
-- Before applying: back the duplicates up (docs/accept-live-runbook.md, precondition 4).
-- Rollback: `drop index if exists public.oma_events_once;` then re-run oma_log's definition from 017_shortest_proof.sql
-- (the deleted copies are in the backup).

-- 0. No event written by anyone else until the commit (SHARE ROW EXCLUSIVE: blocks INSERT/UPDATE/DELETE, not SELECT).
lock table public.oma_events in share row exclusive mode;

-- 1. The duplicates already written (the same kind, problem and detail): the earliest kept, the later copies removed,
-- so the unique index can be built. Only these two kinds; every other event is left as it is.
delete from public.oma_events e
 using public.oma_events d
 where e.kind in ('formalized', 'shorter')
   and d.kind = e.kind and d.problem_id = e.problem_id and d.detail = e.detail
   and d.id < e.id;

-- 2. The key: one event per kind, problem and detail, for these two kinds only. A null detail is never a duplicate
-- (017 compared detail = ..., which a null never equals; the index's nulls are distinct the same way).
create unique index if not exists oma_events_once on public.oma_events (kind, problem_id, detail)
  where kind in ('formalized', 'shorter');

-- 3. oma_log through the key (017's answers kept: bad_kind; {ok, duplicate: true} when already logged; {ok} otherwise).
create or replace function public.oma_log(p_kind text, p_problem text, p_handle text, p_detail text)
 returns json language plpgsql security definer set search_path to 'public', 'pg_temp' as $function$
declare
  n int;
begin
  if p_kind not in ('formalized', 'shorter') then return json_build_object('error', 'bad_kind'); end if;
  insert into oma_events (kind, problem_id, handle, detail) values (p_kind, p_problem, left(p_handle, 39), left(p_detail, 300))
    on conflict (kind, problem_id, detail) where kind in ('formalized', 'shorter') do nothing;
  get diagnostics n = row_count;
  if n = 0 then return json_build_object('ok', true, 'duplicate', true); end if;
  if p_kind = 'formalized' then
    update oma_leases set status = 'settled', ended_at = now() where problem_id = p_problem and status = 'active';
  end if;
  return json_build_object('ok', true);
end $function$;
revoke all on function public.oma_log(text, text, text, text) from public, anon, authenticated;
