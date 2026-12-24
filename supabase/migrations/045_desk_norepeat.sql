-- The desk's choice among the problems it draws (app/api/desk/next, lib/norepeat.ts): what a handle released lately, and the
-- problems many handles returned without progress. Read-only: two functions and two branches of oma_api. No table, no row,
-- no index and no grant of anything that exists is changed. Idempotent. After 042 (it replaces the same branch of oma_api).
-- Apply it alone, not while another migration edits oma_api (043_steps_by_index, 044_held_names): each one rewrites
-- oma_api from its text of the moment, so two at once could drop the other's branches. Any order works one at a time.
-- Not applied: the desk reads nothing new and hands out exactly as before (each read is refused, the Worker waits 5 minutes
-- before it asks again).

-- One transaction: all of this file, or nothing of it.
begin;

-- 1. The problems (or steps) this handle released (status 'released', any reason) in its leases of the last p_days days,
--    from its latest p_limit leases. Index oma_leases_handle_all (handle, created_at desc), 012: 8,000 rows in 0.1 s for the
--    busiest handle of 23 Dec 2026. The handle as the desk keeps it (as typed).
create or replace function oma_released_by(p_handle text, p_days int, p_limit int) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select coalesce(json_agg(distinct x.problem_id), '[]'::json) from (
    select problem_id from oma_leases
    where handle = p_handle and created_at > now() - make_interval(days => least(greatest(coalesce(p_days, 7), 1), 14))
      and status = 'released'
    order by created_at desc limit least(greatest(coalesce(p_limit, 5000), 1), 10000)) x
$$;
revoke all on function oma_released_by(text, int, int) from public, anon, authenticated;
grant execute on function oma_released_by(text, int, int) to service_role;

-- 2. The problems (or steps) handed back at least p_returns times (released or expired, a reduction aside) by at least
--    p_handles handles in the leases of the last p_days days, with no progress there: no lease submitted or settled, no
--    reduction. Index oma_leases_created (012): 114,000 rows, 152 problems, 0.34 s on 23 Dec 2026. Read once for the whole
--    network (lib/db.ts, a global read kept 30 minutes).
create or replace function oma_stale_ids(p_days int, p_returns int, p_handles int) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select coalesce(json_agg(problem_id order by problem_id), '[]'::json) from (
    select problem_id from (
      select problem_id, handle,
        count(*) filter (where status in ('released', 'expired') and reason is distinct from 'reduced') as ret,
        bool_or(status in ('submitted', 'settled') or reason = 'reduced') as prog
      from oma_leases where created_at > now() - make_interval(days => least(greatest(coalesce(p_days, 7), 1), 14))
      group by problem_id, handle) ph
    group by problem_id
    having sum(ret) >= greatest(coalesce(p_returns, 10), 2) and count(*) filter (where ret > 0) >= greatest(coalesce(p_handles, 5), 2)
      and not bool_or(prog)) x
$$;
revoke all on function oma_stale_ids(int, int, int) from public, anon, authenticated;
grant execute on function oma_stale_ids(int, int, int) to service_role;

-- 3. Their branches in the secret-gated dispatcher, without replacing any of the branches there.
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'released_by' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'released_by' then
      return oma_released_by(a->>'handle', (a->>'days')::int, (a->>'limit')::int);
    when 'stale_ids' then
      return oma_stale_ids((a->>'days')::int, (a->>'returns')::int, (a->>'handles')::int);
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
