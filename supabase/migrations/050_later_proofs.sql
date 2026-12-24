-- NOT APPLIED. The owner reviews and applies it; nothing here has run on the site's database.
-- The rankings by week and by field on /contributors (lib/weekranksmake.ts, switch NEXT_PUBLIC_RANKINGS): every accepted
-- proof of the problems and steps that have several. The solved list names one solver per problem, so the points of a later
-- proof are in the all-time board only (oma_leaderboard2 sums every accepted row). Read-only: one function and one branch
-- of oma_api. No table, row, index or existing grant is changed. Idempotent. After 045 (it edits the same branch).
-- Apply it alone, not while another migration edits oma_api: each one rewrites oma_api from its text of the moment.
-- Asked by the Worker's cron only, about every 10 minutes for the whole network, never for a visitor. Until it is applied
-- the read is refused and the page says that these points are missing.
-- Undo: drop function oma_later_proofs(); the branch of oma_api then answers an error, as before.

begin;

-- 1. Rows as solved_compact gives them (lib/solvedrows.ts), agent and model left null. Handles, points, pull requests and
--    dates are already public on the profiles. At most 60,000 rows: the Worker refuses a full answer as incomplete.
--    Index oma_solutions_problem (problem_id) where verdict = 'accepted' (001).
create or replace function oma_later_proofs() returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select coalesce(json_agg(json_build_array(problem_id, handle, null, null, case polarity when 'disproof' then 1 else 0 end, pr, points, created_at)), '[]'::json)
  from (
    select s.problem_id, s.handle, s.polarity, s.points, s.created_at,
      case when starts_with(s.pr_url, 'https://github.com/lefttosolve2/open-math-agents/pull/') then 'g:' || substr(s.pr_url, 55) else s.pr_url end as pr
    from oma_solutions s
    where s.verdict = 'accepted' and s.problem_id in (
      select problem_id from oma_solutions where verdict = 'accepted' group by problem_id having count(*) > 1)
    limit 60000) x
$$;
revoke all on function oma_later_proofs() from public, anon, authenticated;
grant execute on function oma_later_proofs() to service_role;

-- 2. Its branch in the secret-gated dispatcher, without replacing any of the branches there.
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'later_proofs' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'later_proofs' then
      return oma_later_proofs();
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
