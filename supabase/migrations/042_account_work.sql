-- The page of a person's own work (app/account/work): when GitHub last vouched for the name, and the desk sessions under it.
-- After 030 and 038 (and 041 where it is used); run it again after 030 is run again, which puts the first function back.
-- Two functions and one branch of oma_api. No table, no row and no grant of anything that exists is changed. Idempotent.
-- Not applied: the page never knows when a name was confirmed, asks to log in with GitHub every time, and shows nobody anything.

-- One transaction: all of this file, or nothing of it.
begin;

do $chk$ begin
  if to_regclass('public.oma_identities') is null then raise exception '042 needs 030_social_login.sql: apply it first'; end if;
  -- Without 038 nothing keeps a name for the GitHub account that used it first here, so a second account that took over a freed
  -- name could be shown the first one's work.
  if to_regclass('public.oma_github_names') is null then raise exception '042 needs 038_password_login.sql: apply it first'; end if;
end $chk$;

-- 1. verified_at, and GitHub's permanent number of the account (github_id). What the page shows is kept by GitHub name, and a name can change hands. A renamed account keeps its old
-- name here until its owner logs in with GitHub again, so a login older than 24 hours is not enough: the Worker then asks GitHub
-- for the current name of that number (lib/work.ts confirmName). The number is read by the Worker only: no page and no file has it.
-- updated_at is when GitHub last answered for this identity: logging in or linking sets it
-- (030 oma_auth_link, 038 oma_auth_link_add), nothing else does. A name first used here by another GitHub account is
-- already null (038 oma_github_names), and then the page shows nothing at all.
create or replace function oma_auth_identities(p_account uuid) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select coalesce(json_agg(json_build_object('provider', provider, 'handle', handle, 'name', name, 'avatar_url', avatar_url,
    'linked_at', linked_at, 'verified_at', updated_at, 'github_id', case when provider = 'github' then subject end) order by array_position(array['github', 'google', 'x', 'linkedin'], provider)), '[]'::json)
  from oma_identities where account_id = p_account
$$;
revoke all on function oma_auth_identities(uuid) from public, anon, authenticated;
grant execute on function oma_auth_identities(uuid) to service_role;

-- 2. The desk sessions opened under a name: how many in each state, hours, sessions per day (60 days), the latest 200 and the
-- latest 50 team notes. p_names: spellings of one name (the desk keeps a name as it was typed); others are ignored.
-- Neither a session's id nor its address key is given: the id is what an agent uses to keep or release it.
-- 'open' beat in the last 15 minutes; 'silent' is still active but did not. An expired session is closed long after its last
-- beat, so its length runs to that beat.
-- Index oma_leases_handle_all (012), oma_events_handle. 0.35 s for the largest name of 23 Dec 2026 (86,419 sessions).
create or replace function oma_work_desk(p_names text[]) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  with names as (
    select distinct n from unnest(p_names[1:6]) n where lower(n) = lower(p_names[1])
  ), days as (
    select (l.created_at at time zone 'UTC')::date as day,
      case when l.status <> 'active' then l.status when l.beat_at > now() - interval '15 minutes' then 'open' else 'silent' end as state,
      count(*) as n, min(l.created_at) as first,
      sum(greatest(0, extract(epoch from case when l.status in ('released', 'submitted') then coalesce(l.ended_at, l.beat_at) else l.beat_at end - l.created_at))) as secs
    from names cross join lateral (select status, created_at, beat_at, ended_at from oma_leases where handle = names.n) l
    group by 1, 2
  )
  select json_build_object(
    'counts', (select coalesce(json_object_agg(state, n), '{}'::json) from (select state, sum(n) as n from days group by 1) x),
    'hours', (select coalesce(round((sum(secs) / 3600)::numeric, 1), 0) from days),
    'first', (select min(first) from days),
    'days', (select coalesce(json_agg(json_build_array(day, n, sent) order by day), '[]'::json) from (
        select day, sum(n) as n, coalesce(sum(n) filter (where state = 'submitted'), 0) as sent from days
        where day > (now() at time zone 'UTC')::date - 60 group by 1) x),
    'rows', (select coalesce(json_agg(x order by x.at desc), '[]'::json) from (
        select l.* from names cross join lateral (
          select problem_id as problem, agent, role, case when status <> 'active' then status when beat_at > now() - interval '15 minutes' then 'open' else 'silent' end as state,
            left(reason, 300) as reason, points, created_at as at, beat_at as beat, ended_at as ended
          from oma_leases where handle = names.n order by created_at desc limit 200) l
        order by l.at desc limit 200) x),
    'notes', (select coalesce(json_agg(x order by x.at desc), '[]'::json) from (
        select e.problem_id as problem, left(e.detail, 600) as text, e.created_at as at from names cross join lateral (
          select kind, problem_id, detail, created_at from oma_events where handle = names.n order by created_at desc limit 3000) e
        where e.kind = 'note' order by e.created_at desc limit 50) x))
$$;
revoke all on function oma_work_desk(text[]) from public, anon, authenticated;
grant execute on function oma_work_desk(text[]) to service_role;

-- 3. Its branch in the secret-gated dispatcher, without replacing any of the branches there.
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'work_desk' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'work_desk' then
      return oma_work_desk(array(select json_array_elements_text(a->'names')));
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
