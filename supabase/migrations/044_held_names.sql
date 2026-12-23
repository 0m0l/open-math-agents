-- A GitHub name that is held for nobody (oma_github_names, subject '0') goes to the GitHub account that wrote the pull
-- requests credited under it, when that account logs in under that name (lib/heldname.ts, docs/auth-setup.md).
-- After 038_password_login.sql. Two functions, one column (empty for every existing row) and two branches of oma_api.
-- No row is changed and nothing that exists is replaced. Idempotent. Not applied: held names stay held, and login works as before.

-- One transaction: all of this file, or nothing of it.
begin;
set local lock_timeout = '3s';

do $chk$ begin
  if to_regclass('public.oma_github_names') is null then raise exception '044 needs 038_password_login.sql: apply it first'; end if;
end $chk$;

-- What a held name was given on: the numbers of the pull requests read. Null for every other row.
alter table oma_github_names add column if not exists proof text;

-- The pull requests to read for a held name: at most three (the first, the middle and the last by number) of those credited
-- under it before it was held and under no other name. Null: the name is not held, or has none, and stays as it is.
-- Two scans of the credits, only for a held name.
create or replace function oma_auth_held_name(p_name text) returns json
language plpgsql stable security definer set search_path = public, pg_temp as $$
declare v_since timestamptz; v_own text[]; v_prs bigint[]; n integer;
begin
  select since into v_since from oma_github_names where name = lower(p_name) and subject = '0';
  if v_since is null then return null; end if;
  -- (both names of the repository; a batch has one address per file, "#proofs/..." after the number)
  select array_agg(distinct split_part(split_part(u, '/open-math-agents/pull/', 2), '#', 1)) into v_own from (
    select pr_url as u from oma_solutions where verdict = 'accepted' and lower(handle) = lower(p_name) and created_at < v_since
    union all select pr_url from oma_reductions where lower(handle) = lower(p_name) and created_at < v_since) c
    where split_part(split_part(u, '/open-math-agents/pull/', 2), '#', 1) ~ '^[1-9][0-9]{0,8}$';
  if v_own is null then return null; end if;
  select array_agg(o::bigint order by o::bigint) into v_prs from (select unnest(v_own) as o except
    select split_part(split_part(u, '/open-math-agents/pull/', 2), '#', 1) from (
      select pr_url as u, handle from oma_solutions where verdict = 'accepted' and handle is not null
      union all select pr_url, handle from oma_reductions where handle is not null) c
    where lower(handle) <> lower(p_name)) x;
  n := coalesce(array_length(v_prs, 1), 0);
  if n = 0 then return null; end if;
  return (select json_agg(distinct v_prs[i]) from unnest(array[1, (n + 1) / 2, n]) i);
end $$;

-- Gives a held name to the GitHub user id that the Worker has just read as the author of those pull requests. Only from '0':
-- a name that an id already has never moves here. The login that follows then finds the name its own (038 oma_auth_identity_name).
create or replace function oma_auth_give_name(p_name text, p_subject text, p_prs json) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if p_subject is null or p_subject !~ '^[1-9][0-9]{0,19}$' or p_prs is null
     or p_prs::text !~ '^\[ *[1-9][0-9]{0,8}( *, *[1-9][0-9]{0,8}){0,2} *\]$' then return json_build_object('ok', false); end if;
  update oma_github_names set subject = p_subject, proof = (select string_agg(x, ' ') from json_array_elements_text(p_prs) x)
    where name = lower(p_name) and subject = '0';
  return json_build_object('ok', found);
end $$;

do $grants$ declare f text; begin
  foreach f in array array['oma_auth_held_name(text)', 'oma_auth_give_name(text, text, json)'] loop
    execute format('revoke all on function %s from public, anon, authenticated', f);
    execute format('grant execute on function %s to service_role', f);
  end loop;
end $grants$;

-- Their branches in the secret-gated dispatcher, without replacing any of the branches there.
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'auth_held_name' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'auth_held_name' then
      return oma_auth_held_name(a->>'name');
    when 'auth_give_name' then
      return oma_auth_give_name(a->>'name', a->>'subject', a->'prs');
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
