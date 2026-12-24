-- 048: following a problem or a person (lib/follow.ts, app/api/account/follow, app/account/following). Needs 030_social_login.sql.
-- Apply it alone, not while another migration edits oma_api (as 045 says).
--
-- What it adds (two tables, their functions, four branches inserted into oma_api; nothing else touched):
--   oma_follows        what an account follows: a problem's (or step's) id, or a GitHub name (the site need not know it)
--   oma_follow_visits  when the account last opened its Following page, and how many it added in the last hour
-- Private: every function starts from an open session and answers for that session's account only. No function, count or index goes
-- the other way (who follows this problem or person), so nothing of it can be shown. Both tables go with the account (on delete
-- cascade). Points, credits, profiles and logins are neither read nor written.
-- Idempotent. Not applied: every call is refused as an unknown function, and the site says that following is not available.

-- One transaction: all of this file, or nothing of it.
begin;
set local lock_timeout = '3s';

do $chk$ begin
  if to_regclass('public.oma_auth_sessions') is null then raise exception '048 needs 030_social_login.sql: apply it first'; end if;
end $chk$;

create table if not exists oma_follows (
  account_id uuid not null references oma_accounts(id) on delete cascade,
  kind text not null check (kind in ('problem', 'person')),
  target text not null,                 -- a problem's id as it is; a person's GitHub name in lower case
  shown text not null,                  -- the same as it is written on the site
  created_at timestamptz not null default now(),
  primary key (account_id, kind, target),
  check (case kind when 'problem' then length(target) <= 300 and target ~ '^[A-Za-z0-9._''-]+$' and shown = target
    else target ~ '^[a-z0-9][a-z0-9-]{0,38}$' and lower(shown) = target end)
);

create table if not exists oma_follow_visits (
  account_id uuid primary key references oma_accounts(id) on delete cascade,
  before_at timestamptz,                -- the end of the visit before this one: what is new is counted from there
  last_at timestamptz,                  -- the latest time the page was opened
  hour_at timestamptz not null default now(),
  added integer not null default 0      -- follows added since hour_at
);

alter table oma_follows enable row level security;
alter table oma_follow_visits enable row level security;
revoke all on oma_follows, oma_follow_visits from public, anon, authenticated;

create or replace function oma_follow_account(p_session text) returns uuid
language sql stable security definer set search_path = public, pg_temp as $$
  select account_id from oma_auth_sessions where id_hash = p_session and expires_at > now()
$$;

-- Whether this session's account follows it. {"error": "not_signed_in"} without an open session.
create or replace function oma_follow_state(p_session text, p_kind text, p_target text) returns json
language plpgsql stable security definer set search_path = public, pg_temp as $$
declare v_account uuid := oma_follow_account(p_session);
begin
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  return json_build_object('following', exists (select 1 from oma_follows where account_id = v_account and kind = p_kind and target = p_target));
end $$;

-- Follow (p_on) or stop. At most 200 for an account and 120 added in an hour (lib/followcore.ts says the same numbers). One at a time
-- for each account, so the counts are exact. Stopping is never refused.
create or replace function oma_follow_set(p_session text, p_kind text, p_shown text, p_on boolean) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid := oma_follow_account(p_session); v_target text := case p_kind when 'person' then lower(p_shown) else p_shown end; v oma_follow_visits;
begin
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  if not coalesce(p_on, false) then
    delete from oma_follows where account_id = v_account and kind = p_kind and target = v_target;
    return json_build_object('following', false);
  end if;
  insert into oma_follow_visits (account_id) values (v_account) on conflict do nothing;
  select * into v from oma_follow_visits where account_id = v_account for update;
  if exists (select 1 from oma_follows where account_id = v_account and kind = p_kind and target = v_target) then
    return json_build_object('following', true);
  end if;
  if v.hour_at < now() - interval '1 hour' then v.hour_at := now(); v.added := 0; end if;
  if v.added >= 120 then return json_build_object('error', 'too_fast'); end if;
  if (select count(*) from oma_follows where account_id = v_account) >= 200 then return json_build_object('error', 'full'); end if;
  begin
    insert into oma_follows (account_id, kind, target, shown) values (v_account, p_kind, v_target, p_shown);
  exception when check_violation or not_null_violation then return json_build_object('error', 'unknown');
  end;
  update oma_follow_visits set hour_at = v.hour_at, added = v.added + 1 where account_id = v_account;
  return json_build_object('following', true);
end $$;

-- The list, the latest followed first, and since when things are new: the end of the visit before. Openings of the page less than 30
-- minutes apart are one visit, so reloading it does not take the news away. Reading changes nothing.
create or replace function oma_follow_list(p_session text) returns json
language plpgsql stable security definer set search_path = public, pg_temp as $$
declare v_account uuid := oma_follow_account(p_session);
begin
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  return json_build_object(
    'since', (select case when last_at < now() - interval '30 minutes' then last_at else before_at end from oma_follow_visits where account_id = v_account),
    'items', (select coalesce(json_agg(json_build_object('kind', kind, 'target', target, 'shown', shown, 'at', created_at) order by created_at desc, kind, target), '[]'::json)
      from oma_follows where account_id = v_account));
end $$;

-- The page was shown whole (lib/follownews.ts calls it then only: news that could not be read stays new).
create or replace function oma_follow_visit(p_session text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid := oma_follow_account(p_session);
begin
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  insert into oma_follow_visits as f (account_id, last_at) values (v_account, now())
    on conflict (account_id) do update set last_at = now(),
      before_at = case when f.last_at < now() - interval '30 minutes' then f.last_at else f.before_at end;
  return json_build_object('ok', true);
end $$;

do $grants$
declare f text;
begin
  foreach f in array array['oma_follow_account(text)', 'oma_follow_state(text,text,text)', 'oma_follow_set(text,text,text,boolean)', 'oma_follow_list(text)', 'oma_follow_visit(text)'] loop
    execute 'revoke all on function ' || f || ' from public, anon, authenticated';
    execute 'grant execute on function ' || f || ' to service_role';
  end loop;
end
$grants$;

-- Extend the secret-gated dispatcher without replacing any of its branches (as 030 and 045 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'follow_state' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'follow_state' then
      return oma_follow_state(a->>'session', a->>'kind', a->>'target');
    when 'follow_set' then
      return oma_follow_set(a->>'session', a->>'kind', a->>'shown', (a->>'on')::boolean);
    when 'follow_list' then
      return oma_follow_list(a->>'session');
    when 'follow_visit' then
      return oma_follow_visit(a->>'session');
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
