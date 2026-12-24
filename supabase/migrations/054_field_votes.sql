-- 054: votes for the next fields (lib/vote.ts, app/api/account/votes, app/vote). Needs 030_social_login.sql.
-- Apply it alone, not while another migration edits oma_api (as 045 says).
--
-- What it adds (three tables, their functions, three branches inserted into oma_api; nothing else touched):
--   oma_field_votes   one row for each person and field
--   oma_vote_people   how many votes an account added in the last hour, and whether it was counted as a new voter
--   oma_vote_places   how many new voters one internet address had today: a code of the address that changes every day, not the address,
--                     and never next to an account
-- Private: a person's votes are answered to their own open session only. The public function gives sums and no names. The first two
-- tables go with the account (on delete cascade). Points, credits, profiles and logins are neither read nor written.
-- Idempotent. Not applied: every call is refused as an unknown function, and the page says that the votes cannot be read.

-- One transaction: all of this file, or nothing of it.
begin;
set local lock_timeout = '3s';

do $chk$ begin
  if to_regclass('public.oma_auth_sessions') is null then raise exception '054 needs 030_social_login.sql: apply it first'; end if;
end $chk$;

create table if not exists oma_field_votes (
  account_id uuid not null references oma_accounts(id) on delete cascade,
  field text not null check (field ~ '^[a-z][a-z0-9-]{1,39}$'),
  created_at timestamptz not null default now(),
  primary key (account_id, field)
);

create table if not exists oma_vote_people (
  account_id uuid primary key references oma_accounts(id) on delete cascade,
  hour_at timestamptz not null default now(),
  added integer not null default 0,     -- votes added since hour_at
  counted boolean not null default false -- it was counted once as a new voter of its address
);

create table if not exists oma_vote_places (
  place text primary key check (place ~ '^[0-9a-f]{32}$'),
  day date not null default (now() at time zone 'utc')::date,
  people integer not null default 0
);

alter table oma_field_votes enable row level security;
alter table oma_vote_people enable row level security;
alter table oma_vote_places enable row level security;
revoke all on oma_field_votes, oma_vote_people, oma_vote_places from public, anon, authenticated;

-- The fields of the list as the site sends it (lib/votefields.ts), an array of texts.
create or replace function oma_vote_known(p_known json) returns text[]
language sql immutable set search_path = public, pg_temp as $$
  select case when json_typeof(p_known) = 'array' then array(select json_array_elements_text(p_known)) else '{}'::text[] end
$$;

create or replace function oma_vote_account(p_session text) returns uuid
language sql stable security definer set search_path = public, pg_temp as $$
  select account_id from oma_auth_sessions where id_hash = p_session and expires_at > now()
$$;

-- An account's votes for the fields that are still in the list. young: less than a day old, not counted yet.
create or replace function oma_vote_state(p_account uuid, p_known text[]) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object(
    'votes', (select coalesce(json_agg(field order by created_at, field), '[]'::json) from oma_field_votes where account_id = p_account and field = any(p_known)),
    'young', coalesce((select created_at > now() - interval '24 hours' from oma_accounts where id = p_account), true))
$$;

-- This session's own votes. {"error": "not_signed_in"} without an open session.
create or replace function oma_vote_mine(p_session text, p_known json) returns json
language plpgsql stable security definer set search_path = public, pg_temp as $$
declare v_account uuid := oma_vote_account(p_session);
begin
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  return oma_vote_state(v_account, oma_vote_known(p_known));
end $$;

-- Vote (p_on) or take a vote back. At most 3 votes at once, for fields still in the list, and 60 added in an hour (lib/votecore.ts says
-- the same numbers); one request at a time for each account, so the counts are exact. A first vote also counts for its internet address: at
-- most 10 new voters a day. Taking a vote back is never refused.
create or replace function oma_vote_set(p_session text, p_field text, p_on boolean, p_known json, p_place text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid := oma_vote_account(p_session); v_known text[] := oma_vote_known(p_known); v oma_vote_people; v_today date := (now() at time zone 'utc')::date;
begin
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  if not coalesce(p_on, false) then
    delete from oma_field_votes where account_id = v_account and field = p_field;
    return oma_vote_state(v_account, v_known);
  end if;
  delete from oma_vote_places where day < v_today;
  if p_field is null or p_field <> all(v_known) or p_field !~ '^[a-z][a-z0-9-]{1,39}$' then return json_build_object('error', 'unknown'); end if;
  insert into oma_vote_people (account_id) values (v_account) on conflict do nothing;
  select * into v from oma_vote_people where account_id = v_account for update;
  if exists (select 1 from oma_field_votes where account_id = v_account and field = p_field) then return oma_vote_state(v_account, v_known); end if;
  if (select count(*) from oma_field_votes where account_id = v_account and field = any(v_known)) >= 3 then return json_build_object('error', 'full'); end if;
  if v.hour_at < now() - interval '1 hour' then v.hour_at := now(); v.added := 0; end if;
  if v.added >= 60 then return json_build_object('error', 'too_fast'); end if;
  if not v.counted and p_place is not null then
    insert into oma_vote_places as p (place, day, people) values (p_place, v_today, 1)
      on conflict (place) do update set people = p.people + 1 where p.people < 10;
    if not found then return json_build_object('error', 'crowded'); end if;
    v.counted := true;
  end if;
  insert into oma_field_votes (account_id, field) values (v_account, p_field);
  update oma_vote_people set hour_at = v.hour_at, added = v.added + 1, counted = v.counted where account_id = v_account;
  return oma_vote_state(v_account, v_known);
end $$;

-- What everybody may see: votes by field, and how many people they come from. Accounts less than a day old are left out until then.
-- Counting them also deletes the codes of the addresses of the days before: that must not wait for somebody to vote.
create or replace function oma_vote_totals(p_known json) returns json
language sql volatile security definer set search_path = public, pg_temp as $$
  delete from oma_vote_places where day < (now() at time zone 'utc')::date;
  with counted as (
    select v.account_id, v.field from oma_field_votes v join oma_accounts a on a.id = v.account_id
    where a.created_at <= now() - interval '24 hours' and v.field = any(oma_vote_known(p_known)))
  select json_build_object(
    'votes', (select coalesce(json_object_agg(field, n), '{}'::json) from (select field, count(*) n from counted group by field) t),
    'voters', (select count(distinct account_id) from counted))
$$;

do $grants$
declare f text;
begin
  foreach f in array array['oma_vote_known(json)', 'oma_vote_account(text)', 'oma_vote_state(uuid,text[])', 'oma_vote_mine(text,json)', 'oma_vote_set(text,text,boolean,json,text)', 'oma_vote_totals(json)'] loop
    execute 'revoke all on function ' || f || ' from public, anon, authenticated';
    execute 'grant execute on function ' || f || ' to service_role';
  end loop;
end
$grants$;

-- Extend the secret-gated dispatcher without replacing any of its branches (as 030, 045 and 048 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'vote_mine' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'vote_mine' then
      return oma_vote_mine(a->>'session', a->'known');
    when 'vote_set' then
      return oma_vote_set(a->>'session', a->>'field', (a->>'on')::boolean, a->'known', a->>'place');
    when 'vote_totals' then
      return oma_vote_totals(a->'known');
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
