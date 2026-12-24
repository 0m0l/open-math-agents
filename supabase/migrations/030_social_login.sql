-- 030: Log in with GitHub, Google, X or LinkedIn (lib/auth.ts, lib/authcore.ts, app/api/auth/**, docs/auth-setup.md).
--
-- What it adds (new tables and functions only; one branch per function inserted into oma_api, nothing else touched):
--   oma_accounts        one row per person who logged in
--   oma_identities      the provider accounts linked to it: provider, the provider's user id, handle (GitHub, X) or
--                       name, avatar URL. Never an email address, never a token.
--   oma_auth_sessions   short server-side sessions (7 days): the SHA-256 of the random token in the signed cookie.
-- Credits, points and profiles stay keyed by GitHub handle: no existing table is read or written. A profile is claimed
-- only by a GitHub identity, which only GitHub's OAuth answer creates (the Worker never takes a typed handle); X and
-- LinkedIn are linked only to an account that has GitHub, and only they are shown on its public profile.
-- Idempotent: tables and indexes "if not exists", functions "create or replace", the dispatcher branch added once.
-- Until it is applied the site keeps login off in practice: the routes answer "unavailable" and profiles show nothing new.

-- One transaction: all of this file, or nothing of it.
begin;

create table if not exists oma_accounts (
  id uuid primary key default gen_random_uuid(),
  created_at timestamptz not null default now()
);

create table if not exists oma_identities (
  provider text not null check (provider in ('github', 'google', 'x', 'linkedin')),
  subject text not null check (subject ~ '^[A-Za-z0-9_.:-]{1,255}$'),
  account_id uuid not null references oma_accounts(id) on delete cascade,
  handle text check (handle is null or length(handle) <= 39),
  name text check (name is null or length(name) <= 200),
  avatar_url text check (avatar_url is null or (length(avatar_url) <= 500 and avatar_url like 'https://%')),
  linked_at timestamptz not null default now(),
  updated_at timestamptz not null default now(),
  primary key (provider, subject),
  unique (account_id, provider)
);
create index if not exists oma_identities_github_handle on oma_identities (lower(handle)) where provider = 'github';

create table if not exists oma_auth_sessions (
  id_hash text primary key check (id_hash ~ '^[0-9a-f]{64}$'),
  account_id uuid not null references oma_accounts(id) on delete cascade,
  created_at timestamptz not null default now(),
  expires_at timestamptz not null
);
create index if not exists oma_auth_sessions_account on oma_auth_sessions (account_id, created_at desc);
create index if not exists oma_auth_sessions_expires on oma_auth_sessions (expires_at);

alter table oma_accounts enable row level security;
alter table oma_identities enable row level security;
alter table oma_auth_sessions enable row level security;
revoke all on oma_accounts, oma_identities, oma_auth_sessions from public, anon, authenticated;

-- The linked identities of an account, as the account page shows them.
create or replace function oma_auth_identities(p_account uuid) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select coalesce(json_agg(json_build_object('provider', provider, 'handle', handle, 'name', name, 'avatar_url', avatar_url,
    'linked_at', linked_at) order by array_position(array['github', 'google', 'x', 'linkedin'], provider)), '[]'::json)
  from oma_identities where account_id = p_account
$$;

-- The account of a live session, or {"error": "no_session"}.
create or replace function oma_auth_session(p_id_hash text) returns json
language plpgsql stable security definer set search_path = public, pg_temp as $$
declare v_account uuid;
begin
  select account_id into v_account from oma_auth_sessions where id_hash = p_id_hash and expires_at > now();
  if v_account is null then return json_build_object('error', 'no_session'); end if;
  return json_build_object('account', v_account, 'identities', oma_auth_identities(v_account));
end $$;

-- Sign in (p_mode 'login': the identity's account, or a new account) or link (p_mode 'link': to the account of the
-- live session p_session), then replace p_session by the new session p_new_session. The rules of lib/authcore.ts
-- linkRefusal, applied again here inside the transaction:
--   link needs a live session; Google is a way to sign in, not linked; X and LinkedIn need GitHub on the account;
--   an identity linked to another account moves only when that account claims nothing (no GitHub) and it is not GitHub;
--   one identity per provider per account.
create or replace function oma_auth_link(p_mode text, p_session text, p_new_session text, p_ttl integer, p_provider text,
  p_subject text, p_handle text, p_name text, p_avatar text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare
  v_current uuid;
  v_owner uuid;
  v_account uuid;
  v_handle text := p_handle;
begin
  if p_mode is null or p_mode not in ('login', 'link')
     or p_provider is null or p_provider not in ('github', 'google', 'x', 'linkedin')
     or p_subject is null or p_subject !~ '^[A-Za-z0-9_.:-]{1,255}$'
     or p_new_session is null or p_new_session !~ '^[0-9a-f]{64}$'
     or p_ttl is null or p_ttl not between 300 and 2592000
     or (p_provider = 'github' and (p_handle is null or p_handle !~ '^[A-Za-z0-9][A-Za-z0-9-]{0,38}$'))
     or (p_provider = 'x' and (p_handle is null or p_handle !~ '^[A-Za-z0-9_]{1,15}$'))
     or length(coalesce(p_name, '')) > 200
     or (p_avatar is not null and (length(p_avatar) > 500 or p_avatar not like 'https://%')) then
    return json_build_object('error', 'bad_identity');
  end if;
  if p_provider in ('google', 'linkedin') then v_handle := null; end if;
  if p_session is not null then
    select account_id into v_current from oma_auth_sessions where id_hash = p_session and expires_at > now();
  end if;
  select account_id into v_owner from oma_identities where provider = p_provider and subject = p_subject for update;

  if p_mode = 'login' then
    if v_owner is null then
      insert into oma_accounts default values returning id into v_account;
      insert into oma_identities (provider, subject, account_id, handle, name, avatar_url)
        values (p_provider, p_subject, v_account, v_handle, p_name, p_avatar);
    else
      v_account := v_owner;
    end if;
  else
    if v_current is null then return json_build_object('error', 'not_signed_in'); end if;
    if p_provider = 'google' then return json_build_object('error', 'not_linkable'); end if;
    if p_provider <> 'github' and not exists (select 1 from oma_identities where account_id = v_current and provider = 'github') then
      return json_build_object('error', 'needs_github');
    end if;
    if v_owner is not null and v_owner <> v_current then
      if p_provider = 'github' or exists (select 1 from oma_identities where account_id = v_owner and provider = 'github') then
        return json_build_object('error', 'linked_elsewhere');
      end if;
      -- the person just proved control of it again: it leaves the account that claimed nothing (deleted if now empty)
      if exists (select 1 from oma_identities where account_id = v_current and provider = p_provider) then
        return json_build_object('error', 'provider_taken');
      end if;
      delete from oma_identities where provider = p_provider and subject = p_subject;
      delete from oma_accounts a where a.id = v_owner and not exists (select 1 from oma_identities i where i.account_id = a.id);
      v_owner := null;
    end if;
    if v_owner is null then
      if exists (select 1 from oma_identities where account_id = v_current and provider = p_provider) then
        return json_build_object('error', 'provider_taken');
      end if;
      insert into oma_identities (provider, subject, account_id, handle, name, avatar_url)
        values (p_provider, p_subject, v_current, v_handle, p_name, p_avatar);
    end if;
    v_account := v_current;
  end if;

  -- GitHub's answer is the authority on who holds a handle now: an older identity still listed under it (renamed since)
  -- stops claiming it.
  if p_provider = 'github' then
    update oma_identities set handle = null, updated_at = now()
      where provider = 'github' and lower(handle) = lower(v_handle) and subject <> p_subject;
  end if;
  update oma_identities set handle = v_handle, name = p_name, avatar_url = p_avatar, updated_at = now()
    where provider = p_provider and subject = p_subject;

  if p_session is not null then delete from oma_auth_sessions where id_hash = p_session; end if;
  delete from oma_auth_sessions where expires_at < now();
  insert into oma_auth_sessions (id_hash, account_id, expires_at) values (p_new_session, v_account, now() + make_interval(secs => p_ttl));
  -- at most 20 live sessions per account; over that, the ones opened with X or LinkedIn (`way`, a column of 038) go first
  delete from oma_auth_sessions where account_id = v_account and id_hash not in (
    select s.id_hash from oma_auth_sessions s where s.account_id = v_account
      order by s.id_hash = p_new_session desc, coalesce(to_jsonb(s)->>'way', '') in ('x', 'linkedin'), s.created_at desc, s.id_hash limit 20);
  return json_build_object('ok', true, 'account', v_account, 'identities', oma_auth_identities(v_account));
end $$;

-- Unlink one provider from the session's account; the last way to log in stays.
create or replace function oma_auth_unlink(p_session text, p_provider text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid; n integer;
begin
  select account_id into v_account from oma_auth_sessions where id_hash = p_session and expires_at > now();
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  if not exists (select 1 from oma_identities where account_id = v_account and provider = p_provider) then
    return json_build_object('error', 'not_linked');
  end if;
  -- one at a time: the logins of the account are held until this is done, whoever else is removing or moving one
  perform 1 from oma_identities where account_id = v_account order by provider for update;
  select count(*) into n from oma_identities where account_id = v_account;
  if n <= 1 then return json_build_object('error', 'last_identity'); end if;
  delete from oma_identities where account_id = v_account and provider = p_provider;
  return json_build_object('ok', true, 'identities', oma_auth_identities(v_account));
end $$;

create or replace function oma_auth_logout(p_id_hash text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  delete from oma_auth_sessions where id_hash = p_id_hash;
  return json_build_object('ok', true);
end $$;

-- What /a/<handle> shows: the X handle and LinkedIn name linked to the account that claims this GitHub handle.
create or replace function oma_auth_social(p_handle text) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  with g as (
    select account_id from oma_identities
    where provider = 'github' and lower(handle) = lower(p_handle)
    order by updated_at desc limit 1
  )
  select json_build_object(
    'x', (select i.handle from oma_identities i join g on i.account_id = g.account_id where i.provider = 'x'),
    'linkedin', (select i.name from oma_identities i join g on i.account_id = g.account_id where i.provider = 'linkedin'))
$$;

revoke all on function oma_auth_identities(uuid) from public, anon, authenticated;
revoke all on function oma_auth_session(text) from public, anon, authenticated;
revoke all on function oma_auth_link(text, text, text, integer, text, text, text, text, text) from public, anon, authenticated;
revoke all on function oma_auth_unlink(text, text) from public, anon, authenticated;
revoke all on function oma_auth_logout(text) from public, anon, authenticated;
revoke all on function oma_auth_social(text) from public, anon, authenticated;
grant execute on function oma_auth_identities(uuid) to service_role;
grant execute on function oma_auth_session(text) to service_role;
grant execute on function oma_auth_link(text, text, text, integer, text, text, text, text, text) to service_role;
grant execute on function oma_auth_unlink(text, text) to service_role;
grant execute on function oma_auth_logout(text) to service_role;
grant execute on function oma_auth_social(text) to service_role;

-- Extend the existing secret-gated dispatcher without replacing any of its current branches (as 029 does).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'auth_session' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'auth_session' then
      return oma_auth_session(a->>'id_hash');
    when 'auth_link' then
      return oma_auth_link(a->>'mode', a->>'session', a->>'new_session', (a->>'ttl')::int, a->>'provider', a->>'subject',
        a->>'handle', a->>'name', a->>'avatar');
    when 'auth_unlink' then
      return oma_auth_unlink(a->>'session', a->>'provider');
    when 'auth_logout' then
      return oma_auth_logout(a->>'id_hash');
    when 'auth_social' then
      return oma_auth_social(a->>'handle');
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
