-- 038: accounts made of an identifier and a password, and the proof asked before a sign-in method is added or removed
-- (lib/passwordcore.ts, lib/passwordauth.ts, app/api/auth/password/[action]/route.ts, app/api/auth/[provider],
-- docs/auth-setup.md). Needs 030_social_login.sql, applied first.
--
-- What it adds (new tables, functions, one column and triggers on tables of 030; branches inserted into oma_api; no row of
-- an existing table is changed and no function of 030 is replaced):
--   oma_passwords         one row per account that has a password: its private identifier (lower case) and the scrypt
--                         record made by the Worker (parameters, salt and hash in one string). Never the password.
--   oma_password_tries    counts of tries, by key: SHA-256 values only, never an address or an identifier in clear
--   oma_password_resets   reset links: the SHA-256 of the token, 30 minutes, once
--   oma_link_proofs       a session that proved who it is and may add one provider: 10 minutes, once
--   oma_github_names      the GitHub user id that first signed in here under a name: a profile stays that id's
--   oma_auth_sessions.way how a session was opened: a provider or the password
-- The identifier is private: only oma_auth_pw_account returns it, for the account's own live session. A profile is
-- still claimed only by a GitHub identity (030); nothing here writes one.
-- Idempotent. Off in practice until the Worker's AUTH_PASSWORDS setting is "1".

-- One transaction: all of this file, or nothing of it.
begin;

do $chk$ begin
  if to_regclass('public.oma_accounts') is null or to_regclass('public.oma_auth_sessions') is null then
    raise exception '038 needs 030_social_login.sql: apply it first';
  end if;
end $chk$;

create table if not exists oma_passwords (
  account_id uuid primary key references oma_accounts(id) on delete cascade,
  identifier text not null unique check (identifier ~ '^[a-z0-9][a-z0-9._-]{2,38}[a-z0-9]$'),
  hash text not null check (hash ~ '^scrypt[$]ln=[0-9]{1,2},r=[0-9]{1,2},p=[0-9]{1,2}[$][A-Za-z0-9_-]{22,86}[$][A-Za-z0-9_-]{43,86}$'),
  created_at timestamptz not null default now(),
  changed_at timestamptz not null default now()
);

create table if not exists oma_password_tries (
  k text primary key check (k ~ '^[a-z]{1,10}:[0-9a-f]{64}$'),
  n integer not null,
  ends_at timestamptz not null
);
create index if not exists oma_password_tries_ends on oma_password_tries (ends_at);

create table if not exists oma_password_resets (
  token_hash text primary key check (token_hash ~ '^[0-9a-f]{64}$'),
  account_id uuid not null references oma_accounts(id) on delete cascade,
  expires_at timestamptz not null
);
create index if not exists oma_password_resets_account on oma_password_resets (account_id);

alter table oma_passwords enable row level security;
alter table oma_password_tries enable row level security;
alter table oma_password_resets enable row level security;
revoke all on oma_passwords, oma_password_tries, oma_password_resets from public, anon, authenticated;

-- 030's oma_auth_link deletes an account left without any linked login when its X or LinkedIn moves to another account.
-- An account that has a password is still somebody's: it stays. Any other deletion of such an account is refused aloud:
-- delete its oma_passwords row first, then the account goes with everything it has.
create or replace function oma_auth_keep_password_account() returns trigger
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if not exists (select 1 from oma_passwords where account_id = old.id) then return old; end if;
  if coalesce(current_setting('oma.link_to', true), '') <> '' then return null; end if;
  raise exception 'this account has a password: delete its row of oma_passwords first';
end $$;
drop trigger if exists oma_accounts_keep_password on oma_accounts;
create trigger oma_accounts_keep_password before delete on oma_accounts
  for each row execute function oma_auth_keep_password_account();

-- How a session was opened: the provider that signed in (030 dates that identity by the same transaction), or what the
-- functions below say: the password, or for a session renewed by linking, what it was before. null: not known.
alter table oma_auth_sessions add column if not exists way text;
create or replace function oma_auth_session_way() returns trigger
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  new.way := coalesce(nullif(current_setting('oma.session_way', true), ''),
    (select provider from oma_identities where account_id = new.account_id and updated_at = now() limit 1));
  return new;
end $$;
drop trigger if exists oma_auth_sessions_way on oma_auth_sessions;
create trigger oma_auth_sessions_way before insert on oma_auth_sessions
  for each row execute function oma_auth_session_way();

-- A GitHub name can be given up and taken by somebody else, and what is credited here is kept by name. The first GitHub
-- user id that signs in under a name keeps it here: another id signs in as usual, but its login carries no name, so it claims
-- no profile and is shown no data kept by name. To give a name to an id, once checked by hand (it counts from that id's next
-- login): update oma_github_names set subject = '<GitHub user id>' where name = '<name, lower case>';
-- Do not delete the row: the next id to log in under the name, whoever it is, would keep it.
create table if not exists oma_github_names (
  name text primary key check (name = lower(name)),
  subject text not null,
  since timestamptz not null default now()
);
alter table oma_github_names enable row level security;
revoke all on oma_github_names from public, anon, authenticated;
-- the names of the GitHub logins already here (none on a first run)
insert into oma_github_names (name, subject) select lower(handle), subject from oma_identities where provider = 'github' and handle is not null
  on conflict (name) do nothing;
create or replace function oma_auth_identity_name() returns trigger
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if new.provider <> 'github' or new.handle is null then return new; end if;
  insert into oma_github_names (name, subject) values (lower(new.handle), new.subject) on conflict (name) do nothing;
  if not exists (select 1 from oma_github_names where name = lower(new.handle) and subject = new.subject) then new.handle := null; end if;
  return new;
end $$;
drop trigger if exists oma_identities_name on oma_identities;
create trigger oma_identities_name before insert or update of handle on oma_identities
  for each row execute function oma_auth_identity_name();

-- Whether this session was opened in the last 15 minutes by a sign-in with one of these providers. 030 dates the session and
-- the identity it signed in with by the same transaction, so equal dates name that identity: a session opened by another
-- provider or the password never counts, nor does one opened by linking a new identity to an open session.
create or replace function oma_auth_recent(p_session text, p_providers text[] default array['github', 'google']) returns boolean
language sql stable security definer set search_path = public, pg_temp as $$
  select exists (
    select 1 from oma_auth_sessions s
      join oma_accounts c on c.id = s.account_id
      join oma_identities i on i.account_id = s.account_id and i.provider = any (p_providers) and i.updated_at = s.created_at
    where s.id_hash = p_session and s.expires_at > now() and s.created_at > now() - interval '15 minutes'
      and (i.linked_at < s.created_at or c.created_at = s.created_at))
$$;

-- An open session is not enough to change who can get in. {"account"} of a live session that either was opened by GitHub or
-- Google under 15 minutes ago, or comes with p_hash, the account's current password record, which the Worker has just checked
-- the typed password against. Else {"error"}. Used here for sign-in methods and by 041 for the email address.
create or replace function oma_auth_who(p_session text, p_hash text) returns json
language plpgsql stable security definer set search_path = public, pg_temp as $$
declare v_account uuid;
begin
  select account_id into v_account from oma_auth_sessions where id_hash = p_session and expires_at > now();
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  if p_hash is not null then
    if not exists (select 1 from oma_passwords where account_id = v_account and hash = p_hash) then return json_build_object('error', 'bad_password'); end if;
  elsif not oma_auth_recent(p_session) then
    return json_build_object('error', 'login_again');
  end if;
  return json_build_object('account', v_account);
end $$;

-- An account made with X or LinkedIn that has neither a password nor GitHub or Google can give no such proof, and could
-- never link GitHub: for it alone, its own sign-in of the last 15 minutes counts.
create or replace function oma_auth_only_social(p_session text) returns boolean
language sql stable security definer set search_path = public, pg_temp as $$
  select oma_auth_recent(p_session, array['x', 'linkedin']) and not exists (
    select 1 from oma_auth_sessions s where s.id_hash = p_session and (
      exists (select 1 from oma_passwords p where p.account_id = s.account_id)
      or exists (select 1 from oma_identities i where i.account_id = s.account_id and i.provider in ('github', 'google'))))
$$;

-- The proof asked before a way to log in is added or removed: oma_auth_who, or that one exception.
create or replace function oma_auth_may(p_session text, p_hash text) returns json
language plpgsql stable security definer set search_path = public, pg_temp as $$
declare w json;
begin
  w := oma_auth_who(p_session, p_hash);
  if w->>'error' = 'login_again' and oma_auth_only_social(p_session) then
    return (select json_build_object('account', account_id) from oma_auth_sessions where id_hash = p_session);
  end if;
  return w;
end $$;

-- What the account page shows next to "Link" and "Unlink": `may` (nothing more is asked now), `password` (it has one to ask for).
create or replace function oma_auth_link_state(p_session text) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object('may', oma_auth_recent(p_session) or oma_auth_only_social(p_session),
    'password', exists (select 1 from oma_passwords p where p.account_id = s.account_id))
  from oma_auth_sessions s where s.id_hash = p_session and s.expires_at > now()
$$;

-- Whoever changes who can get in, or the address told of it, goes one at a time for each account, always in this order: the
-- account's row, its address (041), then the count of messages (oma_mail_new), then its logins and sessions. Returns the
-- session's account once it is held, null when that session is no longer open. p_provider, p_subject: a login about to be linked;
-- the account it may leave is held too, both in the order of their ids. (no key update: opening a session or writing a message for
-- the account does not wait for it.)
create or replace function oma_auth_hold(p_session text, p_provider text default null, p_subject text default null) returns uuid
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid; v_all uuid[];
begin
  select account_id into v_account from oma_auth_sessions where id_hash = p_session and expires_at > now();
  if v_account is null then return null; end if;
  v_all := v_account || array(select account_id from oma_identities where provider = p_provider and subject = p_subject);
  perform 1 from oma_accounts where id = any (v_all) order by id for no key update;
  if to_regclass('public.oma_mail_addresses') is not null then
    perform 1 from oma_mail_addresses where account_id = any (v_all) order by account_id for update;
  end if;
  return (select account_id from oma_auth_sessions where id_hash = p_session and expires_at > now());
end $$;

create table if not exists oma_link_proofs (
  session_hash text primary key references oma_auth_sessions(id_hash) on delete cascade,
  provider text not null check (provider in ('github', 'google', 'x', 'linkedin')),
  expires_at timestamptz not null
);
alter table oma_link_proofs enable row level security;
revoke all on oma_link_proofs from public, anon, authenticated;

-- Before the browser leaves for the provider: the proof, kept for this session and this provider only.
create or replace function oma_auth_link_ask(p_session text, p_hash text, p_provider text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare w json;
begin
  perform oma_auth_hold(p_session);
  w := oma_auth_may(p_session, p_hash);
  if w->>'account' is null then return w; end if;
  insert into oma_link_proofs (session_hash, provider, expires_at) values (p_session, p_provider, now() + interval '10 minutes')
    on conflict (session_hash) do update set provider = excluded.provider, expires_at = excluded.expires_at;
  return json_build_object('ok', true);
end $$;

-- The message that tells an account's confirmed address of a way in added or removed: {"mail", "email"}, {} (no address, or p_day_max
-- null: mail is off, 041 may be missing), {"error"} when the limits leave no room, and then nothing may change. p_anyway: when what is
-- full is only what this account or this address may be sent (3 an hour, 5 a day), it was told that often already: {}, go on.
-- p_from: where the request came from (an HMAC of its network address, never the address), for the limits.
create or replace function oma_auth_notice(p_account uuid, p_day_max integer, p_from text, p_anyway boolean default false) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_email text; v_mailbox text; v_id uuid;
begin
  if p_day_max is null then return '{}'::json; end if;
  select email, mailbox into v_email, v_mailbox from oma_mail_addresses where account_id = p_account and email is not null;
  if v_email is null then return '{}'::json; end if;
  v_id := oma_mail_new('notice', p_account, v_mailbox, p_day_max, null, p_from);
  if v_id is null and p_anyway and (
      (select count(*) from oma_mails where account_id = p_account and kind = 'notice' and state <> 'not_sent' and created_at > now() - interval '1 hour') >= 3
      or (select count(*) from oma_mails where (account_id = p_account or mailbox = v_mailbox) and kind = 'notice' and state <> 'not_sent' and created_at > now() - interval '24 hours') >= 5) then
    return '{}'::json;
  end if;
  if v_id is null then return json_build_object('error', 'rate_limited'); end if;
  return json_build_object('mail', v_id, 'email', v_email);
end $$;

-- After the provider's answer: uses the proof (once, whatever the outcome), then links by 030's rules (oma_auth_link). Once
-- linked, the account's other sessions keep no proof given before.
create or replace function oma_auth_link_add(p_session text, p_new_session text, p_ttl integer, p_provider text, p_subject text,
  p_handle text, p_name text, p_avatar text, p_day_max integer, p_from text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid; v_way text; v_note json := '{}'; r json;
begin
  v_account := oma_auth_hold(p_session, p_provider, p_subject);
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  if p_day_max is not null then perform pg_advisory_xact_lock(hashtext('oma_mail_new')); end if;
  select way into v_way from oma_auth_sessions where id_hash = p_session;
  delete from oma_link_proofs where session_hash = p_session and provider = p_provider and expires_at > now();
  if not found then return json_build_object('error', 'login_again'); end if;
  if not exists (select 1 from oma_identities where account_id = v_account and provider = p_provider and subject = p_subject) then
    v_note := oma_auth_notice(v_account, p_day_max, p_from);
    if v_note->>'error' is not null then return v_note; end if;
  end if;
  perform set_config('oma.link_to', v_account::text || ' ' || p_provider, true);
  perform set_config('oma.session_way', coalesce(v_way, 'none'), true);
  r := oma_auth_link('link', p_session, p_new_session, p_ttl, p_provider, p_subject, p_handle, p_name, p_avatar);
  perform set_config('oma.link_to', '', true);
  perform set_config('oma.session_way', '', true);
  if r->>'ok' is null then
    if v_note->>'mail' is not null then delete from oma_mails where id = (v_note->>'mail')::uuid; end if;
    return r;
  end if;
  delete from oma_link_proofs where session_hash in (select id_hash from oma_auth_sessions where account_id = v_account);
  return (r::jsonb || v_note::jsonb)::json;
end $$;

-- The rule holds in the table itself: an identity enters an account that already existed only through oma_auth_link_add. A
-- new account's own first identity is free (same transaction). 030 may be run again: this stays.
create or replace function oma_auth_identity_added() returns trigger
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if tg_op = 'INSERT' and exists (select 1 from oma_accounts where id = new.account_id and created_at = now()) then return new; end if;
  if coalesce(current_setting('oma.link_to', true), '') = new.account_id::text || ' ' || new.provider then return new; end if;
  raise exception 'a sign-in method is added to an account only after its proof (oma_auth_link_ask)';
end $$;
drop trigger if exists oma_identities_need_proof on oma_identities;
create trigger oma_identities_need_proof before insert or update of provider, subject, account_id on oma_identities
  for each row execute function oma_auth_identity_added();

-- An address asked for and not yet confirmed (041) is dropped when the account's other sessions end: one of them may have asked.
create or replace function oma_auth_forget_pending(p_account uuid) returns void
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if to_regclass('public.oma_mail_addresses') is null then return; end if;
  update oma_mail_addresses set pending = null, pending_mailbox = null, pending_token = null, pending_at = null, pending_until = null, updated_at = now()
    where account_id = p_account and pending is not null;
end $$;

-- Unlinks a provider: the same proof as for adding one. What stays must be able to give that proof again, so the last of
-- GitHub, Google and the password never goes (nor the last login of any kind); the password counts only while passwords are
-- on (p_passwords). The confirmed address is told (unless it was told as often as it may be: removing never waits for that),
-- every other session of the account ends, and an address still waiting for its confirmation is forgotten.
create or replace function oma_auth_link_remove(p_session text, p_hash text, p_provider text, p_passwords boolean, p_day_max integer, p_from text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare w json; v_account uuid; v_pw boolean; v_note json;
begin
  v_account := oma_auth_hold(p_session);
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  if p_day_max is not null then perform pg_advisory_xact_lock(hashtext('oma_mail_new')); end if;
  -- and its logins, which another account may be taking (030)
  perform 1 from oma_identities where account_id = v_account order by provider for update;
  w := oma_auth_may(p_session, p_hash);
  if w->>'account' is null then return w; end if;
  if not exists (select 1 from oma_identities where account_id = v_account and provider = p_provider) then return json_build_object('error', 'not_linked'); end if;
  v_pw := coalesce(p_passwords, false) and exists (select 1 from oma_passwords where account_id = v_account);
  if not v_pw and not exists (select 1 from oma_identities where account_id = v_account and provider <> p_provider) then
    return json_build_object('error', 'last_identity');
  end if;
  if not v_pw and p_provider in ('github', 'google')
     and not exists (select 1 from oma_identities where account_id = v_account and provider <> p_provider and provider in ('github', 'google')) then
    return json_build_object('error', 'last_proof');
  end if;
  v_note := oma_auth_notice(v_account, p_day_max, p_from, true);
  if v_note->>'error' is not null then return v_note; end if;
  perform set_config('oma.unlink_from', v_account::text || ' ' || p_provider, true);
  delete from oma_identities where account_id = v_account and provider = p_provider;
  perform set_config('oma.unlink_from', '', true);
  delete from oma_auth_sessions where account_id = v_account and id_hash <> p_session;
  delete from oma_link_proofs where session_hash = p_session;
  perform oma_auth_forget_pending(v_account);
  return (jsonb_build_object('ok', true) || v_note::jsonb)::json;
end $$;

-- This rule too holds in the table: an identity leaves an account only through oma_auth_link_remove, with its whole account,
-- or when its owner links an X or LinkedIn to another account (030's oma_auth_link; the sessions it had opened end).
create or replace function oma_auth_identity_removed() returns trigger
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if not exists (select 1 from oma_accounts where id = old.account_id and created_at < now()) then return old; end if;
  if coalesce(current_setting('oma.unlink_from', true), '') = old.account_id::text || ' ' || old.provider then return old; end if;
  if old.provider in ('x', 'linkedin') and split_part(coalesce(current_setting('oma.link_to', true), ''), ' ', 2) = old.provider then
    delete from oma_auth_sessions where account_id = old.account_id and way = old.provider;
    return old;
  end if;
  raise exception 'a sign-in method is removed from an account only after its proof (oma_auth_link_remove)';
end $$;
drop trigger if exists oma_identities_need_proof_to_go on oma_identities;
create trigger oma_identities_need_proof_to_go before delete on oma_identities
  for each row execute function oma_auth_identity_removed();

-- "Log out everywhere": ends every session of this one's account, this one included, and drops an address not yet confirmed.
-- Asks for nothing: it only closes. A session opened with X or LinkedIn closes only the ones opened the same way.
create or replace function oma_auth_logout_all(p_session text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid; v_way text;
begin
  v_account := oma_auth_hold(p_session);
  if v_account is null then return json_build_object('ok', false); end if;
  select way into v_way from oma_auth_sessions where id_hash = p_session;
  if v_way in ('x', 'linkedin') then
    delete from oma_auth_sessions where account_id = v_account and way = v_way;
  else
    delete from oma_auth_sessions where account_id = v_account;
    perform oma_auth_forget_pending(v_account);
  end if;
  return json_build_object('ok', true);
end $$;

-- Counts one try under each key {"k", "max", "secs"} (fixed windows, starting at the first try). Returns 0 when every
-- count is within its limit, else the seconds until the longest full window ends; a refused try is not counted, so
-- trying again while refused never makes the wait longer. Keys are taken in order, so two calls never deadlock.
create or replace function oma_auth_pw_take(p_limits json) returns integer
language plpgsql security definer set search_path = public, pg_temp as $$
declare l record; v_n integer; v_ends timestamptz; v_wait integer := 0; v_keys text[] := '{}';
begin
  for l in select x->>'k' as k, (x->>'max')::int as mx, (x->>'secs')::int as secs from json_array_elements(p_limits) x order by 1 loop
    if l.k is null or l.k !~ '^[a-z]{1,10}:[0-9a-f]{64}$' or l.mx is null or l.mx < 1 or l.secs is null or l.secs not between 1 and 86400 then
      raise exception 'bad limit';
    end if;
    insert into oma_password_tries as t (k, n, ends_at) values (l.k, 1, now() + make_interval(secs => l.secs))
      on conflict (k) do update set
        n = case when t.ends_at <= now() then 1 else t.n + 1 end,
        ends_at = case when t.ends_at <= now() then excluded.ends_at else t.ends_at end
      returning n, ends_at into v_n, v_ends;
    v_keys := v_keys || l.k;
    if v_n > l.mx then v_wait := greatest(v_wait, ceil(extract(epoch from v_ends - now()))::int, 1); end if;
  end loop;
  if v_wait > 0 then
    update oma_password_tries set n = n - 1 where k = any (v_keys);
  end if;
  if random() < 0.02 then
    delete from oma_password_tries where k in (select k from oma_password_tries where ends_at < now() - interval '1 hour' limit 500 for update skip locked);
  end if;
  return v_wait;
end $$;

-- Replaces p_old (when given) by a new session of the account, at most 20 live ones, chosen as oma_auth_link does.
create or replace function oma_auth_pw_session(p_account uuid, p_old text, p_new text, p_ttl integer) returns void
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if p_new is null or p_new !~ '^[0-9a-f]{64}$' or p_ttl is null or p_ttl not between 300 and 2592000 then
    raise exception 'bad session';
  end if;
  if p_old is not null then delete from oma_auth_sessions where id_hash = p_old; end if;
  delete from oma_auth_sessions where expires_at < now();
  perform set_config('oma.session_way', 'password', true);
  insert into oma_auth_sessions (id_hash, account_id, expires_at) values (p_new, p_account, now() + make_interval(secs => p_ttl));
  perform set_config('oma.session_way', '', true);
  delete from oma_auth_sessions where account_id = p_account and id_hash not in (
    select id_hash from oma_auth_sessions where account_id = p_account
      order by id_hash = p_new desc, coalesce(way, '') in ('x', 'linkedin'), created_at desc, id_hash limit 20);
end $$;

-- Before any hashing: counts the try, then gives the stored record (null: no such identifier; the Worker then hashes
-- against a dummy record, so the answer and its time are the same).
create or replace function oma_auth_pw_begin(p_identifier text, p_limits json) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_wait integer;
begin
  v_wait := oma_auth_pw_take(p_limits);
  if v_wait > 0 then return json_build_object('error', 'rate_limited', 'retry_after', v_wait); end if;
  return json_build_object('ok', true, 'hash', (select hash from oma_passwords where identifier = p_identifier));
end $$;

-- After a correct password: a new session, and the tries of this sign-in given back. p_hash is the record that was
-- checked: when the password changed in between, nothing is opened. p_rehash (optional): the same password under newer
-- parameters.
create or replace function oma_auth_pw_finish(p_identifier text, p_hash text, p_rehash text, p_session text, p_new_session text,
  p_ttl integer, p_clear json, p_back json) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid;
begin
  select account_id into v_account from oma_passwords where identifier = p_identifier and hash = p_hash for update;
  if v_account is null then return json_build_object('error', 'bad_login'); end if;
  if p_rehash is not null then update oma_passwords set hash = p_rehash where account_id = v_account; end if;
  delete from oma_password_tries where k in (select json_array_elements_text(coalesce(p_clear, '[]'::json)));
  update oma_password_tries set n = greatest(n - 1, 0) where k in (select json_array_elements_text(coalesce(p_back, '[]'::json)));
  perform oma_auth_pw_session(v_account, p_session, p_new_session, p_ttl);
  return json_build_object('ok', true, 'account', v_account);
end $$;

-- A new account with an identifier and a password (p_add_to null), or a password added to the account of a live session
-- (p_add_to): that session must have given the proof above, so a forgotten open browser is not enough to add a way in. Its
-- other sessions then end, with any proof they had given.
create or replace function oma_auth_pw_create(p_add_to text, p_identifier text, p_hash text, p_session text, p_new_session text, p_ttl integer,
  p_day_max integer default null, p_from text default null)
returns json language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid; v_note json := '{}';
begin
  if p_add_to is not null then
    v_account := oma_auth_hold(p_add_to);
    if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
    -- a password is a sign-in method too: the same proof, or it would be a way round it
    if oma_auth_may(p_add_to, null)->>'account' is null then return json_build_object('error', 'login_again'); end if;
    if exists (select 1 from oma_passwords where account_id = v_account) then return json_build_object('error', 'has_password'); end if;
  end if;
  if exists (select 1 from oma_passwords where identifier = p_identifier) then return json_build_object('error', 'identifier_taken'); end if;
  -- a GitHub handle linked here belongs to its owner: only the account that linked it may use it as its identifier
  if exists (select 1 from oma_identities where provider = 'github' and lower(handle) = p_identifier and account_id is distinct from v_account) then
    return json_build_object('error', 'identifier_known');
  end if;
  if p_add_to is not null then
    v_note := oma_auth_notice(v_account, p_day_max, p_from);
    if v_note->>'error' is not null then return v_note; end if;
  end if;
  begin
    if v_account is null then insert into oma_accounts default values returning id into v_account; end if;
    insert into oma_passwords (account_id, identifier, hash) values (v_account, p_identifier, p_hash);
  exception when unique_violation then
    if v_note->>'mail' is not null then delete from oma_mails where id = (v_note->>'mail')::uuid; end if;
    return json_build_object('error', 'identifier_taken');
  end;
  if p_add_to is not null then delete from oma_auth_sessions where account_id = v_account; end if;
  perform oma_auth_pw_session(v_account, coalesce(p_add_to, p_session), p_new_session, p_ttl);
  return (jsonb_build_object('ok', true, 'account', v_account) || v_note::jsonb)::json;
end $$;

-- What the account page shows of the password, for a live session only: the identifier, and whether the session is fresh
-- enough to add one. p_hash true (the change form): the stored record too.
create or replace function oma_auth_pw_account(p_session text, p_with_hash boolean) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select coalesce((
    select json_build_object('ok', true, 'account', s.account_id, 'identifier', p.identifier, 'changed_at', p.changed_at,
      'fresh', oma_auth_recent(p_session) or oma_auth_only_social(p_session), 'hash', case when p_with_hash then p.hash end)
    from oma_auth_sessions s left join oma_passwords p on p.account_id = s.account_id
    where s.id_hash = p_session and s.expires_at > now()), json_build_object('error', 'not_signed_in'))
$$;

-- A new password for the account of a live session, whose current record p_hash the Worker has just checked. Every other
-- session of the account ends, this one is replaced, and unused reset links stop working.
create or replace function oma_auth_pw_change(p_session text, p_hash text, p_new_hash text, p_new_session text, p_ttl integer) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid;
begin
  v_account := oma_auth_hold(p_session);
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  update oma_passwords set hash = p_new_hash, changed_at = now() where account_id = v_account and hash = p_hash;
  if not found then return json_build_object('error', 'bad_password'); end if;
  delete from oma_auth_sessions where account_id = v_account;
  delete from oma_password_resets where account_id = v_account;
  perform oma_auth_pw_session(v_account, null, p_new_session, p_ttl);
  return json_build_object('ok', true, 'account', v_account);
end $$;

-- A reset link for an identifier: stores the token's SHA-256 and names the account, for the Worker only (the visitor gets
-- the same answer whether the identifier exists or not). At most 3 live links per account; p_known, a browser that signed in
-- to this account before, replaces the oldest instead of being refused.
create or replace function oma_auth_pw_forgot(p_identifier text, p_token_hash text, p_limits json, p_known boolean default false) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid; v_wait integer;
begin
  v_wait := oma_auth_pw_take(p_limits);
  if v_wait > 0 then return json_build_object('error', 'rate_limited', 'retry_after', v_wait); end if;
  delete from oma_password_resets where expires_at < now();
  select account_id into v_account from oma_passwords where identifier = p_identifier;
  if p_known and (select count(*) from oma_password_resets where account_id = v_account) >= 3 then
    delete from oma_password_resets where token_hash = (select token_hash from oma_password_resets where account_id = v_account order by expires_at limit 1);
  end if;
  if v_account is not null and (select count(*) from oma_password_resets where account_id = v_account) < 3 then
    insert into oma_password_resets (token_hash, account_id, expires_at) values (p_token_hash, v_account, now() + interval '30 minutes');
  else
    v_account := null;
  end if;
  return json_build_object('ok', true, 'account', v_account);
end $$;

-- The reset link used: the new password, every session of the account ended, every link of it spent, a new session.
create or replace function oma_auth_pw_reset(p_token_hash text, p_new_hash text, p_new_session text, p_ttl integer) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid;
begin
  select account_id into v_account from oma_password_resets where token_hash = p_token_hash and expires_at > now();
  perform 1 from oma_accounts where id = v_account for no key update;
  delete from oma_password_resets where token_hash = p_token_hash and expires_at > now() returning account_id into v_account;
  if v_account is null then return json_build_object('error', 'reset_invalid'); end if;
  update oma_passwords set hash = p_new_hash, changed_at = now() where account_id = v_account;
  if not found then return json_build_object('error', 'reset_invalid'); end if;
  delete from oma_password_resets where account_id = v_account;
  delete from oma_auth_sessions where account_id = v_account;
  perform oma_auth_pw_session(v_account, null, p_new_session, p_ttl);
  return json_build_object('ok', true, 'account', v_account);
end $$;

do $grants$
declare f text;
begin
  foreach f in array array[
    'oma_auth_recent(text, text[])', 'oma_auth_who(text, text)', 'oma_auth_only_social(text)', 'oma_auth_link_state(text)',
    'oma_auth_hold(text, text, text)', 'oma_auth_forget_pending(uuid)', 'oma_auth_link_ask(text, text, text)', 'oma_auth_notice(uuid, integer, text, boolean)', 'oma_auth_identity_added()',
    'oma_auth_link_add(text, text, integer, text, text, text, text, text, integer, text)', 'oma_auth_may(text, text)',
    'oma_auth_link_remove(text, text, text, boolean, integer, text)', 'oma_auth_identity_removed()', 'oma_auth_identity_name()',
    'oma_auth_session_way()', 'oma_auth_logout_all(text)',
    'oma_auth_keep_password_account()', 'oma_auth_pw_take(json)', 'oma_auth_pw_session(uuid, text, text, integer)',
    'oma_auth_pw_begin(text, json)', 'oma_auth_pw_finish(text, text, text, text, text, integer, json, json)',
    'oma_auth_pw_create(text, text, text, text, text, integer, integer, text)', 'oma_auth_pw_account(text, boolean)',
    'oma_auth_pw_change(text, text, text, text, integer)', 'oma_auth_pw_forgot(text, text, json, boolean)',
    'oma_auth_pw_reset(text, text, text, integer)'] loop
    execute format('revoke all on function %s from public, anon, authenticated', f);
    execute format('grant execute on function %s to service_role', f);
  end loop;
end $grants$;

-- Extend the existing secret-gated dispatcher without replacing any of its current branches (as 029 and 030 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'auth_pw_begin' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'auth_pw_begin' then
      return oma_auth_pw_begin(a->>'identifier', a->'limits');
    when 'auth_pw_finish' then
      return oma_auth_pw_finish(a->>'identifier', a->>'hash', a->>'rehash', a->>'session', a->>'new_session', (a->>'ttl')::int,
        a->'clear', a->'back');
    when 'auth_pw_create' then
      return oma_auth_pw_create(a->>'add_to', a->>'identifier', a->>'hash', a->>'session', a->>'new_session', (a->>'ttl')::int,
        (a->>'day_max')::int, a->>'from');
    when 'auth_link_state' then
      return oma_auth_link_state(a->>'session');
    when 'auth_link_ask' then
      return oma_auth_link_ask(a->>'session', a->>'hash', a->>'provider');
    when 'auth_link_add' then
      return oma_auth_link_add(a->>'session', a->>'new_session', (a->>'ttl')::int, a->>'provider', a->>'subject', a->>'handle',
        a->>'name', a->>'avatar', (a->>'day_max')::int, a->>'from');
    when 'auth_pw_account' then
      return oma_auth_pw_account(a->>'session', coalesce((a->>'with_hash')::boolean, false));
    when 'auth_pw_change' then
      return oma_auth_pw_change(a->>'session', a->>'hash', a->>'new_hash', a->>'new_session', (a->>'ttl')::int);
    when 'auth_pw_forgot' then
      return oma_auth_pw_forgot(a->>'identifier', a->>'token_hash', a->'limits', coalesce((a->>'known')::boolean, false));
    when 'auth_pw_reset' then
      return oma_auth_pw_reset(a->>'token_hash', a->>'new_hash', a->>'new_session', (a->>'ttl')::int);
    when 'auth_link_remove' then
      return oma_auth_link_remove(a->>'session', a->>'hash', a->>'provider', (a->>'passwords')::boolean, (a->>'day_max')::int, a->>'from');
    when 'auth_logout_all' then
      return oma_auth_logout_all(a->>'session');
    when 'auth_pw_take' then
      return json_build_object('wait', oma_auth_pw_take(a->'limits'));
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
