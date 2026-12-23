-- 041: the emails of accounts (lib/accountmail.ts, lib/mailcore.ts, docs/account-mail.md). Needs 030_social_login.sql and
-- 038_password_login.sql, applied first (order: 030, 038, 041).
--
-- What it adds (new tables and functions only; its branches are inserted into oma_api, nothing else touched):
--   oma_mail_addresses  an account's address: `email` confirmed, `pending` not yet; the confirmation token (SHA-256,
--                       once, short-lived); whether it asked for the "proof accepted" emails, and how far they got
--   oma_mails           one row per message: kind, outcome, and for the limits the SHA-256 of the mailbox. Never an
--                       address, a text or a link; where it was asked from only as an HMAC, for 24 hours. Kept 30 days (180 for the ones with an unsubscribe link)
--   oma_mail_items      one row per receipt number told, or waiting to be told: "once per proof" is its primary key
-- Adding, changing or removing an address needs more than an open session (oma_auth_who): the account's password, or a
-- GitHub or Google sign-in of the last 15 minutes. The confirmed address is told first.
-- Points, credits and profiles are neither read nor written. Addresses are read by their account's owner only
-- (oma_mail_state). Idempotent. Not applied: the site answers "unavailable" and sends nothing.

-- One transaction: all of this file, or nothing of it.
begin;

do $chk$ begin
  if to_regclass('public.oma_auth_sessions') is null or to_regclass('public.oma_passwords') is null then
    raise exception '041 needs 030_social_login.sql and 038_password_login.sql: apply them first';
  end if;
end $chk$;

create table if not exists oma_mail_addresses (
  account_id uuid primary key references oma_accounts(id) on delete cascade,
  email text check (email is null or (length(email) between 3 and 254 and email ~ '^[^[:space:]@]+@[^[:space:]@]+$')),
  mailbox text check (mailbox is null or mailbox ~ '^[0-9a-f]{64}$'),
  confirmed_at timestamptz,
  pending text check (pending is null or (length(pending) between 3 and 254 and pending ~ '^[^[:space:]@]+@[^[:space:]@]+$')),
  pending_mailbox text check (pending_mailbox is null or pending_mailbox ~ '^[0-9a-f]{64}$'),
  pending_token text unique check (pending_token is null or pending_token ~ '^[0-9a-f]{64}$'),
  pending_at timestamptz,
  pending_until timestamptz,
  accepted boolean not null default false,
  accepted_since timestamptz,
  read_to timestamptz,
  next_at timestamptz,
  leased_until timestamptz,
  updated_at timestamptz not null default now(),
  check (not accepted or (email is not null and accepted_since is not null and read_to is not null and next_at is not null))
);
create index if not exists oma_mail_addresses_due on oma_mail_addresses (next_at) where accepted;

create table if not exists oma_mails (
  id uuid primary key default gen_random_uuid(),
  account_id uuid references oma_accounts(id) on delete set null,
  kind text not null check (kind in ('confirm', 'reset', 'notice', 'accepted', 'alert')),
  mailbox text not null check (mailbox ~ '^[0-9a-f]{64}$'),
  state text not null default 'sending' check (state in ('sending', 'sent', 'not_sent', 'bad_address', 'unknown')),
  code text check (code is null or length(code) <= 60),
  known boolean not null default false,   -- asked from a browser that signed in to this account before: counted apart
  origin text check (origin is null or origin ~ '^[0-9a-f]{64}$'),   -- an HMAC of the network address that asked, for 24 hours
  net text check (net is null or net ~ '^[0-9a-f]{64}$'),   -- the same of its IPv6 /48; null for the others
  unsub text unique check (unsub is null or unsub ~ '^[0-9a-f]{64}$'),
  created_at timestamptz not null default now(),
  done_at timestamptz
);
create index if not exists oma_mails_created on oma_mails (created_at);
create index if not exists oma_mails_account on oma_mails (account_id, kind, created_at);
create index if not exists oma_mails_origin on oma_mails (origin, kind, created_at) where origin is not null;
create index if not exists oma_mails_net on oma_mails (net, kind, created_at) where net is not null;
create index if not exists oma_mails_mailbox on oma_mails (mailbox, kind, created_at);

create table if not exists oma_mail_items (
  seq bigint primary key check (seq > 0),
  account_id uuid not null references oma_accounts(id) on delete cascade,
  path text not null check (length(path) <= 300),
  on_main boolean not null,
  mail_id uuid,               -- the message it is in; null: waiting for the next one
  created_at timestamptz not null default now()
);
create index if not exists oma_mail_items_waiting on oma_mail_items (account_id, seq) where mail_id is null;
create index if not exists oma_mail_items_mail on oma_mail_items (mail_id) where mail_id is not null;

alter table oma_mail_addresses enable row level security;
alter table oma_mails enable row level security;
alter table oma_mail_items enable row level security;
revoke all on oma_mail_addresses, oma_mails, oma_mail_items from public, anon, authenticated;

-- A new message, if every limit leaves room; null: not now. One caller at a time, so the counts are exact.
--   per account:  confirm 3 an hour and 6 a day; reset and notice the same; accepted 4 a day by its 6 hours
--   per mailbox (all accounts together): 5 a day of each kind, so nobody can be flooded through many accounts, and
--                 confirmations asked by somebody else never use up a person's resets. An account over 7 days old may still
--                 send a confirmation when 5 are gone, up to 8
--   per place asked from (p_from): 20 a day of each kind, and 3 confirmations a day to one mailbox; 40 a day of each kind for
--                 an IPv6 /48. p_from is the HMAC of the address, then for IPv6 "/" and the HMAC of its /48
--   in all, of p_day_max in 24 hours: each kind has its own share and uses no other: notices 30%, confirmations 25%, resets 25%,
--                 "accepted" 20%. An account under 7 days old stops at half of a share, a reset asked from a browser that is not
--                 known at three quarters of it: the rest stays for the others
-- p_known (resets): asked from a browser that signed in to this account before. It has counts of its own, so nobody else's
-- requests can stop it. A message the service refused at the door (not_sent) reached nobody and does not count.
create or replace function oma_mail_share(p_kind text, p_day_max integer) returns integer
language sql immutable set search_path = public, pg_temp as $$
  select case p_kind when 'notice' then ceil(p_day_max * 0.3)::int when 'confirm' then floor(p_day_max * 0.25)::int when 'accepted' then floor(p_day_max * 0.2)::int
    when 'reset' then p_day_max - ceil(p_day_max * 0.3)::int - floor(p_day_max * 0.25)::int - floor(p_day_max * 0.2)::int else 0 end
$$;

create or replace function oma_mail_new(p_kind text, p_account uuid, p_mailbox text, p_day_max integer, p_unsub text,
  p_from text default null, p_known boolean default false) returns uuid
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_id uuid; v_max integer; v_box integer := 5; d timestamptz := now() - interval '24 hours';
  v_from text := nullif(split_part(p_from, '/', 1), ''); v_net text := nullif(split_part(p_from, '/', 2), '');
begin
  if p_day_max is null or p_day_max < 1 then return null; end if;
  v_max := oma_mail_share(p_kind, p_day_max);
  if not exists (select 1 from oma_accounts where id = p_account and created_at < now() - interval '7 days') then v_max := ceil(v_max * 0.5);
  elsif p_kind = 'reset' and not p_known then v_max := ceil(v_max * 0.75);
  elsif p_kind = 'confirm' then v_box := 8; end if;
  perform pg_advisory_xact_lock(hashtext('oma_mail_new'));
  update oma_mails set origin = null, net = null where (origin is not null or net is not null) and created_at < d;
  if (select count(*) from oma_mails where created_at > d and state <> 'not_sent' and kind = p_kind) >= v_max
     or (select count(*) from oma_mails where mailbox = p_mailbox and kind = p_kind and known = p_known and created_at > d and state <> 'not_sent') >= v_box
     or (select count(*) from oma_mails where account_id = p_account and kind = p_kind and known = p_known and created_at > d and state <> 'not_sent') >= 6
     or (p_kind <> 'accepted' and (
         (select count(*) from oma_mails where account_id = p_account and kind = p_kind and known = p_known and created_at > now() - interval '1 hour' and state <> 'not_sent') >= 3
         or (select count(*) from oma_mails where origin is not distinct from v_from and kind = p_kind and known = p_known and created_at > d and state <> 'not_sent') >= 20
         or (v_net is not null and (select count(*) from oma_mails where net = v_net and kind = p_kind and known = p_known and created_at > d and state <> 'not_sent') >= 40)))
     or (p_kind = 'confirm' and
         (select count(*) from oma_mails where origin is not distinct from v_from and mailbox = p_mailbox and kind = p_kind and created_at > d and state <> 'not_sent') >= 3) then
    return null;
  end if;
  insert into oma_mails (kind, account_id, mailbox, unsub, origin, net, known) values (p_kind, p_account, p_mailbox, p_unsub, v_from, v_net, p_known) returning id into v_id;
  return v_id;
end $$;

-- How the day's messages stand, of no account in particular: `ok`, a reset can still leave; `used` of p_day_max; and, once in
-- 24 hours when one of the four shares is 80% used and p_mailbox is given, `alert`: a message to the site itself.
create or replace function oma_mail_room(p_day_max integer, p_mailbox text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare n integer; v_resets integer; v_high boolean; v_id uuid;
begin
  select coalesce(sum(c), 0), coalesce(sum(c) filter (where kind = 'reset'), 0), coalesce(bool_or(c >= oma_mail_share(kind, p_day_max) * 0.8), false) into n, v_resets, v_high
    from (select kind, count(*) c from oma_mails where created_at > now() - interval '24 hours' and state <> 'not_sent' and kind <> 'alert' group by kind) k;
  if v_high and p_mailbox is not null then
    perform pg_advisory_xact_lock(hashtext('oma_mail_new'));
    if not exists (select 1 from oma_mails where kind = 'alert' and created_at > now() - interval '24 hours') then
      insert into oma_mails (kind, mailbox) values ('alert', p_mailbox) returning id into v_id;
    end if;
  end if;
  return json_build_object('ok', v_resets < oma_mail_share('reset', p_day_max), 'used', n, 'high', v_high, 'alert', v_id);
end $$;

-- Keeps an unconfirmed address and its confirmation token (a new one replaces the older). The confirmed address, if
-- any, stays in use until the new one is confirmed, and gets a message of its own, which the Worker sends first:
-- {"ok", "mail", "notice", "old"}; {"ok", "mail"} without one; {"ok"} already confirmed; {"error"}.
create or replace function oma_mail_save(p_session text, p_hash text, p_email text, p_mailbox text, p_token text, p_ttl integer, p_day_max integer, p_from text default null) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare w json; v_account uuid; a oma_mail_addresses; v_id uuid; v_notice uuid;
begin
  if p_ttl is null or p_ttl not between 300 and 172800 or p_email is null or p_mailbox is null or p_token is null then
    return json_build_object('error', 'bad_request');
  end if;
  perform oma_auth_hold(p_session);   -- first, so that nothing changes between the proof and what it allows
  w := oma_auth_who(p_session, p_hash);
  if w->>'account' is null then return w; end if;
  v_account := (w->>'account')::uuid;
  select * into a from oma_mail_addresses where account_id = v_account for update;
  if a.email = p_email then
    update oma_mail_addresses set pending = null, pending_mailbox = null, pending_token = null, pending_at = null, pending_until = null, updated_at = now()
      where account_id = v_account;
    return json_build_object('ok', true);
  end if;
  v_id := oma_mail_new('confirm', v_account, p_mailbox, p_day_max, null, p_from);
  if v_id is null then return json_build_object('error', 'rate_limited'); end if;
  if a.email is not null then
    v_notice := oma_mail_new('notice', v_account, a.mailbox, p_day_max, null, p_from);
    if v_notice is null then
      delete from oma_mails where id = v_id;
      return json_build_object('error', 'rate_limited');
    end if;
  end if;
  insert into oma_mail_addresses (account_id, pending, pending_mailbox, pending_token, pending_at, pending_until)
    values (v_account, p_email, p_mailbox, p_token, now(), now() + make_interval(secs => p_ttl))
  on conflict (account_id) do update set pending = excluded.pending, pending_mailbox = excluded.pending_mailbox,
    pending_token = excluded.pending_token, pending_at = excluded.pending_at, pending_until = excluded.pending_until, updated_at = now();
  return json_build_object('ok', true, 'mail', v_id, 'notice', v_notice, 'old', a.email);
end $$;

-- Uses a confirmation token: once, only before its end, and not if the account's password was set or changed since the
-- address was asked for (so changing the password is enough to stop a change somebody else asked for). A reset link sent to
-- the address before it stops working.
create or replace function oma_mail_confirm(p_token text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid;
begin
  perform 1 from oma_accounts where id = (select account_id from oma_mail_addresses where pending_token = p_token) for no key update;
  update oma_mail_addresses a set email = pending, mailbox = pending_mailbox, confirmed_at = now(),
      pending = null, pending_mailbox = null, pending_token = null, pending_at = null, pending_until = null, updated_at = now()
    where pending_token = p_token and pending_until > now()
      and not exists (select 1 from oma_passwords p where p.account_id = a.account_id and p.changed_at > a.pending_at)
    returning account_id into v_account;
  if v_account is null then return json_build_object('ok', false); end if;
  delete from oma_password_resets where account_id = v_account;
  return json_build_object('ok', true);
end $$;

-- A reset message to the account's confirmed address: {"mail", "email"}, or {} (no such address, or a limit).
create or replace function oma_mail_reset(p_account uuid, p_day_max integer, p_from text default null, p_known boolean default false) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare a oma_mail_addresses; v_id uuid;
begin
  select * into a from oma_mail_addresses where account_id = p_account and email is not null;
  if not found then return '{}'::json; end if;
  v_id := oma_mail_new('reset', p_account, a.mailbox, p_day_max, null, p_from, p_known);
  if v_id is null then return '{}'::json; end if;
  return json_build_object('mail', v_id, 'email', a.email);
end $$;

-- What became of a message. Only not_sent (refused at the door) puts its proofs back for a later message; an unknown
-- outcome does not: better one message lost than the same one twice.
create or replace function oma_mail_done(p_mail uuid, p_outcome text, p_code text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare m oma_mails;
begin
  if p_outcome is null or p_outcome not in ('sent', 'not_sent', 'bad_address', 'unknown') then return json_build_object('error', 'bad_request'); end if;
  update oma_mails set state = p_outcome, code = left(p_code, 60), done_at = now() where id = p_mail and state = 'sending' returning * into m;
  if not found then return json_build_object('ok', false); end if;
  if m.kind = 'accepted' and p_outcome = 'not_sent' then
    update oma_mail_items set mail_id = null where mail_id = m.id;
    update oma_mail_addresses set next_at = now() + interval '30 minutes' where account_id = m.account_id and accepted;
  elsif m.kind = 'accepted' and p_outcome = 'bad_address' then
    perform oma_mail_accepted(m.account_id, false);
  end if;
  return json_build_object('ok', true);
end $$;

-- What the account page shows its owner, for a live session only: the address, and what changing it takes (`recent`: nothing
-- more now; `password`: the account has one; `signin`: it has a GitHub or Google login to sign in again with). A session opened
-- another way than with GitHub, Google or the password is given its first letter and domain only (`hidden`).
create or replace function oma_mail_state(p_session text) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object('email', case when s.way in ('github', 'google', 'password') then m.email else regexp_replace(m.email, '^(.)[^@]*', '\1***') end,
    'pending', case when m.pending_until > now() then case when s.way in ('github', 'google', 'password') then m.pending else regexp_replace(m.pending, '^(.)[^@]*', '\1***') end end,
    'hidden', coalesce(s.way, '') not in ('github', 'google', 'password'), 'accepted', coalesce(m.accepted, false),
    'recent', oma_auth_recent(p_session), 'password', exists (select 1 from oma_passwords p where p.account_id = s.account_id),
    'signin', exists (select 1 from oma_identities i where i.account_id = s.account_id and i.provider in ('github', 'google')))
  from oma_auth_sessions s left join oma_mail_addresses m on m.account_id = s.account_id
  where s.id_hash = p_session and s.expires_at > now()
$$;

-- "Tell me when my proofs are accepted", on or off. On needs a confirmed address and a GitHub login linked (proofs are
-- found by that handle), and starts now: nothing older is ever told. Off forgets the proofs still waiting.
create or replace function oma_mail_accepted(p_account uuid, p_on boolean) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if p_on is null then return json_build_object('error', 'bad_request'); end if;
  if not p_on then
    update oma_mail_addresses set accepted = false, leased_until = null, updated_at = now() where account_id = p_account and accepted;
    delete from oma_mail_items where account_id = p_account and mail_id is null;
    return json_build_object('ok', true);
  end if;
  if not exists (select 1 from oma_mail_addresses where account_id = p_account and email is not null) then return json_build_object('error', 'no_address'); end if;
  if not exists (select 1 from oma_identities where account_id = p_account and provider = 'github' and handle is not null) then
    return json_build_object('error', 'needs_github');
  end if;
  update oma_mail_addresses set accepted = true, accepted_since = now(), read_to = now(), next_at = now(), leased_until = null, updated_at = now()
    where account_id = p_account and not accepted;
  return json_build_object('ok', true);
end $$;

-- Forgets the account's address, confirmed or not. A confirmed one is told first: without p_notice this opens that
-- message ({"mail", "email"}) and removes nothing; with it, removes the address once that message has left.
create or replace function oma_mail_remove(p_session text, p_hash text, p_notice uuid, p_day_max integer, p_from text default null) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare w json; v_account uuid; a oma_mail_addresses; v_id uuid;
begin
  perform oma_auth_hold(p_session);   -- first, so that nothing changes between the proof and what it allows
  w := oma_auth_who(p_session, p_hash);
  if w->>'account' is null then return w; end if;
  v_account := (w->>'account')::uuid;
  select * into a from oma_mail_addresses where account_id = v_account for update;
  if a.email is not null and p_notice is null then
    v_id := oma_mail_new('notice', v_account, a.mailbox, p_day_max, null, p_from);
    if v_id is null then return json_build_object('error', 'rate_limited'); end if;
    return json_build_object('mail', v_id, 'email', a.email);
  elsif a.email is not null and not exists (select 1 from oma_mails where id = p_notice and account_id = v_account and kind = 'notice'
      and mailbox = a.mailbox and state in ('sent', 'bad_address') and created_at > now() - interval '10 minutes') then
    return json_build_object('error', 'not_told');
  end if;
  perform oma_mail_accepted(v_account, false);
  delete from oma_mail_addresses where account_id = v_account;
  delete from oma_password_resets where account_id = v_account;  -- a link already sent there opens nothing any more
  return json_build_object('ok', true);
end $$;

-- A message's unsubscribe link: turns the "accepted" emails off. The same link again is ok too, and changes nothing.
create or replace function oma_mail_unsubscribe(p_token text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid; v_found boolean;
begin
  select account_id, true into v_account, v_found from oma_mails where unsub = p_token;
  if v_account is not null then perform oma_mail_accepted(v_account, false); end if;
  return json_build_object('ok', coalesce(v_found, false));
end $$;

-- The accounts to look at now, each lent to this run for 30 minutes (another run skips them), longest waiting first.
create or replace function oma_mail_due(p_limit integer) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare r json;
begin
  update oma_mails set state = 'unknown', done_at = now() where state = 'sending' and created_at < now() - interval '1 hour';
  delete from oma_mails where created_at < now() - case when unsub is null then interval '30 days' else interval '180 days' end;
  with due as (
    select a.account_id, i.handle from oma_mail_addresses a
      join oma_identities i on i.account_id = a.account_id and i.provider = 'github' and i.handle is not null
    where a.accepted and a.next_at <= now() and (a.leased_until is null or a.leased_until <= now())
    order by a.next_at limit least(greatest(coalesce(p_limit, 0), 0), 200) for update of a skip locked
  ), lent as (
    update oma_mail_addresses a set leased_until = now() + interval '30 minutes' from due where a.account_id = due.account_id
    returning a.account_id, due.handle, a.accepted_since, a.read_to, a.next_at
  )
  select coalesce(json_agg(json_build_object('account', account_id, 'handle', handle, 'since', accepted_since, 'cursor', read_to) order by next_at), '[]'::json)
    into r from lent;
  return r;
end $$;

-- Takes one lent account's newly credited proofs and, if any is waiting and the limits allow, opens one message with
-- all of them: {"mail", "email", "total", "items" (the first 20)}, else {"waiting"}. Ends the loan; without one: {}.
create or replace function oma_mail_take(p_account uuid, p_items json, p_cursor timestamptz, p_unsub text, p_day_max integer) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare a oma_mail_addresses; v_waiting integer; v_id uuid; v_items json;
begin
  if p_cursor is null or p_unsub is null then return json_build_object('error', 'bad_request'); end if;
  select * into a from oma_mail_addresses where account_id = p_account for update;
  if not found or not a.accepted or a.leased_until is null or a.leased_until <= now() then return '{}'::json; end if;
  insert into oma_mail_items (seq, account_id, path, on_main)
    select distinct on (x.seq) x.seq, p_account, x.path, x.on_main
    from json_to_recordset(coalesce(p_items, '[]'::json)) as x(seq bigint, path text, on_main boolean) order by x.seq
  on conflict (seq) do nothing;
  select count(*) into v_waiting from oma_mail_items where account_id = p_account and mail_id is null;
  if v_waiting > 0 then v_id := oma_mail_new('accepted', p_account, a.mailbox, p_day_max, p_unsub); end if;
  update oma_mail_addresses set leased_until = null, read_to = greatest(read_to, least(p_cursor, now())),
      next_at = now() + case when v_id is not null then interval '6 hours' when v_waiting > 0 then interval '30 minutes' else interval '10 minutes' end
    where account_id = p_account;
  if v_id is null then return json_build_object('waiting', v_waiting); end if;
  update oma_mail_items set mail_id = v_id where account_id = p_account and mail_id is null;
  select json_agg(json_build_object('path', path, 'on_main', on_main) order by seq) into v_items
    from (select seq, path, on_main from oma_mail_items where mail_id = v_id order by seq limit 20) s;
  return json_build_object('mail', v_id, 'email', a.email, 'total', v_waiting, 'items', v_items);
end $$;

do $grants$
declare f text;
begin
  foreach f in array array['oma_mail_share(text,integer)', 'oma_mail_new(text,uuid,text,integer,text,text,boolean)', 'oma_mail_room(integer,text)', 'oma_mail_save(text,text,text,text,text,integer,integer,text)', 'oma_mail_confirm(text)',
    'oma_mail_reset(uuid,integer,text,boolean)', 'oma_mail_done(uuid,text,text)', 'oma_mail_state(text)', 'oma_mail_accepted(uuid,boolean)', 'oma_mail_remove(text,text,uuid,integer,text)',
    'oma_mail_unsubscribe(text)', 'oma_mail_due(integer)', 'oma_mail_take(uuid,json,timestamptz,text,integer)'] loop
    execute 'revoke all on function ' || f || ' from public, anon, authenticated';
    execute 'grant execute on function ' || f || ' to service_role';
  end loop;
end
$grants$;

-- Extend the existing secret-gated dispatcher without replacing any of its current branches (as 030 does).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'mail_save' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'mail_save' then
      return oma_mail_save(a->>'session', a->>'hash', a->>'email', a->>'key', a->>'token', (a->>'ttl')::int, (a->>'day_max')::int, a->>'from');
    when 'mail_room' then
      return oma_mail_room((a->>'day_max')::int, a->>'key');
    when 'mail_confirm' then
      return oma_mail_confirm(a->>'token');
    when 'mail_reset' then
      return oma_mail_reset((a->>'account')::uuid, (a->>'day_max')::int, a->>'from', coalesce((a->>'known')::boolean, false));
    when 'mail_done' then
      return oma_mail_done((a->>'mail')::uuid, a->>'outcome', a->>'code');
    when 'mail_state' then
      return oma_mail_state(a->>'session');
    when 'mail_accepted' then
      return oma_mail_accepted((a->>'account')::uuid, (a->>'on')::boolean);
    when 'mail_remove' then
      return oma_mail_remove(a->>'session', a->>'hash', (a->>'notice')::uuid, (a->>'day_max')::int, a->>'from');
    when 'mail_unsubscribe' then
      return oma_mail_unsubscribe(a->>'token');
    when 'mail_due' then
      return oma_mail_due((a->>'limit')::int);
    when 'mail_take' then
      return oma_mail_take((a->>'account')::uuid, a->'items', (a->>'cursor')::timestamptz, a->>'unsub', (a->>'day_max')::int);
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
