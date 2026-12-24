-- 046: the "accepted" emails (041_account_mail.sql) also tell about merged pull requests, and can be asked for while an
-- address is being added. Needs 041. Applying 041 again puts its own oma_mail_confirm and oma_mail_state back: apply
-- 046 again after it.
--
--   oma_mail_prs      new: the pull requests of a handle whose proof or reduction is credited (oma_solutions,
--                     oma_reductions), read only. What was sent through the site has a receipt and is read from the
--                     site's own queue (lib/mailcore.ts CREDITED_SQL), so its rows are left out here
--   oma_mail_want     new: remembers, for an address not yet confirmed, that these emails were asked for with it
--   oma_mail_confirm  as in 041, and turns them on when they were asked for
--   oma_mail_state    as in 041, plus "wanted"
-- Points, credits and profiles are neither read nor written. Additive and idempotent.

begin;

do $chk$ begin
  if to_regclass('public.oma_mail_addresses') is null or to_regclass('public.oma_solutions') is null or to_regclass('public.oma_reductions') is null then
    raise exception '046 needs 041_account_mail.sql, and the tables of the credits: apply them first';
  end if;
end $chk$;

alter table oma_mail_addresses add column if not exists wanted boolean not null default false;

-- The credited pull requests of a handle since p_since, from p_cursor on, oldest first: [{"seq", "path", "on_main", "at"}].
-- seq is the receipt number's counterpart in oma_mail_items: always over 10^12, far above any receipt, the same at every
-- reading, below 2^53. A pull request holding many files has one row for each ("#proofs/<id>.lean" after its address). "at"
-- is cut to the millisecond, so a reading that starts from it finds that row again and misses none.
create or replace function oma_mail_prs(p_handle text, p_since timestamptz, p_cursor timestamptz, p_limit integer) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  with found as (
    select s.pr_url, 'proofs/' || s.problem_id || '.lean' as path, s.created_at from oma_solutions s
      where s.handle = p_handle and s.verdict = 'accepted' and s.created_at >= greatest(p_since, p_cursor)
        and s.pr_url ~ '^https://github\.com/[^/]+/[^/]+/pull/[0-9]{1,6}(#proofs/.*)?$'
    union all
    select r.pr_url, 'reductions/' || r.id || '.lean', r.created_at from oma_reductions r
      where r.handle = p_handle and r.created_at >= greatest(p_since, p_cursor)
        and r.pr_url ~ '^https://github\.com/[^/]+/[^/]+/pull/[0-9]{1,6}(#reductions/.*)?$'
  ), page as (
    select substring(pr_url from '/pull/([0-9]+)')::bigint * 1000000000 + 1000000000000
        + case when pr_url like '%#%' then (hashtextextended(pr_url, 0) & 9223372036854775807) % 1000000000 else 0 end as seq,
      path, created_at from found where length(path) <= 300   -- (oma_mail_items holds no longer one; the longest today has 193)
    order by created_at, 1 limit least(greatest(coalesce(p_limit, 0), 0), 1000)
  )
  select coalesce(json_agg(json_build_object('seq', seq, 'path', path, 'on_main', true,
    'at', to_char(created_at at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS.MS"Z"')) order by created_at, seq), '[]'::json) from page
$$;

-- With an address just added: whether the "accepted" emails were asked for with it. Used once, when it is confirmed.
create or replace function oma_mail_want(p_account uuid, p_on boolean) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if p_on is null then return json_build_object('error', 'bad_request'); end if;
  update oma_mail_addresses set wanted = p_on, updated_at = now() where account_id = p_account and pending is not null;
  return json_build_object('ok', found);
end $$;

create or replace function oma_mail_confirm(p_token text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid; v_wanted boolean;
begin
  perform 1 from oma_accounts where id = (select account_id from oma_mail_addresses where pending_token = p_token) for no key update;
  update oma_mail_addresses a set email = pending, mailbox = pending_mailbox, confirmed_at = now(),
      pending = null, pending_mailbox = null, pending_token = null, pending_at = null, pending_until = null, updated_at = now()
    where pending_token = p_token and pending_until > now()
      and not exists (select 1 from oma_passwords p where p.account_id = a.account_id and p.changed_at > a.pending_at)
    returning account_id, wanted into v_account, v_wanted;
  if v_account is null then return json_build_object('ok', false); end if;
  delete from oma_password_resets where account_id = v_account;
  if v_wanted then
    update oma_mail_addresses set wanted = false where account_id = v_account;
    perform oma_mail_accepted(v_account, true);   -- (an account without GitHub: refused, the address is confirmed all the same)
  end if;
  return json_build_object('ok', true);
end $$;

create or replace function oma_mail_state(p_session text) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object('email', case when s.way in ('github', 'google', 'password') then m.email else regexp_replace(m.email, '^(.)[^@]*', '\1***') end,
    'pending', case when m.pending_until > now() then case when s.way in ('github', 'google', 'password') then m.pending else regexp_replace(m.pending, '^(.)[^@]*', '\1***') end end,
    'hidden', coalesce(s.way, '') not in ('github', 'google', 'password'), 'accepted', coalesce(m.accepted, false),
    'wanted', coalesce(m.wanted and m.pending_until > now(), false),
    'recent', oma_auth_recent(p_session), 'password', exists (select 1 from oma_passwords p where p.account_id = s.account_id),
    'signin', exists (select 1 from oma_identities i where i.account_id = s.account_id and i.provider in ('github', 'google')))
  from oma_auth_sessions s left join oma_mail_addresses m on m.account_id = s.account_id
  where s.id_hash = p_session and s.expires_at > now()
$$;

do $grants$
declare f text;
begin
  foreach f in array array['oma_mail_prs(text,timestamptz,timestamptz,integer)', 'oma_mail_want(uuid,boolean)', 'oma_mail_confirm(text)', 'oma_mail_state(text)'] loop
    execute 'revoke all on function ' || f || ' from public, anon, authenticated';
    execute 'grant execute on function ' || f || ' to service_role';
  end loop;
end
$grants$;

-- Extend the secret-gated dispatcher without replacing any of its branches (as 030 and 041 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'mail_prs' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'mail_prs' then
      return oma_mail_prs(a->>'handle', (a->>'since')::timestamptz, (a->>'cursor')::timestamptz, (a->>'limit')::int);
    when 'mail_want' then
      return oma_mail_want((a->>'account')::uuid, (a->>'on')::boolean);
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
