-- The language a signed-in person chose for the site (components/AccountLang.tsx, docs/languages.md), kept with the account.
-- After 030. One new table, two functions and two branches of oma_api; nothing that exists is changed. Idempotent.
-- Not applied: /account says that the language cannot be read or changed, and the site stays in English.

-- One transaction: all of this file, or nothing of it.
begin;
set local lock_timeout = '3s';

do $chk$ begin
  if to_regclass('public.oma_auth_sessions') is null then raise exception '049 needs 030_social_login.sql: apply it first'; end if;
end $chk$;

-- The code only ("fr"); which codes the site has is the Worker's business (lib/i18n.ts LANGS), so a new one needs no migration.
create table if not exists oma_account_langs (
  account_id uuid primary key references oma_accounts(id) on delete cascade,
  lang text not null check (lang ~ '^[a-z]{2}$'),
  updated_at timestamptz not null default now()
);
alter table oma_account_langs enable row level security;
revoke all on oma_account_langs from public, anon, authenticated;

-- For a live session only, and for its own account only. lang null: none chosen.
create or replace function oma_lang_get(p_session text) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object('ok', true, 'lang', l.lang)
  from oma_auth_sessions s left join oma_account_langs l on l.account_id = s.account_id
  where s.id_hash = p_session and s.expires_at > now()
$$;

create or replace function oma_lang_set(p_session text, p_lang text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid;
begin
  if p_lang is null or p_lang !~ '^[a-z]{2}$' then return json_build_object('error', 'bad_request'); end if;
  select account_id into v_account from oma_auth_sessions where id_hash = p_session and expires_at > now();
  if v_account is null then return json_build_object('error', 'not_signed_in'); end if;
  insert into oma_account_langs (account_id, lang) values (v_account, p_lang)
    on conflict (account_id) do update set lang = excluded.lang, updated_at = now() where oma_account_langs.lang <> excluded.lang;
  return json_build_object('ok', true);
end $$;

revoke all on function oma_lang_get(text) from public, anon, authenticated;
revoke all on function oma_lang_set(text, text) from public, anon, authenticated;
grant execute on function oma_lang_get(text) to service_role;
grant execute on function oma_lang_set(text, text) to service_role;

-- Their branches in the secret-gated dispatcher, without replacing any of the branches there (as 041 and 042 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'lang_get' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'lang_get' then
      return oma_lang_get(a->>'session');
    when 'lang_set' then
      return oma_lang_set(a->>'session', a->>'lang');
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
