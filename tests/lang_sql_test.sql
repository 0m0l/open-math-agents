-- The rules of supabase/migrations/049_account_lang.sql through oma_api. Run by tests/test_lang_sql.sh.
\set ON_ERROR_STOP on
insert into oma_private.config (key, value) values ('api_secret', repeat('k', 40)) on conflict (key) do update set value = excluded.value;
create or replace function t_api(p_fn text, p_args json) returns json language sql as $$ select oma_api(repeat('k', 40), p_fn, p_args) $$;
create or replace function t_eq(p_got text, p_want text, p_what text) returns void language plpgsql as $$
begin
  if p_got is distinct from p_want then raise exception 'FAIL %: got %, want %', p_what, p_got, p_want; end if;
  raise notice 'ok %', p_what;
end $$;
create or replace function t_s(p text) returns text language sql as $$ select encode(sha256(convert_to(p, 'UTF8')), 'hex') $$;
create or replace function t_in(p_new text, p_subject text, p_handle text) returns json language sql as $$
  select t_api('auth_link', json_build_object('mode', 'login', 'session', null, 'new_session', t_s(p_new), 'ttl', 604800,
    'provider', 'github', 'subject', p_subject, 'handle', p_handle, 'name', null, 'avatar', null)) $$;
create or replace function t_set(p text, p_lang text) returns json language sql as $$ select t_api('lang_set', json_build_object('session', t_s(p), 'lang', p_lang)) $$;
create or replace function t_get(p text) returns json language sql as $$ select t_api('lang_get', json_build_object('session', t_s(p))) $$;

select t_in('a1', '11', 'Ada'); select t_in('a2', '11', 'Ada'); select t_in('b1', '12', 'Bob');
do $t$ begin
  perform t_eq(t_get('a1')::jsonb::text, '{"ok": true, "lang": null}', 'nothing chosen yet');
  perform t_eq(t_set('a1', 'fr')->>'ok', 'true', 'a choice is kept');
  perform t_eq(t_get('a1')->>'lang', 'fr', 'and read again');
  perform t_eq(t_get('a2')->>'lang', 'fr', 'on every device of the account');
  perform t_eq(t_get('b1')->>'lang', null, 'and for no other account');
  perform t_eq(t_set('a2', 'hi')->>'ok', 'true', 'it can be changed from another device');
  perform t_eq(t_get('a1')->>'lang', 'hi', 'the last choice is the one kept');
  perform t_eq(t_set('a1', 'fr; drop')->>'error', 'bad_request', 'only a two-letter code');
  perform t_eq(t_set('a1', null)->>'error', 'bad_request', 'not nothing');
  perform t_eq(t_set('nobody', 'fr')->>'error', 'not_signed_in', 'not without a login');
  perform t_eq(t_get('nobody')::text, null, 'nothing is said without a login');
end $t$;
update oma_auth_sessions set expires_at = now() - interval '1 minute' where id_hash = t_s('b1');
do $t$ begin
  perform t_eq(t_set('b1', 'fr')->>'error', 'not_signed_in', 'not with a login that has ended');
end $t$;
delete from oma_accounts where id = (select account_id from oma_auth_sessions where id_hash = t_s('a1'));
do $t$ begin
  perform t_eq((select count(*) from oma_account_langs)::text, '0', 'deleting the account deletes the choice');
end $t$;
