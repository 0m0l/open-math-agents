-- The rules of supabase/migrations/038_password_login.sql through oma_api, with 030 beside it. Run by
-- tests/test_password_sql.sh.
\set ON_ERROR_STOP on
insert into oma_private.config (key, value) values ('api_secret', repeat('k', 40))
  on conflict (key) do update set value = excluded.value;
create or replace function t_api(p_fn text, p_args json) returns json language sql as $$ select oma_api(repeat('k', 40), p_fn, p_args) $$;
create or replace function t_eq(p_got text, p_want text, p_what text) returns void language plpgsql as $$
begin
  if p_got is distinct from p_want then raise exception 'FAIL %: got %, want %', p_what, p_got, p_want; end if;
  raise notice 'ok %', p_what;
end $$;
create or replace function t_s(p text) returns text language sql as $$ select encode(sha256(convert_to(p, 'UTF8')), 'hex') $$;
-- a well-formed record from a short label (never a real hash)
create or replace function t_h(p text) returns text language sql as $$ select 'scrypt$ln=14,r=8,p=5$' || left(t_s(p), 22) || '$' || left(t_s(p || 'k'), 43) $$;
create or replace function t_lim(p_k text, p_max int) returns json language sql as $$ select json_build_array(json_build_object('k', 'id:' || t_s(p_k), 'max', p_max, 'secs', 900)) $$;
create or replace function t_new(p_add text, p_id text, p_hash text, p_new text) returns json language sql as $$
  select t_api('auth_pw_create', json_build_object('add_to', p_add, 'identifier', p_id, 'hash', t_h(p_hash), 'session', null, 'new_session', t_s(p_new), 'ttl', 604800)) $$;
create or replace function t_in(p_id text, p_hash text, p_new text, p_clear json default '[]', p_back json default '[]') returns json language sql as $$
  select t_api('auth_pw_finish', json_build_object('identifier', p_id, 'hash', t_h(p_hash), 'rehash', null, 'session', null, 'new_session', t_s(p_new), 'ttl', 604800, 'clear', p_clear, 'back', p_back)) $$;
create or replace function t_out(p_s text, p_hash text, p_provider text, p_on boolean default true) returns json language sql as $$
  select t_api('auth_link_remove', json_build_object('session', t_s(p_s), 'hash', case when p_hash is null then null else t_h(p_hash) end, 'provider', p_provider, 'passwords', p_on, 'day_max', null, 'from', null)) $$;
create or replace function t_who(p_s text) returns text language sql as $$ select coalesce(t_api('auth_session', json_build_object('id_hash', t_s(p_s)))->>'account', 'none') $$;
-- "link": as the site does it, once the session has given its proof
create or replace function t_oauth(p_mode text, p_session text, p_new text, p_provider text, p_subject text, p_handle text) returns json language sql as $$
  insert into oma_link_proofs (session_hash, provider, expires_at) select t_s(p_session), p_provider, now() + interval '10 minutes' where p_mode = 'link'
    on conflict (session_hash) do update set provider = excluded.provider, expires_at = excluded.expires_at;
  select t_api(case p_mode when 'link' then 'auth_link_add' else 'auth_link' end, json_build_object('mode', p_mode, 'session', case when p_session is null then null else t_s(p_session) end, 'new_session', t_s(p_new), 'ttl', 604800,
    'provider', p_provider, 'subject', p_subject, 'handle', p_handle, 'name', null, 'avatar', null)) $$;

do $t$
declare r json; a text; b text; c text; i int;
begin
  -- making an account, and what its session shows
  r := t_new(null, 'rosa.parks', 'one', 's1'); a := r->>'account';
  perform t_eq(r->>'ok', 'true', 'an account is made');
  perform t_eq(t_who('s1'), a, 'its session is live');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('s1')))->>'identities', '[]', 'no linked login');
  perform t_eq((t_api('auth_session', json_build_object('id_hash', t_s('s1')))::text ~ 'rosa')::text, 'false', 'the shared session read does not carry the identifier');
  r := t_api('auth_pw_account', json_build_object('session', t_s('s1')));
  perform t_eq(r->>'identifier', 'rosa.parks', 'its owner sees the identifier');
  perform t_eq(r->>'hash', null, 'the record is not given unless asked');
  perform t_eq(t_api('auth_pw_account', json_build_object('session', t_s('nobody')))->>'error', 'not_signed_in', 'no session, nothing shown');
  perform t_eq(t_new(null, 'rosa.parks', 'x', 'sx')->>'error', 'identifier_taken', 'an identifier is one account''s');
  perform t_eq((select count(*) from oma_accounts)::text, '1', 'a refusal leaves no empty account');

  -- signing in
  r := t_api('auth_pw_begin', json_build_object('identifier', 'rosa.parks', 'limits', t_lim('a', 3)));
  perform t_eq(r->>'hash', t_h('one'), 'the record to check');
  perform t_eq(t_api('auth_pw_begin', json_build_object('identifier', 'nobody.here', 'limits', t_lim('b', 3)))::text, '{"ok" : true, "hash" : null}', 'an unknown identifier: same answer, no record');
  perform t_eq(t_in('rosa.parks', 'one', 's2')->>'account', a, 'a right password opens a session');
  perform t_eq(t_in('rosa.parks', 'wrong', 's3')->>'error', 'bad_login', 'another record opens nothing');
  perform t_eq(t_who('s3'), 'none', 'and leaves no session');
  perform t_eq(t_in('nobody.here', 'one', 's3')->>'error', 'bad_login', 'an unknown identifier opens nothing');

  -- limits: refused after max, the refusals not counted, given back by a right password, over when the window ends
  perform t_api('auth_pw_begin', json_build_object('identifier', 'rosa.parks', 'limits', t_lim('a', 3)));
  perform t_eq(t_api('auth_pw_begin', json_build_object('identifier', 'rosa.parks', 'limits', t_lim('a', 3)))->>'ok', 'true', 'third try allowed');
  for i in 1..5 loop r := t_api('auth_pw_begin', json_build_object('identifier', 'rosa.parks', 'limits', t_lim('a', 3))); end loop;
  perform t_eq(r->>'error', 'rate_limited', 'the fourth is refused');
  perform t_eq(((r->>'retry_after')::int between 1 and 900)::text, 'true', 'for at most the window');
  perform t_eq((r->>'hash'), null, 'a refusal gives no record');
  perform t_eq((select n from oma_password_tries where k = 'id:' || t_s('a'))::text, '3', 'refused tries are not counted');
  r := t_api('auth_pw_begin', json_build_object('identifier', 'nobody.here', 'limits', t_lim('a', 3)));
  perform t_eq(r->>'error', 'rate_limited', 'the limit says nothing of who exists');
  perform t_in('rosa.parks', 'one', 's4', '[]', json_build_array('id:' || t_s('a')));
  perform t_eq((select n from oma_password_tries where k = 'id:' || t_s('a'))::text, '2', 'a right password gives its try back');
  perform t_in('rosa.parks', 'one', 's4b', json_build_array('id:' || t_s('a')), '[]');
  perform t_eq((select count(*) from oma_password_tries where k = 'id:' || t_s('a'))::text, '0', 'or clears the count');
  for i in 1..4 loop r := t_api('auth_pw_begin', json_build_object('identifier', 'rosa.parks', 'limits', t_lim('w', 3))); end loop;
  update oma_password_tries set ends_at = now() - interval '1 second' where k = 'id:' || t_s('w');
  perform t_eq(t_api('auth_pw_begin', json_build_object('identifier', 'rosa.parks', 'limits', t_lim('w', 3)))->>'ok', 'true', 'the window over, tries are allowed again');
  begin
    perform t_api('auth_pw_begin', '{"identifier": "rosa.parks", "limits": [{"k": "rosa.parks", "max": 3, "secs": 900}]}'::json);
    raise exception 'FAIL a key in clear accepted';
  exception when raise_exception then
    if sqlerrm like 'FAIL%' then raise; end if;
    raise notice 'ok a count''s key is never in clear';
  end;

  -- changing the password ends every other session
  perform t_eq(t_api('auth_pw_change', json_build_object('session', t_s('s1'), 'hash', t_h('wrong'), 'new_hash', t_h('two'), 'new_session', t_s('s5'), 'ttl', 604800))->>'error', 'bad_password', 'a change needs the current record');
  perform t_eq(t_who('s2'), a, 'a refused change ends nothing');
  perform t_eq(t_api('auth_pw_change', json_build_object('session', t_s('s1'), 'hash', t_h('one'), 'new_hash', t_h('two'), 'new_session', t_s('s5'), 'ttl', 604800))->>'ok', 'true', 'the password changes');
  perform t_eq(t_who('s5'), a, 'this browser stays in');
  perform t_eq(t_who('s1') || t_who('s2') || t_who('s4'), 'nonenonenone', 'every other session ended');
  perform t_eq(t_in('rosa.parks', 'one', 's6')->>'error', 'bad_login', 'a sign-in checked against the old record is refused');
  perform t_eq(t_in('rosa.parks', 'two', 's6')->>'ok', 'true', 'the new one opens');

  -- GitHub linked afterwards claims the profile; the identifier never does
  perform t_eq(t_api('auth_social', '{"handle": "rosa.parks"}')->>'x', null, 'an identifier has no profile');
  r := t_oauth('link', 's6', 's7', 'github', '583231', 'Octocat');
  perform t_eq(r->>'account', a, 'GitHub links to the same account');
  perform t_eq(t_oauth('login', null, 's8', 'github', '583231', 'Octocat')->>'account', a, 'and logs in to it');
  perform t_eq(t_new(null, 'octocat', 'x', 'sy')->>'error', 'identifier_known', 'a linked handle is nobody else''s identifier');
  perform t_eq(t_oauth('link', 's7', 's9', 'x', '42', 'octo_x')->>'ok', 'true', 'X after GitHub');

  -- the last linked login may go, because the password stays, once it is typed; without a password it may not
  perform t_eq(t_out('s9', 'two', 'google')->>'error', 'not_linked', 'nothing to unlink');
  update oma_auth_sessions set created_at = now() - interval '16 minutes' where id_hash = t_s('s9');
  perform t_eq(t_out('s9', null, 'github')->>'error', 'login_again', 'unlinking asks for the password');
  perform t_eq(t_out('s9', 'wrong', 'github')->>'error', 'bad_password', 'the right one');
  perform t_eq(t_out('s9', 'two', 'github', false)->>'error', 'last_proof', 'a password counts only while passwords are on');
  perform t_eq(t_out('s9', 'two', 'github')->>'ok', 'true', 'GitHub unlinks');
  perform t_eq(t_who('s8') || t_who('s9'), 'none' || a, 'every other session ends');
  -- its X moves to somebody else's account: the account left with the password only is kept
  r := t_oauth('login', null, 'v1', 'github', '777', 'second'); b := r->>'account';
  perform t_eq(t_oauth('link', 'v1', 'v2', 'x', '42', 'octo_x')->>'ok', 'true', 'its X moves to the account that proves it');
  perform t_eq((select count(*) from oma_accounts where id = a::uuid)::text, '1', 'an account with a password is not deleted');
  perform t_eq(t_in('rosa.parks', 'two', 's10')->>'account', a, 'and still opens');
  r := t_oauth('login', null, 'g1', 'google', 'g-9', null);
  perform t_eq(t_out('g1', null, 'google')->>'error', 'last_identity', 'without a password the last login stays');

  -- adding a password to an account made with GitHub
  perform t_eq(t_new(t_s('v2'), 'second', 'g', 'v3')->>'account', b, 'its own handle may be its identifier');
  perform t_eq(t_in('second', 'g', 'v4')->>'account', b, 'and opens the same account');
  perform t_eq(t_new(t_s('v3'), 'second.two', 'g', 'v5')->>'error', 'has_password', 'one password per account');
  perform t_eq(t_new(t_s('nope'), 'someone.new', 'g', 'v5')->>'error', 'not_signed_in', 'adding needs a session');
  update oma_auth_sessions set created_at = now() - interval '16 minutes' where id_hash = t_s('g1');
  perform t_eq(t_new(t_s('g1'), 'google.person', 'g', 'v5')->>'error', 'login_again', 'and a recent one');
  update oma_auth_sessions set expires_at = now() - interval '1 second' where id_hash = t_s('v3');
  perform t_eq(t_api('auth_pw_change', json_build_object('session', t_s('v3'), 'hash', t_h('g'), 'new_hash', t_h('h'), 'new_session', t_s('v6'), 'ttl', 604800))->>'error', 'not_signed_in', 'an expired session changes nothing');

  -- reset links
  r := t_api('auth_pw_forgot', json_build_object('identifier', 'nobody.here', 'token_hash', t_s('t0'), 'limits', t_lim('f', 9)));
  perform t_eq(coalesce(r->>'account', 'none'), 'none', 'no link for an unknown identifier');
  perform t_eq(t_api('auth_pw_forgot', json_build_object('identifier', 'rosa.parks', 'token_hash', t_s('t1'), 'limits', t_lim('f', 9)))->>'account', a, 'a link for a known one');
  perform t_api('auth_pw_forgot', json_build_object('identifier', 'rosa.parks', 'token_hash', t_s('t2'), 'limits', t_lim('f', 9)));
  perform t_eq(t_api('auth_pw_reset', json_build_object('token_hash', t_s('made up'), 'new_hash', t_h('three'), 'new_session', t_s('r0'), 'ttl', 604800))->>'error', 'reset_invalid', 'a made-up link is nothing');
  perform t_eq(t_api('auth_pw_reset', json_build_object('token_hash', t_s('t1'), 'new_hash', t_h('three'), 'new_session', t_s('r1'), 'ttl', 604800))->>'account', a, 'the link sets a new password');
  perform t_eq(t_who('s10'), 'none', 'the other sessions end');
  perform t_eq(t_who('r1'), a, 'the new one is in');
  perform t_eq(t_api('auth_pw_reset', json_build_object('token_hash', t_s('t1'), 'new_hash', t_h('four'), 'new_session', t_s('r2'), 'ttl', 604800))->>'error', 'reset_invalid', 'a link works once');
  perform t_eq(t_api('auth_pw_reset', json_build_object('token_hash', t_s('t2'), 'new_hash', t_h('four'), 'new_session', t_s('r2'), 'ttl', 604800))->>'error', 'reset_invalid', 'the other links are spent with it');
  perform t_api('auth_pw_forgot', json_build_object('identifier', 'rosa.parks', 'token_hash', t_s('t3'), 'limits', t_lim('f', 9)));
  update oma_password_resets set expires_at = now() - interval '1 second';
  perform t_eq(t_api('auth_pw_reset', json_build_object('token_hash', t_s('t3'), 'new_hash', t_h('four'), 'new_session', t_s('r2'), 'ttl', 604800))->>'error', 'reset_invalid', 'nor after 30 minutes');

  -- sessions stay bounded, and the wrong secret opens nothing
  for i in 1..25 loop perform t_in('rosa.parks', 'three', 'many' || i); end loop;
  perform t_eq((select count(*) from oma_auth_sessions where account_id = a::uuid)::text, '20', 'at most 20 live sessions');
  begin
    perform oma_api(repeat('z', 40), 'auth_pw_begin', json_build_object('identifier', 'rosa.parks', 'limits', t_lim('z', 9)));
    raise exception 'FAIL wrong secret accepted';
  exception when insufficient_privilege then raise notice 'ok wrong secret refused';
  end;
  -- an account goes when its password row is removed first; before that, the refusal is said
  begin
    delete from oma_accounts where id = a::uuid;
    raise exception 'FAIL nothing said';
  exception when raise_exception then
    if sqlerrm not like '%has a password%' then raise; end if;
    raise notice 'ok deleting an account that has a password is refused aloud';
  end;
  delete from oma_passwords where account_id = a::uuid;
  delete from oma_accounts where id = a::uuid;
  perform t_eq((select count(*) from oma_accounts where id = a::uuid)::text || t_who('r1'), '0none', 'an account can still be deleted on purpose');
end
$t$;
