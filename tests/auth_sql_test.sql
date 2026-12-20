-- The login tables and rules of supabase/migrations/030_social_login.sql, through the site's own entry point (oma_api),
-- on a database holding only 002_api_gate.sql and 030. Apply 036 twice to check repeatable upgrades.
\set ON_ERROR_STOP on
insert into oma_private.config (key, value) values ('api_secret', repeat('k', 40))
  on conflict (key) do update set value = excluded.value;

create or replace function t_api(p_fn text, p_args json) returns json language sql as $$
  select oma_api(repeat('k', 40), p_fn, p_args)
$$;
create or replace function t_eq(p_got text, p_want text, p_what text) returns void language plpgsql as $$
begin
  if p_got is distinct from p_want then raise exception 'FAIL %: got %, want %', p_what, p_got, p_want; end if;
  raise notice 'ok %', p_what;
end $$;
-- a session key (the SHA-256 of a token, 64 hex digits) from a short label
create or replace function t_s(p text) returns text language sql as $$ select encode(sha256(convert_to(p, 'UTF8')), 'hex') $$;
create or replace function t_link(p_mode text, p_session text, p_new text, p_provider text, p_subject text, p_handle text, p_name text)
returns json language sql as $$
  select t_api('auth_link', json_build_object('mode', p_mode, 'session', p_session, 'new_session', p_new, 'ttl', 604800,
    'provider', p_provider, 'subject', p_subject, 'handle', p_handle, 'name', p_name, 'avatar', 'https://example.com/a.png'))
$$;

-- Sign in before 036. The same cookie hash must retain the account, identities and expiry.
select t_link('login', null, t_s('pre036'), 'github', '70886', 'BeforeUpgrade', null);
create temporary table pre036 as
  select account_id, expires_at, t_api('auth_session', json_build_object('id_hash', id_hash)) as result
  from oma_auth_sessions where id_hash = t_s('pre036');
\ir ../supabase/migrations/036_submission_identity.sql
\ir ../supabase/migrations/036_submission_identity.sql
do $upgrade$
declare prior pre036; current_session json;
begin
  select * into strict prior from pre036;
  current_session := t_api('auth_session', json_build_object('id_hash', t_s('pre036')));
  perform t_eq(current_session->>'account', prior.account_id::text, '036 preserves the existing login');
  perform t_eq((current_session->'identities')::text, (prior.result->'identities')::text, '036 preserves linked identities');
  perform t_eq(current_session->>'github_id', '70886', '036 attests an already linked account');
  perform t_eq((select expires_at::text from oma_auth_sessions where id_hash = t_s('pre036')),
               prior.expires_at::text, '036 preserves the original session expiry');
end $upgrade$;

do $t$
declare r json; a uuid; b uuid; c uuid; n integer;
begin
  -- Google only: an account that claims nothing
  r := t_link('login', null, t_s('s1'), 'google', '110169484474386276334', 'ignored', 'Ada');
  perform t_eq(r->>'ok', 'true', 'login with Google creates an account');
  a := (r->>'account')::uuid;
  perform t_eq(r->'identities'->0->>'handle', null, 'Google keeps no handle');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('s1')))->>'account', a::text, 'the session names the account');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('s1')))->>'github_id', null, 'Google alone cannot issue submission keys');
  perform t_eq(has_function_privilege('anon', 'public.oma_auth_session(text)', 'EXECUTE')::text, 'false', 'session identity remains private');

  -- X before GitHub: refused, and the session is left as it was
  perform t_eq(t_link('link', t_s('s1'), t_s('s2'), 'x', '2244994945', 'octo_x', 'Octo')->>'error', 'needs_github', 'X needs GitHub first');
  perform t_eq(t_link('link', t_s('s1'), t_s('s2'), 'linkedin', '782bbtaQ', null, 'Octo Cat')->>'error', 'needs_github', 'LinkedIn needs GitHub first');
  perform t_eq(t_link('link', t_s('s1'), t_s('s2'), 'google', '999', null, 'B')->>'error', 'not_linkable', 'Google is not linked');
  perform t_eq(t_link('link', null, t_s('s2'), 'github', '583231', 'Octocat', null)->>'error', 'not_signed_in', 'linking needs a session');
  perform t_eq(t_link('link', t_s('nope'), t_s('s2'), 'github', '583231', 'Octocat', null)->>'error', 'not_signed_in', 'an unknown session links nothing');
  perform t_eq(t_api('auth_social', json_build_object('handle', 'octocat'))->>'x', null, 'nothing shown before GitHub');

  -- GitHub through OAuth claims the profile; the session is replaced
  r := t_link('link', t_s('s1'), t_s('s2'), 'github', '583231', 'Octocat', 'The Octocat');
  perform t_eq(r->>'ok', 'true', 'GitHub links');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('s1')))->>'error', 'no_session', 'the old session ends');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('s2')))->>'account', a::text, 'the new session is the same account');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('s2')))->>'github_id', '583231', 'the session attests the GitHub subject');
  r := t_link('link', t_s('s2'), t_s('s3'), 'x', '2244994945', 'octo_x', 'Octo');
  perform t_eq(r->>'ok', 'true', 'X links after GitHub');
  r := t_link('link', t_s('s3'), t_s('s4'), 'linkedin', '782bbtaQ', 'dropped', 'Octo Cat');
  perform t_eq(r->>'ok', 'true', 'LinkedIn links after GitHub');
  r := t_api('auth_social', json_build_object('handle', 'OCTOCAT'));
  perform t_eq(r->>'x', 'octo_x', 'the profile shows X (handle in any case)');
  perform t_eq(r->>'linkedin', 'Octo Cat', 'the profile shows LinkedIn');
  perform t_eq((select handle from oma_identities where provider = 'linkedin'), null, 'LinkedIn keeps no handle');
  perform t_eq(t_link('link', t_s('s4'), t_s('s5'), 'x', '1111', 'second_x', null)->>'error', 'provider_taken', 'one X per account');

  -- Signing in again with any linked identity reaches the same account
  r := t_link('login', null, t_s('s5'), 'x', '2244994945', 'octo_x', 'Octo');
  perform t_eq(r->>'account', a::text, 'X logs in to the same account');

  -- Someone else: an X-only account (claims nothing), then a GitHub account; X moves to it when linked there
  r := t_link('login', null, t_s('t1'), 'x', '42', 'other_x', null);
  b := (r->>'account')::uuid;
  r := t_link('login', null, t_s('t2'), 'github', '4242', 'other', null);
  c := (r->>'account')::uuid;
  perform t_eq((b <> c)::text, 'true', 'two logins without a link are two accounts');
  r := t_link('link', t_s('t2'), t_s('t3'), 'x', '42', 'other_x', null);
  perform t_eq(r->>'ok', 'true', 'X moves from an account that claims nothing');
  perform t_eq((select count(*) from oma_accounts where id = b)::text, '0', 'the emptied account is deleted');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('t1')))->>'error', 'no_session', 'its sessions end with it');
  -- A GitHub identity never moves, nor anything from an account that claims a profile
  perform t_eq(t_link('link', t_s('t3'), t_s('t4'), 'github', '583231', 'Octocat', null)->>'error', 'linked_elsewhere', 'GitHub never moves');
  r := t_link('login', null, t_s('u1'), 'google', 'g-third', null, 'Third');
  r := t_link('link', t_s('u1'), t_s('u2'), 'github', '777', 'third', null);
  perform t_eq(t_link('link', t_s('u2'), t_s('u3'), 'x', '2244994945', 'octo_x', null)->>'error', 'linked_elsewhere', 'X stays with a claiming account');
  perform t_eq(t_api('auth_social', json_build_object('handle', 'octocat'))->>'x', 'octo_x', 'still shown on its profile');

  -- Unlink: GitHub goes, the profile shows nothing; the last way to log in stays
  perform t_eq(t_api('auth_unlink', json_build_object('session', t_s('s5'), 'provider', 'github'))->>'ok', 'true', 'GitHub unlinks');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('s5')))->>'github_id', null, 'unlink ends key management');
  r := t_api('auth_social', json_build_object('handle', 'octocat'));
  perform t_eq(coalesce(r->>'x', '') || coalesce(r->>'linkedin', ''), '', 'no GitHub, nothing shown');
  perform t_eq(t_api('auth_unlink', json_build_object('session', t_s('s5'), 'provider', 'github'))->>'error', 'not_linked', 'not linked twice');
  perform t_api('auth_unlink', json_build_object('session', t_s('s5'), 'provider', 'x'));
  perform t_api('auth_unlink', json_build_object('session', t_s('s5'), 'provider', 'linkedin'));
  perform t_eq(t_api('auth_unlink', json_build_object('session', t_s('s5'), 'provider', 'google'))->>'error', 'last_identity', 'the last login stays');
  perform t_eq(t_api('auth_unlink', json_build_object('session', t_s('zz'), 'provider', 'google'))->>'error', 'not_signed_in', 'unlink needs a session');

  -- GitHub decides who holds a handle: a newer GitHub account under a renamed handle takes the profile
  r := t_link('login', null, t_s('v1'), 'github', '9001', 'renamed', null);
  r := t_link('link', t_s('v1'), t_s('v2'), 'x', '9001', 'first_holder', null);
  perform t_eq(t_api('auth_social', json_build_object('handle', 'renamed'))->>'x', 'first_holder', 'first holder shown');
  r := t_link('login', null, t_s('w1'), 'github', '9002', 'Renamed', null);
  perform t_eq((select handle from oma_identities where provider = 'github' and subject = '9001'), null, 'the old holder no longer claims it');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('v2')))->>'github_id', null, 'the old session cannot manage the reused handle');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('w1')))->>'github_id', '9002', 'the new holder supplies a distinct subject');
  perform t_eq(t_api('auth_social', json_build_object('handle', 'renamed'))->>'x', null, 'the new holder shows only its own links');

  -- Logout, expiry, refusals
  perform t_eq(t_api('auth_logout', json_build_object('id_hash', t_s('v2')))->>'ok', 'true', 'logout');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('v2')))->>'error', 'no_session', 'logged out');
  update oma_auth_sessions set expires_at = now() - interval '1 second' where id_hash = t_s('w1');
  perform t_eq(t_api('auth_session', json_build_object('id_hash', t_s('w1')))->>'error', 'no_session', 'an expired session is nothing');
  perform t_eq(t_link('login', null, t_s('y1'), 'github', '1', '-bad', null)->>'error', 'bad_identity', 'GitHub handle checked');
  perform t_eq(t_link('login', null, t_s('y1'), 'github', '1', null, null)->>'error', 'bad_identity', 'GitHub needs a handle');
  perform t_eq(t_link('admin', null, t_s('y1'), 'github', '1', 'ok', null)->>'error', 'bad_identity', 'mode checked');
  perform t_eq(t_link('login', null, 'short', 'github', '1', 'ok', null)->>'error', 'bad_identity', 'session key checked');
  perform t_eq(t_link('login', null, t_s('y1'), 'facebook', '1', 'ok', null)->>'error', 'bad_identity', 'provider checked');
  select count(*) into n from oma_identities where subject = '1';
  perform t_eq(n::text, '0', 'nothing stored on refusal');

  -- The dispatcher still refuses unknown functions and a wrong secret
  begin
    perform t_api('no_such_function', '{}'::json);
    raise exception 'FAIL unknown function accepted';
  exception when raise_exception then
    if sqlerrm like 'FAIL%' then raise; end if;
    raise notice 'ok unknown function refused';
  end;
  begin
    perform oma_api(repeat('z', 40), 'auth_social', '{"handle": "x"}'::json);
    raise exception 'FAIL wrong secret accepted';
  exception when insufficient_privilege then
    raise notice 'ok wrong secret refused';
  end;
end
$t$;
