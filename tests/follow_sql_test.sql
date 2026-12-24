-- The rules of supabase/migrations/048_account_follow.sql through oma_api. Run by tests/test_follow_sql.sh.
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
create or replace function t_set(p_s text, p_kind text, p_shown text, p_on boolean) returns text language sql as $$
  select coalesce(r->>'error', r->>'following') from t_api('follow_set', json_build_object('session', t_s(p_s), 'kind', p_kind, 'shown', p_shown, 'on', p_on)) r $$;
create or replace function t_is(p_s text, p_kind text, p_target text) returns text language sql as $$
  select coalesce(r->>'error', r->>'following') from t_api('follow_state', json_build_object('session', t_s(p_s), 'kind', p_kind, 'target', p_target)) r $$;
create or replace function t_list(p_s text) returns json language sql as $$ select t_api('follow_list', json_build_object('session', t_s(p_s))) $$;
create or replace function t_visit(p_s text) returns json language sql as $$ select t_api('follow_visit', json_build_object('session', t_s(p_s))) $$;

select t_in('a', '11', 'Ada'), t_in('b', '12', 'Bob');
do $t$ begin
  perform t_eq(t_set('nobody', 'problem', 'p1', true) || t_is('nobody', 'problem', 'p1') || (t_list('nobody')->>'error') || (t_visit('nobody')->>'error'), repeat('not_signed_in', 4), 'no open session: nothing');
  perform t_eq((t_list('a')->>'since') is null || (t_list('a')->>'items'), 'true[]', 'empty, not null');
  perform t_eq(t_is('a', 'problem', 'mo-1'), 'false', 'not followed yet');
  perform t_eq(t_set('a', 'problem', 'mo-1', true), 'true', 'follow a problem');
  perform t_eq(t_set('a', 'problem', 'mo-1', true), 'true', 'twice is once');
  perform t_eq(t_set('a', 'person', 'BigName', true), 'true', 'follow a person');
  perform t_eq(t_is('a', 'person', 'bigname') || t_is('a', 'problem', 'mo-1') || t_is('a', 'problem', 'bigname'), 'truetruefalse', 'a person is known in lower case, and is no problem');
  perform t_eq((select string_agg((x->>'kind') || ':' || (x->>'target') || ':' || (x->>'shown'), ' ' order by x->>'target') from json_array_elements(t_list('a')->'items') x), 'person:bigname:BigName problem:mo-1:mo-1', 'the list, as written on the site');
  perform t_eq(json_array_length(t_list('b')->'items')::text || t_is('b', 'problem', 'mo-1'), '0false', 'another account sees nothing of it');
  perform t_eq(t_set('b', 'problem', 'mo-1', false), 'false', 'stopping what one does not follow');
  perform t_eq(t_is('a', 'problem', 'mo-1'), 'true', 'which does not touch the follow of somebody else');
  perform t_eq(t_set('a', 'problem', 'a b', true) || t_set('a', 'person', 'no_such!', true) || t_set('a', 'x', 'mo-1', true) || t_set('a', 'problem', null, true) || t_set('a', 'problem', repeat('x', 301), true), repeat('unknown', 5), 'only an id or a name');
  perform t_eq(t_set('a', 'problem', 'P''s.x_1-2', true) || t_set('a', 'problem', 'P''s.x_1-2', false), 'truefalse', 'every character of an id, and stop');
end $t$;

-- the visits
do $t$ begin
  perform t_eq(t_list('a')->>'since', null, 'never opened');
  perform t_visit('a');
  perform t_eq(t_list('a')->>'since', null, 'the first visit goes on');
end $t$;
update oma_follow_visits set last_at = now() - interval '20 minutes';
do $t$ declare t0 timestamptz; begin
  perform t_visit('a');
  perform t_eq(t_list('a')->>'since', null, 'opened again within 30 minutes: the same visit');
  update oma_follow_visits set last_at = now() - interval '2 days' where last_at is not null returning last_at into t0;
  perform t_eq((t_list('a')->>'since')::timestamptz::text, t0::text, 'the next visit counts from the end of the last');
  perform t_eq((t_list('a')->>'since')::timestamptz::text, t0::text, 'reading changes nothing');
  perform t_visit('a');
  perform t_eq((t_list('a')->>'since')::timestamptz::text, t0::text, 'and a reload keeps the news');
end $t$;

-- the limits
do $t$ begin
  for i in 1..118 loop perform t_set('b', 'problem', 'n' || i, true); end loop;
  perform t_eq(t_set('b', 'problem', 'n1', false) || t_set('b', 'problem', 'n1', true) || t_set('b', 'problem', 'm1', true), 'falsetruetrue', '120 in an hour');
  perform t_eq(t_set('b', 'problem', 'm2', true), 'too_fast', 'the next is refused');
  perform t_eq(t_set('b', 'problem', 'm1', true) || t_set('b', 'problem', 'm1', false), 'truefalse', 'what is followed still says so, and stopping still works');
  update oma_follow_visits set hour_at = now() - interval '61 minutes';
  for i in 1..82 loop perform t_set('b', 'person', 'h' || i, true); end loop;
  perform t_eq((select count(*)::text from oma_follows join oma_identities using (account_id) where subject = '12'), '200', '200 for an account');
  perform t_eq(t_set('b', 'problem', 'more', true), 'full', 'not one more');
  perform t_eq(t_set('b', 'problem', 'n2', false) || t_set('b', 'problem', 'more', true), 'falsetrue', 'after stopping one, there is room');
end $t$;

-- an ended session, and the end of the account
update oma_auth_sessions set expires_at = now() - interval '1 second' where id_hash = t_s('b');
do $t$ begin
  perform t_eq(t_set('b', 'problem', 'n3', false) || t_is('b', 'problem', 'n3') || (t_list('b')->>'error'), repeat('not_signed_in', 3), 'an expired session is none');
  delete from oma_accounts where id = (select account_id from oma_identities where subject = '12');
  perform t_eq((select count(*)::text from oma_follows) || (select count(*)::text from oma_follow_visits), '21', 'everything goes with the account, and nothing of the others');
end $t$;
