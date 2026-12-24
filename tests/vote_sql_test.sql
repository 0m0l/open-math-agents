-- The rules of supabase/migrations/054_field_votes.sql through oma_api. Run by tests/test_vote_sql.sh.
\set ON_ERROR_STOP on
insert into oma_private.config (key, value) values ('api_secret', repeat('k', 40)) on conflict (key) do update set value = excluded.value;
create or replace function t_api(p_fn text, p_args json) returns json language sql as $$ select oma_api(repeat('k', 40), p_fn, p_args) $$;
create or replace function t_eq(p_got text, p_want text, p_what text) returns void language plpgsql as $$
begin
  if p_got is distinct from p_want then raise exception 'FAIL %: got %, want %', p_what, p_got, p_want; end if;
  raise notice 'ok %', p_what;
end $$;
create or replace function t_s(p text) returns text language sql as $$ select encode(sha256(convert_to(p, 'UTF8')), 'hex') $$;
create or replace function t_known() returns json language sql as $$ select '["f1","f2","f3","f4","f5"]'::json $$;
create or replace function t_in(p_new text, p_subject text, p_old boolean default true) returns void language plpgsql as $$ begin
  perform t_api('auth_link', json_build_object('mode', 'login', 'session', null, 'new_session', t_s(p_new), 'ttl', 604800, 'provider', 'github', 'subject', p_subject, 'handle', 'u' || p_subject, 'name', null, 'avatar', null));
  if p_old then update oma_accounts set created_at = now() - interval '25 hours' where id = (select account_id from oma_identities where subject = p_subject); end if;
end $$;
create or replace function t_say(r json) returns text language sql as $$ select coalesce(r->>'error', (select coalesce(string_agg(x, ' ' order by x), '') from json_array_elements_text(r->'votes') x)) $$;
create or replace function t_vote(p_s text, p_field text, p_on boolean default true, p_place text default null, p_known json default t_known()) returns text language sql as $$
  select t_say(t_api('vote_set', json_build_object('session', t_s(p_s), 'field', p_field, 'on', p_on, 'known', p_known, 'place', p_place))) $$;
create or replace function t_mine(p_s text, p_known json default t_known()) returns json language sql as $$ select t_api('vote_mine', json_build_object('session', t_s(p_s), 'known', p_known)) $$;
create or replace function t_all(p_known json default t_known()) returns text language sql as $$
  select coalesce((select string_agg(key || '=' || value, ' ' order by key) from json_each_text(r->'votes')), '') || ' / ' || (r->>'voters') from t_api('vote_totals', json_build_object('known', p_known)) r $$;

select t_in('a', '11'), t_in('b', '12'), t_in('new', '13', false);
do $t$ begin
  perform t_eq(t_all(), ' / 0', 'no votes: nothing, and nobody');
  perform t_eq(t_vote('nobody', 'f1') || t_vote('nobody', 'f1', false) || (t_mine('nobody')->>'error'), repeat('not_signed_in', 3), 'no open session: nothing');
  perform t_eq(t_say(t_mine('a')) || (t_mine('a')->>'young'), 'false', 'none yet');
  perform t_eq(t_vote('a', 'f1'), 'f1', 'a vote');
  perform t_eq(t_vote('a', 'f1'), 'f1', 'twice is once');
  perform t_eq(t_vote('a', 'f2') || '|' || t_vote('a', 'f3'), 'f1 f2|f1 f2 f3', 'three fields');
  perform t_eq(t_vote('a', 'f4'), 'full', 'and no fourth');
  perform t_eq(t_vote('a', 'f1'), 'f1 f2 f3', 'the same field again is not a fourth');
  perform t_eq(t_vote('a', 'f1', false) || '|' || t_vote('a', 'f4'), 'f2 f3|f2 f3 f4', 'one taken back, another given');
  perform t_eq(t_vote('b', 'f2') || '|' || t_say(t_mine('a')), 'f2|f2 f3 f4', 'each person has their own');
  perform t_eq(t_vote('b', 'f3', false) || '|' || t_say(t_mine('a')), 'f2|f2 f3 f4', 'nobody takes back the vote of another');
  perform t_eq(t_all(), 'f2=2 f3=1 f4=1 / 2', 'the sums, and how many people');
  perform t_eq(t_vote('b', 'zz') || t_vote('b', null) || t_vote('b', 'F1') || t_vote('b', '') || t_vote('b', 'f1', true, null, '"f1"') || t_vote('b', 'f1', true, null, null), repeat('unknown', 6), 'only the fields of the list');
  perform t_eq(t_vote('b', 'x''y', true, null, '["x''y"]'), 'unknown', 'and only an id, whatever the list says');
  perform t_eq((select string_agg(key, ',' order by key) from json_object_keys(t_api('vote_totals', json_build_object('known', t_known()))) key), 'voters,votes', 'the public answer holds nothing else');
end $t$;

-- a field that leaves the list
do $t$ begin
  perform t_eq(t_all('["f3","f4","f5"]'), 'f3=1 f4=1 / 1', 'its votes no longer count, nor who had only that one');
  perform t_eq(t_say(t_mine('a', '["f1","f3","f4","f5"]')) || '|' || t_vote('a', 'f5', true, null, '["f1","f3","f4","f5"]'), 'f3 f4|f3 f4 f5', 'and its vote is free again');
  perform t_vote('a', 'f5', false);
end $t$;

-- a young account
do $t$ begin
  perform t_eq(t_vote('new', 'f5') || (t_mine('new')->>'young'), 'f5true', 'less than a day old: saved, and told');
  perform t_eq(t_all(), 'f2=2 f3=1 f4=1 / 2', 'not counted yet');
  update oma_accounts set created_at = now() - interval '24 hours 1 second' where id = (select account_id from oma_identities where subject = '13');
  perform t_eq(t_all() || (t_mine('new')->>'young'), 'f2=2 f3=1 f4=1 f5=1 / 3false', 'counted a day later, without doing anything');
end $t$;

-- the limits
do $t$ declare r text; begin
  for i in 1..100 loop r := t_vote('b', 'f1'); exit when r = 'too_fast'; perform t_vote('b', 'f1', false); end loop;
  perform t_eq(r || (select added from oma_vote_people p join oma_identities i using (account_id) where subject = '12'), 'too_fast60', '60 votes added in an hour');
  perform t_eq(t_vote('b', 'f2') || t_vote('b', 'f2', false), 'f2', 'what is chosen still says so, and can be taken back');
  update oma_vote_people set hour_at = now() - interval '61 minutes';
  perform t_eq(t_vote('b', 'f1'), 'f1', 'the next hour starts again');
  for i in 1..12 loop perform t_in('p' || i, (100 + i)::text); end loop;
  r := '';
  for i in 1..10 loop r := r || t_vote('p' || i, 'f1', true, repeat('a', 32)); end loop;
  perform t_eq(r, repeat('f1', 10), 'ten new voters of one address in a day');
  perform t_eq(t_vote('p11', 'f1', true, repeat('a', 32)) || '|' || t_say(t_mine('p11')), 'crowded|', 'the next is refused, and has no vote');
  perform t_eq(t_vote('p11', 'f1', true, repeat('b', 32)), 'f1', 'from another address it is not');
  perform t_eq(t_vote('p1', 'f2', true, repeat('a', 32)) || '|' || t_vote('p1', 'f3', true, repeat('b', 32)), 'f1 f2|f1 f2 f3', 'who has voted once goes on, from anywhere');
  perform t_eq((select string_agg(place || people, ' ' order by place) from oma_vote_places), repeat('a', 32) || '10 ' || repeat('b', 32) || '1', 'a person is counted once');
  update oma_vote_places set day = day - 1;
  r := t_vote('p12', 'f1', true, repeat('a', 32));
  perform t_eq(r || (select string_agg(place || people, ' ') from oma_vote_places), 'f1' || repeat('a', 32) || '1', 'the next day starts again, and the day before is deleted');
  update oma_vote_places set day = day - 1;
  perform t_all();
  perform t_eq((select count(*)::text from oma_vote_places), '0', 'counting the votes on a later day deletes them too');
  perform t_eq((select count(*)::text from information_schema.columns where table_name = 'oma_vote_places' and column_name ~ 'account'), '0', 'no account next to an address');
end $t$;

-- a deleted account takes its votes with it; an ended login has none
do $t$ declare v uuid := (select account_id from oma_identities where subject = '11'); begin
  update oma_auth_sessions set expires_at = now() - interval '1 second' where account_id = (select account_id from oma_identities where subject = '12');
  perform t_eq(t_vote('b', 'f3') || (t_mine('b')->>'error'), repeat('not_signed_in', 2), 'an ended login');
  delete from oma_accounts where id = v;
  perform t_eq((select count(*)::text from oma_field_votes where account_id = v) || (select count(*) from oma_vote_people where account_id = v), '00', 'nothing left of a deleted account');
end $t$;
