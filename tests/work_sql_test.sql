-- The rules of supabase/migrations/042_account_work.sql through oma_api. Run by tests/test_work_sql.sh.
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
create or replace function t_gh(p_session text) returns json language sql as $$
  select i from json_array_elements(t_api('auth_session', json_build_object('id_hash', t_s(p_session)))->'identities') i where i->>'provider' = 'github' $$;

-- when GitHub last vouched for the name
select t_in('s1', '11', 'Ada');
update oma_identities set updated_at = now() - interval '3 days', linked_at = now() - interval '9 days' where subject = '11';
do $t$ begin
  perform t_eq((now() - (t_gh('s1')->>'verified_at')::timestamptz > interval '2 days')::text, 'true', 'an old login says when it was');
  perform t_eq(t_gh('s1')->>'handle', 'Ada', 'the other fields are as before');
  perform t_eq(t_gh('s1')->>'github_id', '11', 'the Worker gets the number of the GitHub account');
end $t$;
alter table oma_identities disable trigger user; -- (038 wants a proof before a second login is added)
insert into oma_identities (account_id, provider, subject) select account_id, 'google', 'private-number' from oma_identities where subject = '11';
alter table oma_identities enable trigger user;
do $t$ begin
  perform t_eq((t_api('auth_session', json_build_object('id_hash', t_s('s1')))::text ~ 'private-number')::text, 'false', 'no other login gives its number');
end $t$;
select t_in('s2', '11', 'Ada');
do $t$ begin
  perform t_eq((now() - (t_gh('s1')->>'verified_at')::timestamptz < interval '1 minute')::text, 'true', 'logging in with GitHub renews it, for every session of the account');
end $t$;
select t_in('s3', '12', 'Ada');
do $t$ begin
  perform t_eq(t_gh('s3')->>'handle', null, 'another GitHub account under the same name has no name here');
end $t$;

-- the desk sessions of a name
insert into oma_leases (id, problem_id, handle, agent, ip_hash, status, reason, created_at, beat_at, ended_at) values
  ('00000000-0000-4000-8000-0000000000a1', 'p1', 'Ada', 'codex', 'secret-key', 'submitted', 'submitted', now() - interval '5 hours', now() - interval '5 hours', now() - interval '3 hours'),
  ('00000000-0000-4000-8000-0000000000a2', 'p2', 'ada', null, 'secret-key', 'expired', null, now() - interval '50 hours', now() - interval '49 hours', now() - interval '1 hour'),
  ('00000000-0000-4000-8000-0000000000a3', 'p3', 'Ada', null, 'secret-key', 'active', null, now() - interval '10 minutes', now() - interval '1 minute', null),
  ('00000000-0000-4000-8000-0000000000a4', 'p4', 'Ada', null, 'secret-key', 'active', null, now() - interval '100 days', now() - interval '100 days', null),
  ('00000000-0000-4000-8000-0000000000b1', 'p5', 'Bob', null, 'secret-key', 'released', 'too hard', now() - interval '1 hour', now(), now());
insert into oma_events (kind, problem_id, handle, detail) values ('note', 'p1', 'Ada', 'a note of Ada'), ('note', 'p1', 'Bob', 'a note of Bob'), ('claim', 'p1', 'Ada', null);
do $t$ declare r json := t_api('work_desk', '{"names":["Ada","ada","Bob"]}'); begin
  perform t_eq(r->'counts'->>'submitted' || (r->'counts'->>'expired') || (r->'counts'->>'open') || (r->'counts'->>'silent'), '1111', 'one of each state; active without a beat is silent');
  perform t_eq((select string_agg(x->>'problem', ' ' order by x->>'problem') from json_array_elements(r->'rows') x), 'p1 p2 p3 p4', 'both spellings, and nobody else even when asked');
  perform t_eq(r->'rows'->0->>'problem', 'p3', 'newest first');
  perform t_eq(r->>'hours', '3.2', 'hours: to the end, or to the last beat when it expired or is active');
  perform t_eq((select sum((x->>1)::int)::text from json_array_elements(r->'days') x), '3', 'days: the last 60 only');
  perform t_eq(json_array_length(r->'notes')::text || (r->'notes'->0->>'text'), '1a note of Ada', 'their notes only');
  perform t_eq((r::text ~ '0000000000a1|secret-key')::text, 'false', 'no session id and no address key');
end $t$;
do $t$ declare r json := t_api('work_desk', '{"names":["nobody"]}'); begin
  perform t_eq(r->>'counts' || (r->>'rows') || (r->>'days') || (r->>'notes') || (r->>'hours'), '{}[][][]0', 'nobody: empty, not null');
  perform t_eq((t_api('work_desk', '{"names":[]}')->>'rows'), '[]', 'no name: empty');
end $t$;
do $t$ begin
  perform oma_api('wrong', 'work_desk', '{"names":["Ada"]}');
  raise exception 'FAIL wrong secret accepted';
exception when others then
  if sqlerrm like 'FAIL%' then raise; end if;
  raise notice 'ok wrong secret refused';
end $t$;
