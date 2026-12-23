-- Who gets a GitHub name held for nobody (supabase/migrations/044_held_names.sql), through oma_api. Run by
-- tests/test_account_migrations.sh after the migrations; everything is rolled back.
begin;
create function pg_temp.eq(got text, want text, what text) returns void language plpgsql as $$
begin
  if got is distinct from want then raise exception 'FAIL %: got %, want %', what, got, want; end if;
  raise notice 'ok %', what;
end $$;
set local session_replication_role = replica; -- the credits alone, without the problems they point at
delete from oma_solutions; delete from oma_reductions; delete from oma_github_names;
insert into oma_github_names (name, subject, since) values ('held', '0', '2026-12-10'), ('shared', '0', '2026-12-10'), ('site', '0', '2026-12-10'),
  ('late', '0', '2026-12-10'), ('owned', '55', '2026-12-10'), ('many', '0', '2026-12-10');
create function pg_temp.credit(who text, url text, at text) returns void language sql as $$
  insert into oma_solutions (id, problem_id, handle, pr_url, verdict, created_at) values (gen_random_uuid(), 'p', who, url, 'accepted', at::timestamptz) $$;
select pg_temp.credit('Held', 'https://github.com/lefttosolve2/open-math-agents/pull/12#proofs/a.lean', '2026-12-01'),
  pg_temp.credit('held', 'https://github.com/lefttosolve2/open-math-agents/pull/12#proofs/b.lean', '2026-12-01'),
  pg_temp.credit('held', 'https://github.com/lefttosolve2/open-math-agents/pull/123', '2026-12-02'),
  pg_temp.credit('held', 'https://github.com/lefttosolve2/open-math-agents/pull/99', '2026-12-11'),
  pg_temp.credit('held', 'https://lefttosolve.com/r/5#proofs/c.lean', '2026-12-01'),
  pg_temp.credit('shared', 'https://github.com/lefttosolve2/open-math-agents/pull/20#proofs/a.lean', '2026-12-01'),
  pg_temp.credit('other', 'https://github.com/lefttosolve2/open-math-agents/pull/20#proofs/b.lean', '2026-12-01'),
  pg_temp.credit('site', 'https://lefttosolve.com/r/6#proofs/a.lean', '2026-12-01'),
  pg_temp.credit('late', 'https://github.com/lefttosolve2/open-math-agents/pull/30', '2026-12-11'),
  pg_temp.credit('owned', 'https://github.com/lefttosolve2/open-math-agents/pull/40', '2026-12-01');
select pg_temp.credit('many', 'https://github.com/lefttosolve2/open-math-agents/pull/' || n, '2026-12-01') from generate_series(51, 59) n;
insert into oma_reductions (id, problem_id, handle, pr_url, hyps, module, created_at) values ('r', 'p', 'held', 'https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14', 2, 'm', '2026-12-03');
set local session_replication_role = origin;

create function pg_temp.held(who text) returns text language sql as $$ select oma_auth_held_name(who)::jsonb::text $$;
create function pg_temp.give(who text, id text, prs text) returns text language sql as $$ select oma_auth_give_name(who, id, prs::json)->>'ok' $$;
create function pg_temp.owner(who text) returns text language sql as $$ select subject from oma_github_names where name = who $$;
select pg_temp.eq(pg_temp.held('HELD'), '[12, 14, 123]', 'its pull requests of both kinds, each once, none credited after it was held'),
  pg_temp.eq(pg_temp.held('many'), '[51, 55, 59]', 'three at most: first, middle, last'),
  pg_temp.eq(pg_temp.held('shared'), null, 'a pull request credited to two people says nothing'),
  pg_temp.eq(pg_temp.held('site'), null, 'files of the site are no pull request'),
  pg_temp.eq(pg_temp.held('late'), null, 'nor is one credited after the name was held'),
  pg_temp.eq(pg_temp.held('owned'), null, 'a name that an id has is not held'),
  pg_temp.eq(pg_temp.held('nobody'), null, 'nor is an unknown one'),
  pg_temp.eq(pg_temp.held(null), null, 'nor is none');

-- As today: a login under a held name has no name
insert into oma_accounts (id) values ('00000000-0000-4000-8000-0000000000a1'), ('00000000-0000-4000-8000-0000000000a2');
create function pg_temp.login(acc text, id text, who text) returns text language plpgsql as $$
declare r json; begin
  r := oma_auth_link('login', null, encode(sha256(convert_to(id || clock_timestamp()::text, 'utf8')), 'hex'), 3600, 'github', id, who, null, null);
  if r->>'ok' is distinct from 'true' then raise exception 'FAIL login: %', r; end if;
  return (select handle from oma_identities where provider = 'github' and subject = id);
end $$;
select pg_temp.eq(pg_temp.login('a1', '77', 'Held'), null, 'before: no name');
select pg_temp.eq(pg_temp.give('held', '77', '[]'), 'false', 'only on pull requests'),
  pg_temp.eq(pg_temp.give('held', '0', '[12, 14, 123]'), 'false', 'never to nobody'),
  pg_temp.eq(pg_temp.give('held', null, '[12, 14, 123]'), 'false', 'nor to no id'),
  pg_temp.eq(pg_temp.give('shared', '77', null), 'false', 'nor without a pull request'),
  pg_temp.eq(pg_temp.give('owned', '77', '[40]'), 'false', 'nor a name that an id has');
select pg_temp.eq(pg_temp.owner('held') || pg_temp.owner('shared') || pg_temp.owner('owned'), '0055', 'nothing moved');
select pg_temp.eq(pg_temp.give('Held', '77', '[12, 14, 123]'), 'true', 'given');
select pg_temp.eq((select subject || ' on ' || proof from oma_github_names where name = 'held'), '77 on 12 14 123', 'to that id, with what it was given on');
select pg_temp.eq(pg_temp.login('a1', '77', 'Held'), 'Held', 'the next login has its name'),
  pg_temp.eq(pg_temp.login('a2', '78', 'held'), null, 'another id under it has none');
select pg_temp.eq((select handle from oma_identities where subject = '77'), null, 'as 030 says, GitHub just gave the name to another');
select pg_temp.eq(pg_temp.give('held', '78', '[12, 14, 123]'), 'false', 'given once'),
  pg_temp.eq(pg_temp.owner('held'), '77', 'and kept');
update oma_identities set handle = 'Held' where subject = '77';
with u as (update oma_github_names set subject = '0', proof = null where proof is not null returning name) update oma_identities i set handle = null from u where i.provider = 'github' and lower(i.handle) = u.name;
select pg_temp.eq(pg_temp.owner('held'), '0', 'the undo of docs/auth-setup.md');
select pg_temp.eq((select count(*)::text from oma_identities where lower(handle) = 'held'), '0', 'and no account keeps the page');
rollback;
