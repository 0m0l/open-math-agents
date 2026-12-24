#!/usr/bin/env bash
# The votes for the next fields (supabase/migrations/054_field_votes.sql) on a scratch PostgreSQL database: every migration of the repository
# before it, 054 twice, what it may touch, then tests/vote_sql_test.sql through oma_api. Same needs as tests/test_auth_sql.sh.
# Run: bash tests/test_vote_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
new=supabase/migrations/054_field_votes.sql; back=supabase/operations/054_field_votes_rollback.sql
db="oma_vote_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@" 2> >(grep -v 'NOTICE:' >&2 || true); }
api() { q -At -c "select pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure)"; }
left() { q -At -c "select count(*) from pg_class where relname ~ '^oma_(vote|field_vote)'"; }
# everything there is but the new names, as text
seen() { q -At -c "select 'fn', p.oid::regprocedure, p.proacl::text, md5(p.prosrc) from pg_proc p join pg_namespace s on s.oid = p.pronamespace
    where s.nspname in ('public', 'oma_private') and p.proname !~ '^(oma_vote|t_)' and p.proname <> 'oma_api' order by 2;
  select 'rel', c.oid::regclass, c.relacl::text, c.relrowsecurity from pg_class c join pg_namespace s on s.oid = c.relnamespace where s.nspname in ('public', 'oma_private') and c.relname !~ '^oma_(vote|field_vote)' order by 2;
  select 'con', conrelid::regclass, conname, pg_get_constraintdef(oid) from pg_constraint where conrelid::regclass::text !~ 'oma_(vote|field_vote)' order by 2, 3;"; }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
q -c "alter default privileges in schema public grant all on tables to anon, authenticated, service_role;
  alter default privileges in schema public grant execute on functions to anon, authenticated, service_role;"
for f in supabase/migrations/0[0-2][0-9]_*.sql; do q -f "$f" >/dev/null; done
if q -f $new >/dev/null 2>&1; then echo "FAIL: 054 applied without 030"; exit 1; fi
[ "$(left)" = 0 ] || { echo "FAIL: a refused 054 left something behind"; exit 1; }
for f in $(ls supabase/migrations/0[3-5][0-9]_*.sql | grep -v "$new"); do q -f "$f" >/dev/null; done
was=$(seen); before=$(api)
q -f $new; once=$(api); q -f $new
[ "$once" = "$(api)" ] || { echo "FAIL: the second time changed oma_api again"; exit 1; }
[ "$was" = "$(seen)" ] || { echo "FAIL: something that existed before is different"; diff <(echo "$was") <(seen) | head; exit 1; }
if diff <(echo "$before") <(echo "$once") | grep -q '^<'; then echo "FAIL: oma_api lost or changed a line"; exit 1; fi
n=$(q -At -c "select count(*), count(distinct m[1]) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''(vote_[a-z]+)'' then', 'g') m")
[ "$n" = "3|3" ] || { echo "FAIL: vote branches in oma_api, all and distinct: $n, not 3|3"; exit 1; }
open=$(q -At -c "select string_agg(x, ', ') from (
  select r || ' ' || p.oid::regprocedure::text as x from pg_proc p, unnest(array['anon','authenticated']) r where p.proname ~ '^oma_vote' and has_function_privilege(r, p.oid, 'execute')
  union all select r || ' ' || c.relname from pg_class c, unnest(array['anon','authenticated']) r where c.relkind = 'r' and c.relname ~ '^oma_(vote|field_vote)' and (has_table_privilege(r, c.oid, 'select,insert,update,delete') or not c.relrowsecurity)) s")
[ -z "$open" ] || { echo "FAIL: reachable without the secret: $open"; exit 1; }
# the rollback, twice, gives oma_api back as it was; then 054 again
for i in 1 2; do q -f $back; done
[ "$before" = "$(api)" ] && [ "$was" = "$(seen)" ] || { echo "FAIL: the rollback did not give back what was there"; exit 1; }
[ "$(left)" = 0 ] || { echo "FAIL: the rollback left something behind"; exit 1; }
q -f $new
[ "$once" = "$(api)" ] || { echo "FAIL: 054 after its rollback is different"; exit 1; }
out=$(psql -Xq -v ON_ERROR_STOP=1 -d "$db" -f tests/vote_sql_test.sql 2>&1) || { printf '%s\n' "$out" | grep -m1 ERROR; echo "FAIL: tests/vote_sql_test.sql"; exit 1; }
ok=$(printf '%s\n' "$out" | grep -c 'NOTICE:  ok' || true)
[ "$ok" -ge 33 ] || { echo "$out"; echo "FAIL: only $ok checks ran"; exit 1; }
# five at once for the three votes of one person (the first is still open when the others arrive), and twelve new people at once for the
# ten places of one address
q -c "select t_in('r1', '77'), t_vote('r1', 'f1'), t_vote('r1', 'f1', false); select t_in('s' || g, (200 + g)::text) from generate_series(1, 12) g; delete from oma_vote_places;" >/dev/null
q -At -c "begin; select t_vote('r1', 'f1'); select pg_sleep(1.5); commit;" >/dev/null & sleep 0.5
for t in 2 3 4 5; do q -At -c "select t_vote('r1', 'f$t')" >/dev/null & done
for t in $(seq 12); do q -At -c "select t_vote('s$t', 'f1', true, repeat('c', 32))" >/dev/null & done; wait
n=$(q -At -c "select count(*) filter (where subject = '77'), count(*) filter (where subject::int between 201 and 212) from oma_field_votes join oma_identities using (account_id) where subject ~ '^[0-9]+$'")
[ "$n" = "3|10" ] || { echo "FAIL: at once: $n, not 3 votes and 10 new voters"; exit 1; }
echo "vote_sql_test: $ok checks passed; 054 applied twice, nothing else changed; 3 votes and 10 new voters are kept under requests at once; the rollback gives back what was there"
