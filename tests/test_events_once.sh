#!/usr/bin/env bash
# supabase/migrations/035_events_once.sql on a scratch PostgreSQL database: 001 and 017 (oma_log as installed), two
# copies of an event written (as two sweeps at once did), then 035 twice (idempotent), then tests/events_once.sql, then
# the race itself: two sessions logging the same event at once write it once (017: twice).
# EVENTS_ONCE_BASE=1 skips 035 (the race then shows 017's double write: this test fails).
# Needs psql and createdb reaching a PostgreSQL 13+ server where the current role may create databases and roles.
# Run: bash tests/test_events_once.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_events_once_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
for f in 001_init 017_shortest_proof; do q -f "supabase/migrations/$f.sql"; done
q -c "insert into oma_events (kind, problem_id, handle, detail) values ('formalized', 'Example.dup', 'first', 'd1'),
  ('formalized', 'Example.dup', 'second', 'd1'), ('claim', 'Example.dup', 'x', 'd1'), ('claim', 'Example.dup', 'y', 'd1')"
if [[ -z ${EVENTS_ONCE_BASE:-} ]]; then
  for f in 035_events_once 035_events_once; do q -f "supabase/migrations/$f.sql"; done
  out=$(q -f tests/events_once.sql 2>&1) || { echo "$out"; echo "FAIL: tests/events_once.sql"; exit 1; }
  ok=$(printf '%s\n' "$out" | grep -c 'NOTICE:  ok' || true)
  [ "$ok" -ge 4 ] || { echo "$out"; echo "FAIL: only $ok checks ran"; exit 1; }
fi
# the race: session A logs the event and holds its transaction 2 s; session B logs the same meanwhile
q -c "begin; select oma_log('formalized', 'Example.race', 'a', 'd1'); select pg_sleep(2); commit;" > /dev/null &
a=$!
sleep 0.7
b=$(psql -XqtA -v ON_ERROR_STOP=1 -d "$db" -c "select oma_log('formalized', 'Example.race', 'b', 'd1')")
wait "$a"
n=$(psql -Xqt -d "$db" -c "select count(*) from oma_events where problem_id = 'Example.race'" | tr -d ' ')
[[ $n == 1 && $b == *duplicate* ]] || { echo "FAIL: the race wrote $n events (B answered $b)"; exit 1; }
echo "events once (SQL): ${ok:-0} checks and the race passed"
