-- Run on a disposable database built from supabase/migrations 001 and 017 (oma_log), with 035_events_once.sql applied
-- after duplicates were written (tests/test_events_once.sh sets that up). A 'formalized' or 'shorter' event is logged
-- once per kind, problem and detail; 017's answers are kept. Problem ids and handles are EXAMPLES. Rolled back.
begin;
do $test$
declare r json;
begin
  -- the duplicates written before 035 (two sweeps at once): the earliest kept, the copy removed
  if (select count(*) from oma_events where kind = 'formalized' and problem_id = 'Example.dup') <> 1 then raise exception 'duplicates kept'; end if;
  if (select handle from oma_events where kind = 'formalized' and problem_id = 'Example.dup') <> 'first' then raise exception 'not the earliest kept'; end if;
  if (select count(*) from oma_events where kind = 'claim' and problem_id = 'Example.dup') <> 2 then raise exception 'another kind touched'; end if;
  raise notice 'ok duplicates removed';
  -- logged again: duplicate, nothing written, no lease settled
  insert into oma_leases (problem_id, handle) values ('Example.dup', 'carol');
  r := oma_log('formalized', 'Example.dup', 'later', 'd1');
  if r::text <> '{"ok" : true, "duplicate" : true}' then raise exception 'answer %', r; end if;
  if (select count(*) from oma_events where kind = 'formalized' and problem_id = 'Example.dup') <> 1 then raise exception 'a duplicate written'; end if;
  if (select status from oma_leases where problem_id = 'Example.dup') <> 'active' then raise exception 'a duplicate settled a lease'; end if;
  raise notice 'ok duplicate answered';
  -- a new event: written, leases settled; another detail is another event
  r := oma_log('formalized', 'Example.new', 'alice', 'd1');
  if r::text <> '{"ok" : true}' then raise exception 'answer %', r; end if;
  r := oma_log('formalized', 'Example.new', 'alice', 'd2');
  if r::text <> '{"ok" : true}' then raise exception 'another detail: %', r; end if;
  if (select status from oma_leases where problem_id = 'Example.dup') <> 'active' then raise exception 'wrong lease'; end if;
  insert into oma_leases (problem_id, handle) values ('Example.new2', 'dave');
  perform oma_log('formalized', 'Example.new2', 'alice', 'd1');
  if (select status from oma_leases where problem_id = 'Example.new2') <> 'settled' then raise exception 'lease not settled'; end if;
  raise notice 'ok new event';
  -- 'shorter' the same; a null detail is never a duplicate (as 017); another kind: bad_kind
  perform oma_log('shorter', 'Example.s', 'bob', '120');
  if (oma_log('shorter', 'Example.s', 'eve', '120'))::text <> '{"ok" : true, "duplicate" : true}' then raise exception 'shorter twice'; end if;
  perform oma_log('shorter', 'Example.n', 'bob', null); perform oma_log('shorter', 'Example.n', 'bob', null);
  if (select count(*) from oma_events where problem_id = 'Example.n') <> 2 then raise exception 'null detail deduplicated'; end if;
  if (oma_log('claim', 'Example.s', 'bob', 'x'))::text <> '{"error" : "bad_kind"}' then raise exception 'bad_kind'; end if;
  raise notice 'ok shorter, null, bad_kind';
end $test$;
rollback;
