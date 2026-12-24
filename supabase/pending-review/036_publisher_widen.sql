-- 036_publisher_widen.sql (Phase C, C1e). PENDING REVIEW, NOT APPLIED. Run in one transaction
-- (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent. Data only: no table, column, default, function or grant changes.
--
-- What: the sole publisher's limits row (035 publisher_limits) for publication wider than 60 rows per turn
-- (.github/merger-publisher "use <expiry> <width>" with a width of up to 200, tools/writer_publish.py MAX_WIDTH):
--   stage_members  500 -> 1500  (a 200-row PR chain plus [batch] commits plus up to ~1,300 [site] receipt rows)
--   credit_stop   5000 -> 25000 (five times the rows land per hour; the unacknowledged-credit stop scales with them)
-- Only a value still at 035's default is raised: a value an operator set by hand is left alone.
--
-- Why a new file (036) and not 035 revision 13: 035's insert is "on conflict do nothing", so editing its defaults would
-- change nothing on a store that already has the row (the live one): an UPDATE is needed in any case. 035's header,
-- tests (tests/test_publisher_migration.sh shape and limits) and rollback describe its own defaults, and the lanes key
-- their trust in publisher_landings() on ('035', revision >= 7); a separate, data-only 036 leaves all of that as it is,
-- has its own rollback (036_publisher_widen_rollback.sql) and its own schema_version row ('036', 1). It refuses to run
-- unless 035 revision 12 or later is in place (chained after 035).
--
-- Effect: none while the sole publisher's switch is off. effective_limits() answers 028's constants (stage members 64,
-- credit stop 256) unless the sole publisher's admission has set in_use; then these values apply, AT ANY WIDTH:
--   credit_stop: 25000 as soon as the sole publisher is in use, even at width 60 (offers answer "full" only past
--                25000 unacknowledged credits instead of 5000; the stop is a backpressure limit, nothing is lost);
--   stage_members: 1500, but the publisher plans at most 500 members for a width of 60 or less
--                (tools/writer_publish.py member_cap) and, for a wider control, at most min(1500, effective
--                stage_members), so plans stay as before until the control names a width above 60, and a wide control
--                on a store without 036 plans what stage() accepts (500).
begin;
do $$
begin
    if to_regclass('merger_handoff.schema_version') is null
       or to_regclass('merger_handoff.publisher_limits') is null
       or coalesce((select max(revision) from merger_handoff.schema_version where migration = '035'), 0) < 12 then
        raise exception '036 needs migration 035 revision 12 or later';
    end if;
end
$$;
update merger_handoff.publisher_limits set stage_members = 1500 where singleton and stage_members = 500;
update merger_handoff.publisher_limits set credit_stop = 25000 where singleton and credit_stop = 5000;
insert into merger_handoff.schema_version (migration, revision) values ('036', 1)
    on conflict (migration) do update set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);
commit;
