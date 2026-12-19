-- Rollback of 036_publisher_widen.sql. PENDING REVIEW, NOT APPLIED. Run in one transaction
-- (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent. Puts 035's defaults back where 036's values still stand (a value set by
-- hand since is left alone) and removes the ('036', 1) schema_version row. Roll back 036 before 035 (035's rollback
-- drops publisher_limits and schema_version altogether).
-- Order (PC-C1E-CHANGES.md, rollback): first the control's width back to 60 or less (or the control off and drained),
-- so no plan of more than 500 members is staged; this file then only lowers the limits. A sole publisher still running
-- wide reads stage_members every turn and plans at most what stage() accepts; with more than 5000 unacknowledged
-- credits, offers answer "full" until writer_credit.py has acknowledged them (035's backpressure), nothing is lost.
begin;
do $$
begin
    if to_regclass('merger_handoff.publisher_limits') is null then
        return;  -- 035 is not (or no longer) applied: nothing of 036 is left.
    end if;
    update merger_handoff.publisher_limits set stage_members = 500 where singleton and stage_members = 1500;
    update merger_handoff.publisher_limits set credit_stop = 5000 where singleton and credit_stop = 25000;
    if to_regclass('merger_handoff.schema_version') is not null then
        delete from merger_handoff.schema_version where migration = '036';
    end if;
end
$$;
commit;
