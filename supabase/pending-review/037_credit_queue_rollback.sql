-- Rollback of 037_credit_queue.sql. PENDING REVIEW, NOT APPLIED. Run in one transaction
-- (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent. Drops the four functions, the index and the three columns 037 added, and
-- removes the ('037', 1) schema_version row; nothing else is touched (028's and 035's functions were never changed).
-- Order: first unset OMA_CREDIT_BATCH on the merger (or leave it: writer_credit.py checks for the four functions every
-- pass and, without them, runs the per-row path). A row the bulk path deferred (next_attempt_at up to 6 h ahead) or
-- released to cool down (60 s) is made due at once (a released row at its kept place), as a failed row is after its
-- 5-minute lease in the per-row path; its failed tries are dropped with the column. Unacknowledged credits are kept, so
-- nothing owed is lost. Independent of 035's and 036's rollbacks: it can run before or after them.
-- A pass still running (round 8, round 9): the rollback first takes credit (and schema_version, where 035 made it) in
-- ACCESS EXCLUSIVE mode, in one LOCK statement before it reads or writes anything. That waits for any defer_credit or
-- release_credit in flight to commit and holds every later one (and every claim, offer or read of credit) until the
-- rollback commits. So the reset below sees every row a pass deferred before it, and no pass can defer a row after it:
-- a later defer_credit or release_credit fails once 037 is gone (its function or column), and that pass's rows keep
-- claim_credit's 5-minute lease, as on the per-row path. Without the lock, a pass deferring between the reset and the
-- commit left its rows up to 6 h ahead. The lock is taken at its final strength at once: at 973cbea the rollback took
-- SHARE ROW EXCLUSIVE, then the UPDATE, DROP INDEX and ALTER TABLE upgraded it to ACCESS EXCLUSIVE, and a session
-- holding a weaker lock on credit (a claim's ROW EXCLUSIVE, a reader's ACCESS SHARE) that then asked for a lock the
-- rollback's SHARE ROW EXCLUSIVE blocks could deadlock with that upgrade. Every unclaimed, unacknowledged row with a
-- future next_attempt_at is reset: only 037's functions set one (028's and 035's claims also set a claim). The lock
-- holds every use of credit back for the rollback's few ms.
begin;
do $$
declare
    tables text;
begin
    select string_agg(name, ', ' order by name) into tables
    from (values ('merger_handoff.credit'), ('merger_handoff.schema_version')) as t(name)
    where to_regclass(name) is not null;
    if tables is not null then
        execute 'lock table ' || tables || ' in access exclusive mode';
    end if;
end
$$;
-- (a statement of its own: its snapshot is taken once the lock is held, so it sees every deferral committed before)
do $$
begin
    if to_regclass('merger_handoff.credit') is null then
        return;  -- 028 is not applied: nothing of 037 can be there.
    end if;
    if exists (select from information_schema.columns where table_schema = 'merger_handoff' and table_name = 'credit'
               and column_name = 'place') then
        update merger_handoff.credit set next_attempt_at = least(coalesce(place, clock_timestamp()), clock_timestamp())
        where acknowledged_at is null and claim is null and next_attempt_at > clock_timestamp();
    else
        update merger_handoff.credit set next_attempt_at = clock_timestamp()
        where acknowledged_at is null and claim is null and next_attempt_at > clock_timestamp();
    end if;
    if to_regclass('merger_handoff.schema_version') is not null then
        delete from merger_handoff.schema_version where migration = '037';
    end if;
end
$$;
drop function if exists merger_handoff.claim_credit_queue(uuid, integer);
drop function if exists merger_handoff.release_credit(bigint, uuid, timestamptz);
drop function if exists merger_handoff.defer_credit(bigint, uuid);
drop function if exists merger_handoff.unresolved_credits(integer, interval);
drop index if exists merger_handoff.credit_failing;
alter table if exists merger_handoff.credit drop column if exists tries, drop column if exists first_failed_at,
    drop column if exists place;
commit;
