-- Rollback of 038_landing_batch.sql. PENDING REVIEW, NOT APPLIED. Run in one transaction
-- (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent. Puts 035's stage(plan, gap_seconds) back exactly and removes the
-- ('038', 1) schema_version row. Order: .github/landing-batch off (or shadow) first and one publisher turn settled, so
-- no landing plan is staged; this file refuses while ANY attempt is staged (a staged landing plan would then be
-- unconfirmable by nobody but its publisher). Landed rows keep their credit: credit.merge was never unique (035), and a
-- shared S is read by publisher_landings(), outcome() and settle_lane_items() as any [site] commit is. Roll back 038
-- before 035 (035's rollback drops stage(plan, gap_seconds) and schema_version altogether).
-- Rolling back the database never rolls back the readers: keep the readers 038 ships (tools/credit.sh, credit_retries.py,
-- batch_pr.sh, batch_lib.sh, land_audit.py, site_batch.sh, site_split.sh) deployed for at least HOLD_HOURS + 7 days
-- after the last [land] landing, whether or not this file is run: older ones refuse or misread an S landing (credit.sh
-- refuses S as a merge; an older batch_pr.sh reads S's whole first-parent diff as one batch and its PR-wide paid marker).
begin;
do $$
begin
    if to_regclass('merger_handoff.attempt') is null then
        return;  -- 035 is not (or no longer) applied: nothing of 038 is left.
    end if;
    lock table merger_handoff.publisher in exclusive mode;
    if exists (select from merger_handoff.attempt) then
        raise exception '038 rollback refused: a publication attempt is staged';
    end if;
    if to_regclass('merger_handoff.schema_version') is not null then
        delete from merger_handoff.schema_version where migration = '038';
    end if;
end
$$;
do $$
begin
    if to_regprocedure('merger_handoff.stage(jsonb, integer)') is null then
        return;
    end if;
    execute $body$
create or replace function merger_handoff.stage(plan jsonb, gap_seconds integer)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $fn$
declare
    proposed attempt := jsonb_populate_record(null::attempt, plan);
    last_start timestamptz;
    last_settle timestamptz;
    member_count integer;
    limits publisher_limits;
begin
    if gap_seconds is null or gap_seconds not between 0 and 3600 then
        raise exception 'invalid push gap';
    end if;
    select attempted_at, settled_at into last_start, last_settle from publisher where singleton for update;
    select * into limits from effective_limits();
    if last_start + make_interval(secs => gap_seconds) > clock_timestamp() or last_settle > clock_timestamp()
       or exists (select from attempt) then
        return false;
    end if;
    member_count := jsonb_array_length(proposed.members);
    if member_count is null or member_count not between 1 and limits.stage_members or
       proposed.members -> -1 ->> 'merge' is distinct from proposed.main_after then
        return false;
    end if;
    if not (select count(distinct r.id) = member_count and count(*) = member_count
                   -- every member, a [site] one too, names the commit it lands in (confirm() credits that merge).
                   and count(m.merge) = member_count
                   and count(distinct m.merge) filter (where r.lane <> 'site') = count(*) filter (where r.lane <> 'site')
                   and not exists (select from jsonb_to_recordset(proposed.members) s(id bigint, merge oid)
                                   join review rs on rs.id = s.id and rs.lane = 'site'
                                   join jsonb_to_recordset(proposed.members) o(id bigint, merge oid) on o.merge = s.merge
                                   join review ro on ro.id = o.id and ro.lane <> 'site')
                   and bool_and(r.id in (select merger_handoff.eligible()))
              from jsonb_to_recordset(proposed.members) m(id bigint, head oid, merge oid)
              join review r on r.id = m.id and r.head = m.head and r.disposition is null) then
        return false;
    end if;
    if exists (select from jsonb_to_recordset(proposed.members) m(id bigint)
               join review_file f on f.review_id = m.id group by f.path having count(*) > 1) then
        return false;
    end if;
    insert into attempt (main_before, main_after, journal_before, journal_after, owner_before, owner_after, members, sole)
    values (proposed.main_before, proposed.main_after, proposed.journal_before, proposed.journal_after,
            proposed.owner_before, proposed.owner_after, proposed.members, true);
    update publisher set attempted_at = clock_timestamp() where singleton;
    return true;
end;
$fn$;
    $body$;
end
$$;
commit;
