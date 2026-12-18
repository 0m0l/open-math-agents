-- 038_return_reason.sql. PENDING REVIEW, NOT APPLIED. Run in one transaction (psql -1 -v ON_ERROR_STOP=1 -f).
-- Idempotent. Schema merger_handoff only.
--
-- What: return_to_review(items) (028) gains a reason, as return_lane(items, why) (035) has one:
--   return_to_review(items bigint[], why text default null) sets disposition 'retry' AND review.returned_reason = why
-- on the undecided rows it returns, so a PR row's return says why (the sole publisher's "fetch-missing",
-- "fetch-wait-expired", "inputs-changed", "publisher-off", ...; tools/writer_publish.py return_to_review). Until now
-- returned_reason stayed null for PR rows. The reason is checked as return_lane checks it (and as 035's
-- review_returned_reason_check requires); null keeps 028's behaviour exactly.
--
-- How: the old signature return_to_review(bigint[]) is DROPPED and the new one created in this same transaction.
-- (CREATE OR REPLACE with an extra parameter would add a second overload next to the old one, and a call with one
-- argument would then be ambiguous.) The new parameter defaults to null, so a call with the old arity (code without
-- this change, a slot, an operator) still resolves to it and behaves as before. The EXECUTE grants the old function
-- had (other roles than its owner, e.g. oma_merger_writer) are carried over, as 035 does for offer(); PUBLIC is revoked
-- as in 028.
--
-- Version: schema_version ('038', 1). tools/writer_publish.py passes a reason only when the store names itself 038
-- revision 1 or later (RETURN_REASON_REVISION); on a store without it (028 alone, 035 without 038, after the rollback)
-- it calls return_to_review(items) as before. So the code and this migration can land in either order.
-- Needs 035 revision 12 or later (the returned_reason column and its check); refuses otherwise.
-- Rollback: 038_return_reason_rollback.sql (puts 028's function back, keeps the grants and the reasons already
-- written, removes the ('038', 1) row).
begin;
do $$
begin
    if to_regclass('merger_handoff.schema_version') is null
       or coalesce((select max(revision) from merger_handoff.schema_version where migration = '035'), 0) < 12 then
        raise exception '038 needs migration 035 revision 12 or later';
    end if;
end
$$;

create temp table if not exists return_to_review_grantees (role name primary key) on commit drop;
insert into return_to_review_grantees
    select r.rolname from pg_proc p cross join lateral aclexplode(p.proacl) a join pg_roles r on r.oid = a.grantee
    where p.pronamespace = 'merger_handoff'::regnamespace and p.proname = 'return_to_review'
      and a.privilege_type = 'EXECUTE' and a.grantee <> p.proowner
    on conflict do nothing;
drop function if exists merger_handoff.return_to_review(bigint[]);
drop function if exists merger_handoff.return_to_review(bigint[], text);

-- The original row and its path stay in storage for cold recovery. Release
-- only after the ordinary journal has a local copy, and never during a push.
create function merger_handoff.return_to_review(items bigint[], why text default null)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
begin
    if why is not null and why !~ '^[a-z][a-z0-9-]{0,39}( (proofs|statements|reductions)/[A-Za-z0-9_.''-]+[.]lean)?$' then
        raise exception 'invalid return reason';
    end if;
    perform 1 from publisher where singleton for update;
    if exists (select from attempt) then
        return false;
    end if;
    update review set disposition = 'retry', returned_reason = why where id = any(items) and disposition is null;
    return true;
end;
$$;
revoke execute on function merger_handoff.return_to_review(bigint[], text) from public;
do $do$
declare
    grantee name;
begin
    for grantee in select role from return_to_review_grantees loop
        execute format('grant execute on function merger_handoff.return_to_review(bigint[], text) to %I', grantee);
    end loop;
end;
$do$;

insert into merger_handoff.schema_version (migration, revision) values ('038', 1)
    on conflict (migration) do update set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);
commit;
