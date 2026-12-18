-- Rollback of 038_return_reason.sql. PENDING REVIEW, NOT APPLIED. Run in one transaction
-- (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent. Puts 028's return_to_review(items bigint[]) back in place of
-- return_to_review(items bigint[], why text), with the same EXECUTE grants, and removes the ('038', 1) schema_version
-- row. Reasons already written stay in review.returned_reason (035's column; a re-offer clears it as before).
-- tools/writer_publish.py reads the ('038', ...) row before every PR-row return, so it goes back to the one-argument
-- call by itself; only a return that read the row just before the rollback committed can fail (once, with an error),
-- so run it while the sole publisher's control is off, or roll the code back first.
-- Roll back 038 before 035 (035's rollback drops schema_version and returned_reason).
begin;
create temp table if not exists return_to_review_grantees (role name primary key) on commit drop;
insert into return_to_review_grantees
    select r.rolname from pg_proc p cross join lateral aclexplode(p.proacl) a join pg_roles r on r.oid = a.grantee
    where p.pronamespace = 'merger_handoff'::regnamespace and p.proname = 'return_to_review'
      and a.privilege_type = 'EXECUTE' and a.grantee <> p.proowner
    on conflict do nothing;
drop function if exists merger_handoff.return_to_review(bigint[], text);
drop function if exists merger_handoff.return_to_review(bigint[]);

-- The original row and its path stay in storage for cold recovery. Release
-- only after the ordinary journal has a local copy, and never during a push.
create function merger_handoff.return_to_review(items bigint[])
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
begin
    perform 1 from publisher where singleton for update;
    if exists (select from attempt) then
        return false;
    end if;
    update review set disposition = 'retry' where id = any(items) and disposition is null;
    return true;
end;
$$;
revoke execute on function merger_handoff.return_to_review(bigint[]) from public;
do $do$
declare
    grantee name;
begin
    for grantee in select role from return_to_review_grantees loop
        execute format('grant execute on function merger_handoff.return_to_review(bigint[]) to %I', grantee);
    end loop;
    if to_regclass('merger_handoff.schema_version') is not null then
        delete from merger_handoff.schema_version where migration = '038';
    end if;
end;
$do$;
commit;
