-- Rollback of 039_pr_ingest.sql. PENDING REVIEW, NOT APPLIED. Idempotent.
-- 039 touches no other object, so dropping its own restores the schema exactly.
-- Switch .github/pr-ingest to off (and let a running page end) first.
begin;
drop view if exists merger_handoff.pr_ingest_pending;
drop function if exists merger_handoff.pr_ingest_through(interval);
drop function if exists merger_handoff.pr_ingest_page(jsonb);
drop function if exists merger_handoff.pr_ingest_fail(bigint);
drop function if exists merger_handoff.pr_ingest_begin(bigint);
drop table if exists merger_handoff.pr_ingest_file;
drop table if exists merger_handoff.pr_ingest_path;
drop table if exists merger_handoff.pr_ingest_pr;
drop table if exists merger_handoff.pr_ingest_state;
do $$
begin
    if to_regclass('merger_handoff.schema_version') is not null then
        delete from merger_handoff.schema_version where migration = '039';
    end if;
end $$;
commit;
