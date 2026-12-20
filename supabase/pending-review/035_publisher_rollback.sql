-- Rollback of 035_publisher.sql. PENDING REVIEW, NOT APPLIED. Run in one transaction
-- (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent. Restores every 028 function exactly as 028 wrote it and
-- drops what 035 added. Shadow rows (measurement only) are deleted. It refuses while an attempt is staged, and while
-- any batch or site row is undecided, was decided less than 72 h ago (the lanes' `wait` and their outboxes' replay read
-- outcome() for that long, and 028 has no outcome()), or has a credit its lane has not settled: switch the lanes off
-- (`.github/publisher-lanes` off) and let them drain first. Older, settled batch and site rows are deleted with their
-- credits (028's review cannot hold them). PR-lane rows, their dispositions and credits are kept.
-- Round 8: a batch or site credit must also be final at the site (D1, credit.final_paths: the lane recorded every file's
-- credit state there, finalize_lane_items): after a rollback the lanes' sweeps cannot tell the publisher's landings from
-- their own (the store answers "store 028"), and a receipt still owed at the site would be postponed by every sweep. A
-- credit settled here whose D1 record was lost (the lane died between the two) keeps the rollback refused: check the
-- site's owed list for its receipts, credit them (tools/site_batch.sh --sweep with the store still 035 does), then
-- SELECT merger_handoff.finalize_lane_items(lane, key, merge, paths) (key: the [batch] pull request, the [site] receipt number).
-- Upgrade and rollback notes on landing ownership (round 7-8): the lanes decide a [batch]/[site] commit is the
-- publisher's by its last line "Published-by: oma-sole-publisher" (tools/batch_lib.sh publisher_line) and only then ask
-- this store; a commit without it is a lane's own push. The sole publisher writes the line on every landing since round 5
-- and refuses to start unless it does (tools/writer_publish.py published_by_guard). No publisher has run live, so no
-- publisher landing without the line exists. Do not run a publisher build from before round 5 against this store; if
-- one ever landed, its landings must be settled by hand before this rollback (they are rows of lane batch/site here).
begin;

do $do$
begin
    if to_regclass('merger_handoff.review_file') is null then
        return;  -- 035 is not applied.
    end if;
    if exists (select from merger_handoff.attempt) then
        raise exception '035 rollback refused: a publication attempt is staged';
    end if;
    if exists (select from merger_handoff.review r where r.lane <> 'pr' and r.disposition is distinct from 'shadow'
               and (r.disposition is null
                    or coalesce(r.decided_at, r.offered_at, '-infinity'::timestamptz)
                       > clock_timestamp() - interval '72 hours'
                    or exists (select from merger_handoff.credit c
                               where c.review_id = r.id and c.acknowledged_at is null)
                    -- (round 8: every file's credit recorded at the site too, D1: finalize_lane_items; a receipt still
                    -- owed there after the rollback would be postponed by every later sweep, which a 028 store cannot
                    -- answer for)
                    or exists (select from merger_handoff.credit c join merger_handoff.review_file f on f.review_id = c.review_id
                               where c.review_id = r.id
                                 -- (read through to_jsonb: a 035 before round 8 has no final_paths, and none is final)
                                 and not coalesce(to_jsonb(c) -> 'final_paths' ? f.path, false)))) then
        raise exception '035 rollback refused: batch or site rows are undecided, decided within 72 h, unsettled, or not final at the site';
    end if;
    delete from merger_handoff.credit c using merger_handoff.review r
        where r.id = c.review_id and r.lane <> 'pr' and r.disposition is distinct from 'shadow';
    delete from merger_handoff.review where lane <> 'pr' and disposition is distinct from 'shadow';
end;
$do$;

delete from merger_handoff.review where disposition = 'shadow'
    and not exists (select from merger_handoff.credit c where c.review_id = review.id);
-- 028 grants admission for at most 75 s at a time.
update merger_handoff.publisher set admit_until = least(admit_until, clock_timestamp() + interval '75 seconds')
    where singleton and admit_until is not null;

-- offer() changes signature, so it is dropped and re-created: keep the EXECUTE grants it had (other roles than its
-- owner; PUBLIC is revoked below anyway) instead of relying on the operator to re-run the grant block.
create temp table if not exists offer_grantees (role name primary key) on commit drop;
insert into offer_grantees
    select r.rolname from pg_proc p cross join lateral aclexplode(p.proacl) a join pg_roles r on r.oid = a.grantee
    where p.pronamespace = 'merger_handoff'::regnamespace and p.proname = 'offer' and a.privilege_type = 'EXECUTE'
      and a.grantee <> p.proowner
    on conflict do nothing;
drop function if exists merger_handoff.offer(jsonb, integer, boolean);
drop function if exists merger_handoff.offer(jsonb, integer);
drop function if exists merger_handoff.review_state(text, text, merger_handoff.oid, text, timestamptz);
drop function if exists merger_handoff.admission(timestamptz, boolean);
drop function if exists merger_handoff.effective_limits();
drop function if exists merger_handoff.outcome(text, text, merger_handoff.oid);
drop function if exists merger_handoff.claim_credit_lane(text, uuid, integer);
drop function if exists merger_handoff.prune_shadow(interval);
drop function if exists merger_handoff.frontier(integer);
drop function if exists merger_handoff.stage(jsonb, integer);
drop function if exists merger_handoff.return_lane(bigint[], text);
drop function if exists merger_handoff.site_duplicate(bigint);
drop function if exists merger_handoff.claim_credit_lane(text, uuid, integer, text, merger_handoff.oid);
drop function if exists merger_handoff.frontier_by_lane(integer);
drop function if exists merger_handoff.settle_lane_items(text, merger_handoff.oid, text[]);
drop function if exists merger_handoff.settle_lane_items(text, text, merger_handoff.oid, text[]);
drop function if exists merger_handoff.lane_row_key(text, text);
drop function if exists merger_handoff.publisher_landings(text[]);
drop trigger if exists review_decided on merger_handoff.review;
drop function if exists merger_handoff.review_decided();

-- 028 definitions, verbatim.
create function merger_handoff.offer(item jsonb, pending_limit integer)
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    incoming review := jsonb_populate_record(null::review, item);
    existing review;
begin
    if pending_limit not between 1 and 512 or pending_limit is null then
        raise exception 'invalid pending limit';
    end if;
    perform 1 from publisher where singleton for update;
    select * into existing from review where pr = incoming.pr and head = incoming.head;
    if found then
        if existing.disposition is not null then
            return existing.disposition;
        end if;
        if (existing.checked_base, existing.policy_tree, existing.blob, existing.path, existing.mode, existing.queue_row)
               = (incoming.checked_base, incoming.policy_tree, incoming.blob, incoming.path, incoming.mode, incoming.queue_row) then
            return 'acknowledged';
        end if;
        return 'conflict';
    end if;
    if not exists (select from publisher where singleton and admit_until > clock_timestamp()) then
        return 'closed';
    end if;
    if exists (select from attempt a join lateral jsonb_to_recordset(a.members) m(id bigint) on true
        join review r on r.id = m.id where r.path = incoming.path and incoming.pr < r.pr) then
        return 'closed';
    end if;
    if ((select count(*) from review where disposition is null) >= pending_limit or
        (select count(*) from credit where acknowledged_at is null) >= 256) then
        return 'full';
    end if;
    insert into review (pr, head, checked_base, policy_tree, blob, path, mode, queue_row)
    values (incoming.pr, incoming.head, incoming.checked_base, incoming.policy_tree,
            incoming.blob, incoming.path, incoming.mode, incoming.queue_row);
    return 'acknowledged';
end;
$$;

do $do$
declare
    grantee name;
begin
    for grantee in select role from offer_grantees loop
        execute format('grant execute on function merger_handoff.offer(jsonb, integer) to %I', grantee);
    end loop;
end;
$do$;

create or replace function merger_handoff.admission(window_end timestamptz)
returns boolean language sql set search_path = merger_handoff, pg_catalog as $$
    with changed as (
        update publisher set admit_until = case when window_end is not null
            then least(window_end, clock_timestamp() + interval '75 seconds') end where singleton
        returning singleton
    ) select exists(select from changed);
$$;

create or replace function merger_handoff.review_state(
    number integer, revision merger_handoff.oid, file_path text
) returns text language sql stable set search_path = merger_handoff, pg_catalog as $$
    select case
        when exists (select from review where pr = number and head = revision and disposition = 'merged') then 'merged'
        when exists (select from review where pr = number and head = revision and disposition is null) then 'pending'
        when exists (select from review where file_path = path and pr < number and disposition is null) then 'blocked'
        else 'ordinary'
    end;
$$;

create or replace function merger_handoff.waiting()
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select * from review where disposition is null order by pr, id;
$$;

create or replace function merger_handoff.replay()
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select * from review where disposition is null or disposition = 'retry' order by pr, id;
$$;

create or replace function merger_handoff.completed()
returns table (pr integer, head merger_handoff.oid, merge merger_handoff.oid, queue_row text)
language sql stable set search_path = merger_handoff, pg_catalog as $$
    select r.pr, r.head, c.merge, r.queue_row from review r join credit c on c.review_id = r.id
    order by r.id;
$$;

create or replace function merger_handoff.pending(batch_width integer)
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select * from (
        select distinct on (path) * from review where disposition is null order by path, pr, id
    ) eligible order by pr, id limit greatest(0, least(batch_width, 64));
$$;

create or replace function merger_handoff.stage(plan jsonb)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    proposed attempt := jsonb_populate_record(null::attempt, plan);
    last_attempt timestamptz;
    member_count integer;
begin
    select greatest(attempted_at, settled_at) into last_attempt from publisher where singleton for update;
    if last_attempt + interval '90 seconds' > clock_timestamp() or exists (select from attempt) then
        return false;
    end if;
    member_count := jsonb_array_length(proposed.members);
    if member_count is null or member_count not between 1 and 64 or
       proposed.members -> -1 ->> 'merge' is distinct from proposed.main_after then
        return false;
    end if;
    if not (select count(distinct r.pr) = member_count and count(distinct r.path) = member_count
                   and count(distinct m.merge) = member_count
              from jsonb_to_recordset(proposed.members) m(id bigint, head oid, merge oid)
              join review r on r.id = m.id and r.head = m.head and r.disposition is null
             where not exists (select from review older where older.path = r.path and older.disposition is null
                                   and (older.pr, older.id) < (r.pr, r.id))) then
        return false;
    end if;
    insert into attempt (main_before, main_after, journal_before, journal_after, owner_before, owner_after, members)
    values (proposed.main_before, proposed.main_after, proposed.journal_before, proposed.journal_after,
            proposed.owner_before, proposed.owner_after, proposed.members);
    update publisher set attempted_at = clock_timestamp() where singleton;
    return true;
end;
$$;

create or replace function merger_handoff.release_fenced(owner_tip merger_handoff.oid, journal_tip merger_handoff.oid)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    last_attempt timestamptz;
begin
    select attempted_at into last_attempt from publisher where singleton for update;
    if owner_tip is null or last_attempt is null or last_attempt + interval '90 seconds' > clock_timestamp() then
        return false;
    end if;
    delete from attempt where singleton and owner_before <> owner_tip and owner_after <> owner_tip
        and journal_before is not distinct from journal_tip;
    if not found then
        return false;
    end if;
    update publisher set settled_at = clock_timestamp() where singleton;
    return true;
end;
$$;

create or replace function merger_handoff.claim_credit(token uuid, batch_size integer)
returns table (id bigint, pr integer, head merger_handoff.oid, merge merger_handoff.oid)
language sql set search_path = merger_handoff, pg_catalog as $$
    with selected as (
        select c.review_id from credit c
        where c.acknowledged_at is null and c.next_attempt_at <= statement_timestamp()
        order by c.next_attempt_at, c.review_id
        limit greatest(0, least(batch_size, 32)) for update skip locked
    ), claimed as (
        update credit c set claim = token, next_attempt_at = statement_timestamp() + interval '5 minutes'
        from selected s where c.review_id = s.review_id and token is not null
        returning c.review_id, c.merge
    )
    select r.id, r.pr, r.head, c.merge from claimed c join review r on r.id = c.review_id order by r.id;
$$;

create or replace function merger_handoff.cooled_down()
returns boolean language sql stable set search_path = merger_handoff, pg_catalog as $$
    select coalesce(greatest(attempted_at, settled_at) + interval '90 seconds' <= statement_timestamp(), true)
        and not exists (select from attempt)
    from publisher where singleton;
$$;

drop function if exists merger_handoff.eligible();
drop function if exists merger_handoff.crossed();
drop function if exists merger_handoff.split_crossed(integer);
drop function if exists merger_handoff.release_held(text, text);
drop function if exists merger_handoff.reserves(merger_handoff.review, text);
drop function if exists merger_handoff.path_order();
drop function if exists merger_handoff.finalize_lane_items(text, merger_handoff.oid, text[]);
drop function if exists merger_handoff.finalize_lane_items(text, text, merger_handoff.oid, text[]);
-- (round 11: a [site] set's rows and its link; rounds 9-10's split functions above are dropped for an older 035)
drop function if exists merger_handoff.offer_site(text, merger_handoff.oid, jsonb, integer, boolean);
drop table if exists merger_handoff.site_offer;
drop table if exists merger_handoff.schema_version;
drop function if exists merger_handoff.has_older(bigint);
drop table if exists merger_handoff.review_file;
drop index if exists merger_handoff.review_file_order;
drop index if exists merger_handoff.review_undecided;
drop index if exists merger_handoff.review_pr_head;
drop index if exists merger_handoff.credit_merge;
drop index if exists merger_handoff.review_site_receipts;

do $do$
begin
    if exists (select from information_schema.columns
               where table_schema = 'merger_handoff' and table_name = 'review' and column_name = 'lane') then
        alter table merger_handoff.review
            drop constraint if exists review_disposition_check,
            drop constraint if exists review_lane_check,
            drop constraint if exists review_ref_key_check,
            drop constraint if exists review_pr_lane_check,
            drop constraint if exists review_files_check,
            drop constraint if exists review_receipts_check,
            drop constraint if exists review_parents_check,
            drop constraint if exists review_lane_ref_key_head_key,
            drop constraint if exists review_landing_check,
            drop constraint if exists review_returned_reason_check,
            drop column lane, drop column ref_key, drop column filing_at, drop column files,
            drop column receipts, drop column parents, drop column offered_at,
            drop column if exists landing, drop column if exists returned_reason, drop column if exists filing_known,
            drop column if exists decided_at, drop column if exists split_until,
            alter column pr set not null,
            alter column policy_tree set not null,
            alter column blob set not null,
            alter column path set not null,
            alter column mode set not null,
            alter column queue_row set not null,
            add constraint review_disposition_check check (disposition in ('merged', 'retry')),
            add constraint review_pr_head_key unique (pr, head);
    end if;
    alter table merger_handoff.attempt drop column if exists sole;
    alter table merger_handoff.credit drop column if exists settled_paths, drop column if exists created_at,
        drop column if exists final_paths;
    if not exists (select from pg_constraint where conname = 'credit_merge_key'
                   and conrelid = 'merger_handoff.credit'::regclass) then
        -- (038, .github/landing-batch: PR rows landed in one commit S share credit.merge = S. Those credits are kept, so
        -- 028's unique (merge) is restored only when no two credits share a merge; else it stays off, with a notice)
        if exists (select from merger_handoff.credit group by merge having count(*) > 1) then
            raise notice '035 rollback: credits share a merge (038 landings): unique (merge) is not restored';
        else
            alter table merger_handoff.credit add constraint credit_merge_key unique (merge);
        end if;
    end if;
end;
$do$;
create index if not exists review_waiting on merger_handoff.review (path, pr, id) where disposition is null;
drop function if exists merger_handoff.oids_ok(text[]);
drop table if exists merger_handoff.publisher_limits;

revoke all on all tables in schema merger_handoff from public;
revoke all on all sequences in schema merger_handoff from public;
revoke execute on all functions in schema merger_handoff from public;

commit;
