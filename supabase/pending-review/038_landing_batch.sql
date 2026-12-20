-- 038_landing_batch.sql (Phase C, server-side batching step 3: one-commit landings + PR seals). PENDING REVIEW, NOT
-- APPLIED. Run in one transaction (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent. Refuses unless 035 revision 12 or later
-- is in place. Rollback: 038_landing_batch_rollback.sql.
--
-- What: the sole publisher's stage(plan, gap_seconds) also takes a LANDING plan (tools/writer_publish.py land_plan,
-- .github/landing-batch "use <expiry>"): plan.landing = {"commit": S, "seals": [seal, ...]}.
--   * every member, of every lane (pr, batch, site), names S as its merge: the PR and [batch] members share it (035
--     requires a distinct merge per pr/batch member, and no site member sharing one with them);
--   * main_after is the last seal (S when nothing is sealed), not the last member's merge (035: equal);
--   * at most one seal per member; every commit id well formed. Membership, heads, eligibility (first on every path),
--     the member limit and "each file once per push" are 035's checks, unchanged.
--   * (r2) landing.heads, the heads the seals take as parents, is exactly the set of distinct heads of the plan's PR and
--     [batch] members (the chain's second parents: the switch off makes the same heads ancestors of main), each once;
--     a seal when there is a head, never more seals than heads. Nothing else decides a seal (no other row, no other
--     turn): a pull request's files and its seal are always in the same push.
-- Rollback: .github/landing-batch off (or shadow) is the rollback of behaviour. Keep the readers this change ships
-- (tools/credit.sh, credit_retries.py, batch_pr.sh, batch_lib.sh, land_audit.py, site_batch.sh, site_split.sh) deployed
-- for at least HOLD_HOURS + 7 days after the last landing: older ones refuse or misread an S landing (credit.sh refuses S
-- as a merge; an older batch_pr.sh reads S's whole first-parent diff as one batch). 038_landing_batch_rollback.sql only
-- restores 035's stage(); a later 035 rollback keeps the PR rows' credits, which may share credit.merge = S (it then does
-- not restore 028's unique (merge): 035_publisher_rollback.sql, r2).
-- A plan without "landing" is checked exactly as 035 checks it (the chain path: the switch off or shadow).
-- confirm() is 028's, unchanged: it credits each member with its merge, so the store records S as every row's landing
-- commit (credit.merge; publisher_landings(), outcome() and settle_lane_items() answer S for the lanes).
-- No table, column, default or grant changes (create or replace keeps the function's grants). schema_version
-- ('038', 1): the publisher builds a landing plan only when it reads that row; otherwise it stays on the chain path.
begin;
do $$
begin
    if to_regclass('merger_handoff.schema_version') is null
       or coalesce((select max(revision) from merger_handoff.schema_version where migration = '035'), 0) < 12 then
        raise exception '038 needs migration 035 revision 12 or later';
    end if;
end
$$;

create or replace function merger_handoff.stage(plan jsonb, gap_seconds integer)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    proposed attempt := jsonb_populate_record(null::attempt, plan);
    last_start timestamptz;
    last_settle timestamptz;
    member_count integer;
    limits publisher_limits;
    plan_landing jsonb;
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
    plan_landing := plan -> 'landing';
    if plan_landing is null then
        -- (035's chain plan, exactly as 035 checks it)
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
    else
        -- 038: ONE content commit S (landing.commit) for every member of every lane, then landing.seals (each S's tree,
        -- parents [previous, up to 64 pull request heads]); main_after is the last seal, or S when nothing is sealed.
        if jsonb_typeof(plan_landing) <> 'object' or coalesce(jsonb_typeof(plan_landing -> 'seals'), '') <> 'array'
           or coalesce(jsonb_typeof(plan_landing -> 'heads'), '') <> 'array'
           or coalesce(plan_landing ->> 'commit', '') !~ '^[0-9a-f]{40}$'
           or exists (select from jsonb_array_elements(plan_landing -> 'seals') e
                      where jsonb_typeof(e) <> 'string' or e #>> '{}' !~ '^[0-9a-f]{40}$')
           or exists (select from jsonb_array_elements(plan_landing -> 'heads') e
                      where jsonb_typeof(e) <> 'string' or e #>> '{}' !~ '^[0-9a-f]{40}$')
           or jsonb_array_length(plan_landing -> 'seals') > member_count then
            return false;
        end if;
        -- r2: the seals' heads (landing.heads, each once) are exactly the distinct heads of the plan's PR and [batch]
        -- members, the heads the chain makes second parents; at least one seal when there is one head, never more seals
        -- than heads. Checked here, under the publisher row's lock, on the rows as they are now.
        if (select count(distinct e) <> count(*) from jsonb_array_elements_text(plan_landing -> 'heads') e)
           or (select coalesce(array_agg(e order by e), '{}') from jsonb_array_elements_text(plan_landing -> 'heads') e)
              is distinct from
              (select coalesce(array_agg(distinct r.head::text order by r.head::text), '{}')
                 from jsonb_to_recordset(proposed.members) m(id bigint) join review r on r.id = m.id
                where r.lane in ('pr', 'batch'))
           or (jsonb_array_length(plan_landing -> 'seals') = 0) <> (jsonb_array_length(plan_landing -> 'heads') = 0)
           or jsonb_array_length(plan_landing -> 'seals') > jsonb_array_length(plan_landing -> 'heads') then
            return false;
        end if;
        if member_count is null or member_count not between 1 and limits.stage_members or
           coalesce(plan_landing -> 'seals' ->> -1, plan_landing ->> 'commit') is distinct from proposed.main_after::text then
            return false;
        end if;
        if not (select count(distinct r.id) = member_count and count(*) = member_count
                       and count(m.merge) filter (where m.merge::text = plan_landing ->> 'commit') = member_count
                       and bool_and(r.id in (select merger_handoff.eligible()))
                  from jsonb_to_recordset(proposed.members) m(id bigint, head oid, merge oid)
                  join review r on r.id = m.id and r.head = m.head and r.disposition is null) then
            return false;
        end if;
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
$$;

insert into merger_handoff.schema_version (migration, revision) values ('038', 1)
    on conflict (migration) do update set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);
commit;
