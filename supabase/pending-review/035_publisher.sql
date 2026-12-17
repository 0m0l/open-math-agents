-- 035: one durable decision store for every publication lane (Phase B, PB1).
-- PENDING REVIEW, NOT APPLIED. Applies on top of 028_merger_handoff.sql in one transaction
-- (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent: running it twice changes nothing.
-- Rollback: 035_publisher_rollback.sql.
-- Upgrade note (round 8): landing ownership. The lanes take a [batch]/[site] commit on main as the sole publisher's only
-- when it ends with "Published-by: oma-sole-publisher" (tools/batch_lib.sh publisher_line), and only then ask this store
-- (publisher_landings); without the line it is a lane's own push and no store call is made. Every publisher build since
-- round 5 writes the line, and the publisher refuses to start unless it does (tools/writer_publish.py
-- published_by_guard). No publisher has run live, so no landing without the line exists; never point a pre-round-5 build
-- at this store. Upgrading a store at revision 7: credits acknowledged before revision 8 have no final_paths (their D1
-- side unknown); the rollback refuses until they are finalized (see the rollback's notes).
--
-- What it does:
-- * review gains lane ('pr'|'batch'|'site'), ref_key (PR number or site claim id), filing_at, files
--   ([{path,blob,mode}]), receipts, parents and offered_at. The unique key becomes (lane, ref_key, head).
--   Existing rows are back-filled as lane 'pr' with ref_key = pr. Their filing time (the PR's createdAt) is not
--   in 028, so they get filing_known = false and filing_at = to_timestamp(pr) (PR-number order, which is createdAt
--   order: GitHub numbers PRs in creation order). The same holds for a PR-lane offer that gives no filing_at.
--   An unknown filing time is never compared with a real one: offer() answers 'closed' while an undecided row of
--   the other kind is on one of the offered paths. So on every path the undecided rows are either all unknown (PR
--   rows, PR-number order) or all known (real filing times), and no lane row is ever ordered behind a 1970 time.
-- * review_file(review_id, path, blob, mode, filing_at): one row per landed file, with that file's own filing time
--   (files[].filing_at of the offer, else the row's). Same-path order across lanes is (path, file filing_at, id) over
--   undecided rows, in review_state(), pending(), frontier() and stage(): a [site] row whose receipts were filed at
--   different times is ordered on each path by that path's receipt, never by the row's earliest.
-- * publisher_limits singleton holds the sole publisher's limits: pending 20000, stage members 500,
--   unacknowledged-credit stop 5000, credit claim batch 500, cool-down 90 s, admission window up to 15 min.
--   They apply only while in_use, which only the sole publisher sets (admission(window_end, true), PB3
--   .github/merger-publisher use). Until then, and again after any admission(NULL) or 028-style admission(window_end)
--   (switch off, drain, the dedicated writer), effective_limits() answers 028's constants exactly: pending 512,
--   stage members 64, credit stop 256, claim batch 32, cool-down 90 s, admission window 75 s, release hold 90 s.
--   Applying 035 with the switch off therefore changes no limit.
-- * admission is open while publisher.admit_until > now().
--   An offer of a row that already exists (pending, merged or retry) is answered even when closed.
-- * disposition 'shadow': written by `writer_admission.py offer --shadow`. A shadow row is never pending,
--   never staged, never credited, never blocks a same-path review and is not part of teardown.
--   A later real offer of the same (lane, ref_key, head) turns the shadow row into a pending row.
-- * Integration (phaseb-integrated): landing (the lane's commit, message, objects_ref) and returned_reason columns;
--   frontier(width) and stage(plan, gap_seconds) for the sole publisher; return_lane(ids, reason); site_duplicate(id);
--   claim_credit_lane(lane, token, n, ref_key, head) for one row; a returned batch/site row is replaced by the next
--   offer of its key; admission is capped at 15 min (admit_window_seconds <= 900); release_fenced holds >= 310 s.
-- * credit.merge is no longer unique: one aggregated [site] commit settles many site claims. stage()
--   still requires a distinct merge per member for the pr and batch lanes.
-- * Round 8 (phaseb-integrated): per-file resolution. eligible() is the rows first on every one of their paths (no head
--   override: each path keeps its own filing order). credit.final_paths: the files whose credit the lane has also
--   recorded at the site (D1); the rollback refuses while a lane credit is not both settled here and final there.
-- * Rounds 8-10 split [site]/[batch] rows whose per-file filing orders crossed (crossed(), split_crossed(), held places,
--   release_held()); round 11 removes all of it (below). review_file.seq (round 10) keeps a re-offered file's
--   same-second tie-break.
-- * Round 11 (phaseb-integrated): one rank per row. A [site] lane offer is stored as one row per receipt file
--   (offer_site: ref_key <claim>:<seq>, head the file's blob, the receipt's filing time; site_offer links the lane's set
--   key to them and outcome() answers the set), and every file of a row is filed at the row's time. Waits between rows
--   then always go to a row of lower rank: no cycle, nothing to split, no hold to release. The staged-admission guard
--   compares the whole rank (filing_at, seq, id). schema_version ('035', 11).
-- * Round 12: outcome() answers a [site] set per receipt ("merged <seq>=<commit>|<seq>=returned:<reason> ..."), and
--   settle_lane_items / finalize_lane_items(lane, key, commit, paths) match the row's key (the [batch] pull request, the
--   [site] receipt number) as well as the commit and the paths, all-or-nothing. schema_version ('035', 12).
-- * Round 7 (phaseb-integrated): eligible() (frontier, frontier_by_lane, pending, both stage()): deadlock-free when
--   per-file filing orders of multi-file rows cross; schema_version ('035', 7) names this schema for the lanes.
-- * Round 6 (phaseb-integrated): publisher_landings(commits): which commits are the sole publisher's batch/site
--   landings (confirmed, or staged and not yet confirmed), the lanes' sweeps' record of ownership.
-- * Round 4 (phaseb-integrated): a returned reason may name a file of any length the store accepts (review_file's
--   path has no cap; 9702379 capped the stem at 200 and return_lane raised for a longer one).
-- * Round 3 (phaseb-integrated): the 3-argument review_state never compares a PR row of unknown filing time
--   (filing_known false) with a real one; return_lane's reason may name the one file it is about.
-- * Round 2 (phaseb-integrated): review.decided_at (set by a trigger when a row is decided) lets the rollback refuse
--   within 72 h of a decided lane row; attempt.sole marks a sole-publisher attempt, whose release_fenced hold is
--   greatest(310, cooldown) even after the switch went off; a returned PR row is replaced by its next offer while
--   in_use (off: 028's 'retry'); stage() refuses a member without a merge (a [site] member too); frontier_by_lane(width)
--   gives each lane its own share; credit.settled_paths / created_at and settle_lane_items(lane, commit, paths)
--   settle a lane row per credited file (acknowledged once every file of the row is), and credit_stop counts lane
--   credits for 72 h only.
-- Fencing (attempt singleton, stage/confirm/release_fenced) and teardown (cooled_down, waiting,
-- replay, completed) keep 028's semantics; completed() and claim_credit() stay PR-lane only, so
-- writer_credit.py and the ordinary journal restore see exactly what they saw before.
begin;

create table if not exists merger_handoff.publisher_limits (
    singleton boolean primary key default true check (singleton),
    pending integer not null default 20000 check (pending between 1 and 1000000),
    stage_members integer not null default 500 check (stage_members between 1 and 10000),
    credit_stop integer not null default 5000 check (credit_stop between 1 and 1000000),
    credit_claim_batch integer not null default 500 check (credit_claim_batch between 1 and 10000),
    cooldown_seconds integer not null default 90 check (cooldown_seconds between 0 and 3600),
    admit_window_seconds integer not null default 900 check (admit_window_seconds between 1 and 900),
    -- Set by the sole publisher's admission only (see effective_limits).
    in_use boolean not null default false
);
insert into merger_handoff.publisher_limits default values on conflict do nothing;

-- The limits in force: publisher_limits while the sole publisher is in use, otherwise 028's constants.
create or replace function merger_handoff.effective_limits()
returns merger_handoff.publisher_limits language sql stable set search_path = merger_handoff, pg_catalog as $$
    select row(l.singleton,
               case when l.in_use then l.pending else 512 end,
               case when l.in_use then l.stage_members else 64 end,
               case when l.in_use then l.credit_stop else 256 end,
               case when l.in_use then l.credit_claim_batch else 32 end,
               case when l.in_use then l.cooldown_seconds else 90 end,
               case when l.in_use then l.admit_window_seconds else 75 end,
               l.in_use)::publisher_limits
    from publisher_limits l where l.singleton;
$$;

-- Immutable helpers for the row checks below.
create or replace function merger_handoff.oids_ok(items text[])
returns boolean language sql immutable set search_path = merger_handoff, pg_catalog as $$
    select coalesce(bool_and(x ~ '^[0-9a-f]{40}$'), false) from unnest(items) x;
$$;

alter table merger_handoff.review
    add column if not exists lane text not null default 'pr',
    add column if not exists ref_key text,
    add column if not exists filing_at timestamptz,
    add column if not exists files jsonb,
    add column if not exists receipts jsonb,
    add column if not exists parents text[],
    add column if not exists offered_at timestamptz,
    -- false: filing_at is a stand-in (to_timestamp(pr)), never compared with a real filing time (offer).
    add column if not exists filing_known boolean not null default true,
    -- Lane extras the publisher needs to land a row: {commit, message, objects_ref, author, claim, pr}
    -- ([batch]: the message verbatim and refs/pull/<n>/head; [site]: Receipt:/Submitted-by: lines and the staging tag).
    add column if not exists landing jsonb,
    -- Why the publisher returned a batch or site row (return_lane); `wait` answers "returned <reason>".
    add column if not exists returned_reason text,
    -- When the row was decided (merged or returned; trigger review_decided). The rollback refuses within 72 h of it:
    -- the lanes' `wait` (and their outboxes' replay) read decided rows for that long.
    add column if not exists decided_at timestamptz;
-- Round 11: no row is ever split (a [site] row is one file), so the split hold of rounds 9-10 is gone (an earlier 035
-- revision's store loses it here; no Phase B store has held live data).
alter table merger_handoff.review drop column if exists split_until;

-- A sole-publisher attempt (stage(plan, gap_seconds)) is held by release_fenced for >= 310 s whatever in_use says now: a
-- switch-off between the stage and its push must not shorten the push kill's fence to 028's 90 s.
alter table merger_handoff.attempt add column if not exists sole boolean not null default false;
-- Lane credits are settled per landed file (settle_lane_items): settled_paths holds the files the lane has credited; the
-- row is acknowledged once every file is in it. created_at: unsettled lane credits older than 72 h (a runner lost with
-- its outbox) no longer count toward credit_stop.
alter table merger_handoff.credit
    add column if not exists settled_paths text[] not null default '{}',
    add column if not exists created_at timestamptz not null default clock_timestamp(),
    -- Round 8: the files whose credit the lane has also recorded at the site (D1: a [site] receipt's credit state, a
    -- [batch] file's credit and paid marker). settled_paths is this store's side; the rollback refuses while a lane
    -- credit has a file not in both (finalize_lane_items; a [batch] settle is final already: that lane settles only
    -- files the site has credited).
    add column if not exists final_paths text[] not null default '{}';

update merger_handoff.review set
    ref_key = pr::text,
    filing_at = to_timestamp(pr),
    filing_known = false,
    files = jsonb_build_array(jsonb_build_object('path', path, 'blob', blob, 'mode', mode)),
    parents = array[head::text]
where ref_key is null;

alter table merger_handoff.review
    alter column ref_key set not null,
    alter column filing_at set not null,
    alter column files set not null,
    alter column parents set not null,
    alter column pr drop not null,
    alter column policy_tree drop not null,
    alter column blob drop not null,
    alter column path drop not null,
    alter column mode drop not null,
    alter column queue_row drop not null,
    drop constraint if exists review_pr_head_key,
    drop constraint if exists review_disposition_check,
    drop constraint if exists review_lane_check,
    drop constraint if exists review_ref_key_check,
    drop constraint if exists review_pr_lane_check,
    drop constraint if exists review_files_check,
    drop constraint if exists review_receipts_check,
    drop constraint if exists review_parents_check,
    drop constraint if exists review_lane_ref_key_head_key,
    drop constraint if exists review_landing_check,
    drop constraint if exists review_returned_reason_check;

alter table merger_handoff.review
    add constraint review_disposition_check check (disposition in ('merged', 'retry', 'shadow')),
    add constraint review_lane_check check (lane in ('pr', 'batch', 'site')),
    add constraint review_ref_key_check check (ref_key ~ '^[A-Za-z0-9][A-Za-z0-9_.:-]{0,127}$'),
    -- The PR lane keeps every 028 field, so the ordinary journal can always restore it.
    add constraint review_pr_lane_check check (lane <> 'pr' or (
        pr is not null and ref_key = pr::text and policy_tree is not null and blob is not null
        and path is not null and mode is not null and queue_row is not null)),
    add constraint review_files_check check (
        jsonb_typeof(files) = 'array' and jsonb_array_length(files) between 1 and 10000),
    add constraint review_receipts_check check (
        receipts is null or jsonb_typeof(receipts) in ('array', 'object')),
    -- A [site] row lands as one single-parent commit on main: no parents of its own.
    add constraint review_parents_check check (
        (lane = 'site' and cardinality(parents) = 0)
        or (cardinality(parents) between 1 and 64 and merger_handoff.oids_ok(parents))),
    add constraint review_landing_check check (landing is null or jsonb_typeof(landing) = 'object'),
    add constraint review_returned_reason_check check (
        returned_reason is null or returned_reason ~ '^[a-z][a-z0-9-]{0,39}( (proofs|statements|reductions)/[A-Za-z0-9_.''-]+[.]lean)?$'),
    add constraint review_lane_ref_key_head_key unique (lane, ref_key, head);

create or replace function merger_handoff.review_decided()
returns trigger language plpgsql set search_path = merger_handoff, pg_catalog as $$
begin
    if new.disposition is distinct from old.disposition then
        new.decided_at := case when new.disposition in ('merged', 'retry') then clock_timestamp() end;
    end if;
    return new;
end;
$$;
drop trigger if exists review_decided on merger_handoff.review;
create trigger review_decided before update of disposition on merger_handoff.review
    for each row execute function merger_handoff.review_decided();

create table if not exists merger_handoff.review_file (
    review_id bigint not null references merger_handoff.review (id) on delete cascade,
    path text not null check (path ~ '^(proofs|statements|reductions)/[A-Za-z0-9_.''-]+[.]lean$'),
    blob merger_handoff.oid not null,
    mode text not null check (mode in ('new', 'replace') and (mode = 'new' or path like 'proofs/%')),
    filing_at timestamptz not null,
    primary key (review_id, path)
);
-- Round 10: seq, the per-path tie-break among files filed in the same second (producers file whole seconds:
-- tools/site_batch.sh, GitHub's createdAt). A file offered again keeps its first seq (offer: a [pr]/[batch] row the
-- earliest seq of its (lane, ref_key); a [site] file the earliest of the same receipt row (lane, ref_key), or of the same
-- receipt (path, blob and filing time) under any claim), so a re-offer, which gets a new id, never loses a tie it held.
alter table merger_handoff.review_file
    add column if not exists seq bigint;
-- Round 11: the split holds of rounds 9-10 (held, given_back) are gone with the splits.
drop index if exists merger_handoff.review_file_held;
alter table merger_handoff.review_file
    drop column if exists held,
    drop column if exists given_back;
insert into merger_handoff.review_file (review_id, path, blob, mode, filing_at, seq)
    select id, path, blob, mode, filing_at, id from merger_handoff.review r
    where r.lane = 'pr' and not exists (select from merger_handoff.review_file f where f.review_id = r.id);
update merger_handoff.review_file set seq = review_id where seq is null;
alter table merger_handoff.review_file alter column seq set not null;

drop index if exists merger_handoff.review_waiting;
drop index if exists merger_handoff.review_file_order;
create index review_file_order on merger_handoff.review_file (path, filing_at, seq, review_id);

-- Round 11: a [site] lane offer (one claim's receipt set, keyed by the lane's set key) is stored as one row per receipt
-- file (offer_site). site_offer links the set to those rows: outcome() answers the set from them, so the lane's
-- protocol (offer-lane, wait, the outbox) keeps its (claim, set key).
create table if not exists merger_handoff.site_offer (
    claim text not null check (claim ~ '^c[0-9]{1,64}$'),
    offer_key merger_handoff.oid not null,
    review_id bigint not null references merger_handoff.review (id) on delete cascade,
    primary key (claim, offer_key, review_id)
);
create index if not exists site_offer_review on merger_handoff.site_offer (review_id);
create index if not exists review_undecided on merger_handoff.review (filing_at, id) where disposition is null;
create index if not exists review_pr_head on merger_handoff.review (pr, head) where lane = 'pr';
-- Entry-hash lookups for the never-twice rule across site claims (site_duplicate).
create index if not exists review_site_receipts on merger_handoff.review using gin (receipts jsonb_path_ops)
    where lane = 'site';

alter table merger_handoff.credit drop constraint if exists credit_merge_key;
create index if not exists credit_merge on merger_handoff.credit (merge);

-- True when an undecided row on one of this row's paths is filed earlier on that path (path, file filing_at, id).
create or replace function merger_handoff.has_older(item bigint)
returns boolean language sql stable set search_path = merger_handoff, pg_catalog as $$
    select exists (
        select from review_file f
        join review_file g on g.path = f.path and g.review_id <> f.review_id
        join review o on o.id = g.review_id and o.disposition is null
        where f.review_id = item and (g.filing_at, g.seq, g.review_id) < (f.filing_at, f.seq, f.review_id));
$$;

-- Per-file resolution (round 8). Every file of an undecided row is ordered on its own path by (filing_at, seq, id), and
-- only the earliest undecided filing on a path may land there: eligible() is the rows that are first on EVERY one of
-- their paths, which land whole; no row is ever ahead of an earlier filing on any of its paths.
-- Round 11: one rank per row, so no cycle. Rounds 8-10 broke cycles between multi-file rows whose files were filed at
-- different times ([site] rows: S {x 10:00, y 10:30} and B {x, y 10:10} wait for each other) by splitting a row on the
-- cycle (crossed(), split_crossed(), held places, release_held()); a split hold that its lane never took over (the site
-- dropping the given-back receipt, a batch PR closed while split) stayed for ever and blocked unrelated paths behind it.
-- Now a [site] receipt is a row of its own (offer_site: one file, its receipt's filing time and seq), and a [pr] or
-- [batch] row has one filing time and one seq for all of its files (offer refuses a file with a time of its own). So
-- every row has ONE rank (filing_at, seq, id) on all of its paths, and a wait (a row behind the first row of one of its
-- paths) always goes to a row of lower rank: waits cannot form a cycle. Progress: the undecided row of lowest rank is
-- first on every one of its paths, so it is eligible: every turn lands or returns something while rows wait. Order: a
-- file lands only when its row is first on that path, so each path lands exactly in its filing order.
-- A [site] claim's statement and its proof are two rows now: the publisher lands a row whose prerequisite is another
-- undecided row of the same claim, filed no later, only with that row (tools/writer_publish.py lane_candidates), and a
-- row whose claim's prerequisite was returned is returned too (prerequisite-dropped); no wait between rows ever goes to
-- a row filed later, so the order above is unchanged.
drop function if exists merger_handoff.split_crossed(integer);
drop function if exists merger_handoff.crossed();
drop function if exists merger_handoff.release_held(text, text);
drop function if exists merger_handoff.reserves(merger_handoff.review, text);
drop function if exists merger_handoff.path_order();
create function merger_handoff.path_order()
returns table (id bigint, path text, filing_at timestamptz, seq bigint, first bigint)
language sql stable set search_path = merger_handoff, pg_catalog as $$
    select g.review_id, g.path, g.filing_at, g.seq,
           first_value(g.review_id) over (partition by g.path order by g.filing_at, g.seq, g.review_id)
    from review_file g join review r on r.id = g.review_id
    where r.disposition is null;
$$;

create or replace function merger_handoff.eligible()
returns setof bigint language sql stable set search_path = merger_handoff, pg_catalog as $$
    select o.id from merger_handoff.path_order() o group by o.id having bool_and(o.first = o.id);
$$;

-- offer() changes signature, so it is dropped and re-created: keep the EXECUTE grants it had (other roles than its
-- owner; PUBLIC is revoked below anyway) instead of relying on the operator to re-run the grant block.
create temp table if not exists offer_grantees (role name primary key) on commit drop;
insert into offer_grantees
    select r.rolname from pg_proc p cross join lateral aclexplode(p.proacl) a join pg_roles r on r.oid = a.grantee
    where p.pronamespace = 'merger_handoff'::regnamespace and p.proname = 'offer' and a.privilege_type = 'EXECUTE'
      and a.grantee <> p.proowner
    on conflict do nothing;
drop function if exists merger_handoff.offer(jsonb, integer);
drop function if exists merger_handoff.offer(jsonb, integer, boolean);
-- pending_limit (optional) can only tighten publisher_limits.pending. shadow writes disposition 'shadow'
-- and bypasses admission and limits; it never changes a real (pending, merged or retry) row.
create function merger_handoff.offer(item jsonb, pending_limit integer default null, shadow boolean default false)
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    incoming review := jsonb_populate_record(null::review, item);
    existing review;
    limits publisher_limits;
    single jsonb;
    target bigint;
    staged jsonb;
    row_seq bigint;
begin
    select * into limits from effective_limits();
    if pending_limit is not null and pending_limit not between 1 and limits.pending then
        raise exception 'invalid pending limit';
    end if;
    incoming.lane := coalesce(incoming.lane, 'pr');
    if incoming.lane = 'pr' then
        single := jsonb_build_array(jsonb_build_object('path', incoming.path, 'blob', incoming.blob, 'mode', incoming.mode));
        if incoming.files is not null and incoming.files <> single then
            raise exception 'a PR-lane review lands exactly its checked file';
        end if;
        incoming.files := single;
        incoming.ref_key := coalesce(incoming.ref_key, incoming.pr::text);
        incoming.filing_known := incoming.filing_at is not null;
        incoming.filing_at := coalesce(incoming.filing_at, to_timestamp(incoming.pr));
    else
        incoming.filing_known := true;
    end if;
    -- Round 11: one rank per row. A [site] row is one receipt file (offer_site stores a claim's set so), and no file of
    -- any row is filed at another time than its row: every row then has one place, (filing_at, seq, id), on all of its
    -- paths, and the waits between rows cannot form a cycle (eligible()).
    if incoming.lane = 'site' and jsonb_array_length(incoming.files) is distinct from 1 then
        raise exception 'a site row is one receipt file (offer_site)';
    end if;
    if exists (select from jsonb_to_recordset(incoming.files) f(filing_at timestamptz)
               where f.filing_at is not null and f.filing_at <> incoming.filing_at) then
        raise exception 'every file of a row is filed at the row''s time';
    end if;
    incoming.parents := coalesce(incoming.parents,
        case when incoming.lane = 'site' then '{}'::text[] else array[incoming.head::text] end);
    perform 1 from publisher where singleton for update;
    select * into existing from review
        where lane = incoming.lane and ref_key = incoming.ref_key and head = incoming.head;
    if found and existing.disposition is distinct from 'shadow'
       and not (existing.disposition is not distinct from 'retry' and (existing.lane <> 'pr' or limits.in_use)) then
        -- Already decided: answered whatever admission is doing. (A returned row is not final: a batch or site lane
        -- plans again and offers the same key with new inputs, and under the sole publisher (in_use) a PR row it gave
        -- back to review (return_to_review) is offered again by the re-review; either replaces the row below. With the
        -- switch off a PR row's retry stays retry, as in 028.)
        if existing.disposition is not null then
            return existing.disposition;
        end if;
        if (existing.checked_base, existing.policy_tree, existing.blob, existing.path, existing.mode,
            existing.queue_row, existing.filing_at, existing.files, existing.receipts, existing.parents)
               is not distinct from
           (incoming.checked_base, incoming.policy_tree, incoming.blob, incoming.path, incoming.mode,
            incoming.queue_row, incoming.filing_at, incoming.files, incoming.receipts, incoming.parents) then
            return 'acknowledged';
        end if;
        return 'conflict';
    end if;
    -- Round 10: each file's seq (the same-second tie-break), read before the row is replaced: the earliest this filing
    -- already had. [pr]/[batch]: one for the whole row, the earliest of its (lane, ref_key) (one place on every path, as
    -- its one filing time). [site] (one receipt file): the earliest of the same receipt row (ref_key <claim>:<seq>) on
    -- that path, or of the same receipt (path, blob and filing time) under any claim. None: the row's own id (below).
    if incoming.lane <> 'site' then
        select min(g.seq) into row_seq from review_file g join review o on o.id = g.review_id
            where o.lane = incoming.lane and o.ref_key = incoming.ref_key;
    end if;
    select coalesce(jsonb_agg(jsonb_build_object(
               'path', f.path, 'blob', f.blob, 'mode', f.mode, 'filing_at', coalesce(f.filing_at, incoming.filing_at),
               'seq', case when incoming.lane <> 'site' then row_seq else (
                   select min(g.seq) from review_file g join review o on o.id = g.review_id
                   where o.lane = 'site' and g.path = f.path
                     and (o.ref_key = incoming.ref_key
                          or (g.blob = f.blob and g.filing_at = coalesce(f.filing_at, incoming.filing_at)))) end)),
           '[]'::jsonb)
        into staged
        from jsonb_to_recordset(incoming.files) f(path text, blob text, mode text, filing_at timestamptz);
    if not shadow then
        if not exists (select from publisher where singleton and admit_until > clock_timestamp()) then
            return 'closed';
        end if;
        -- A staged younger member on the same path would publish first. Round 11 (Codex P2): compared by the whole rank
        -- (filing_at, seq, id), not by filing_at alone: a re-offer keeps its first seq (below), so one in the same second
        -- as a staged member could rank before it and land after it.
        if exists (select from attempt a join lateral jsonb_to_recordset(a.members) m(id bigint) on true
            join review_file f on f.review_id = m.id
            join jsonb_to_recordset(staged) i(path text, filing_at timestamptz, seq bigint) on i.path = f.path
            where (i.filing_at, coalesce(i.seq, 9223372036854775807), coalesce(existing.id, 9223372036854775807))
                  < (f.filing_at, f.seq, f.review_id)) then
            return 'closed';
        end if;
        -- An unknown filing time (a 028-era row, or a PR offer without createdAt) and a real one never share a
        -- path while undecided: the later offer waits until the other row is decided.
        if exists (select from jsonb_to_recordset(incoming.files) i(path text)
            join review_file f on f.path = i.path
            join review r on r.id = f.review_id and r.disposition is null and r.id is distinct from existing.id
            where r.filing_known <> incoming.filing_known) then
            return 'closed';
        end if;
        if ((select count(*) from review where disposition is null)
                >= coalesce(least(pending_limit, limits.pending), limits.pending) or
            (select count(*) from credit c join review r on r.id = c.review_id
             where c.acknowledged_at is null
               and (r.lane = 'pr' or c.created_at > clock_timestamp() - interval '72 hours')) >= limits.credit_stop) then
            return 'full';
        end if;
    end if;
    if existing.id is not null then
        target := existing.id;
        update review set pr = incoming.pr, checked_base = incoming.checked_base,
            policy_tree = incoming.policy_tree, blob = incoming.blob, path = incoming.path, mode = incoming.mode,
            queue_row = incoming.queue_row, filing_at = incoming.filing_at, filing_known = incoming.filing_known,
            files = incoming.files,
            receipts = incoming.receipts, parents = incoming.parents, offered_at = clock_timestamp(),
            landing = incoming.landing, returned_reason = null,
            disposition = case when shadow then 'shadow' end
        where id = target;
        delete from review_file where review_id = target;
    else
        insert into review (lane, ref_key, pr, head, checked_base, policy_tree, blob, path, mode, queue_row,
                            filing_at, filing_known, files, receipts, parents, offered_at, landing, disposition)
        values (incoming.lane, incoming.ref_key, incoming.pr, incoming.head, incoming.checked_base,
                incoming.policy_tree, incoming.blob, incoming.path, incoming.mode, incoming.queue_row,
                incoming.filing_at, incoming.filing_known, incoming.files, incoming.receipts, incoming.parents, clock_timestamp(),
                incoming.landing, case when shadow then 'shadow' end)
        returning id into target;
    end if;
    insert into review_file (review_id, path, blob, mode, filing_at, seq)
        select target, f.path, f.blob, f.mode, f.filing_at, coalesce(f.seq, target)
        from jsonb_to_recordset(staged) f(path text, blob text, mode text, filing_at timestamptz, seq bigint);
    return case when shadow then 'shadow' else 'acknowledged' end;
end;
$$;
do $do$
declare
    grantee name;
begin
    for grantee in select role from offer_grantees loop
        execute format('grant execute on function merger_handoff.offer(jsonb, integer, boolean) to %I', grantee);
    end loop;
end;
$do$;

-- Round 11: a [site] lane's offer of one claim's receipt set (tools/writer_admission.py offer-lane site: the lane's key
-- for the set, set_key, and one item per receipt file, each a [site] row of its own: ref_key <claim>:<seq>, head the
-- file's blob, its receipt's filing time). All rows are offered in one transaction: any answer other than acknowledged,
-- conflict, merged or shadow (closed, full) takes none of them, and is the answer. Every row is linked to the set
-- (site_offer), so outcome(site, claim, set_key) answers the set as the lane knows it.
create or replace function merger_handoff.offer_site(claim text, set_key merger_handoff.oid, items jsonb,
                                                     pending_limit integer default null, shadow boolean default false)
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    item jsonb;
    answer text;
    answers text[] := '{}';
    row_id bigint;
begin
    if claim is null or claim !~ '^c[0-9]{1,64}$' or jsonb_typeof(items) is distinct from 'array'
       or jsonb_array_length(items) not between 1 and 10000 then
        raise exception 'invalid site offer';
    end if;
    begin
        for item in select value from jsonb_array_elements(items) loop
            if item ->> 'lane' is distinct from 'site' or left(item ->> 'ref_key', length(claim) + 1) <> claim || ':'
               or item -> 'landing' ->> 'claim' is distinct from claim then
                raise exception 'invalid site offer';
            end if;
            answer := merger_handoff.offer(item, pending_limit, shadow);
            if answer not in ('acknowledged', 'conflict', 'merged', 'shadow') then
                raise exception using errcode = 'OMA01', message = answer;
            end if;
            answers := answers || answer;
            select r.id into row_id from review r
                where r.lane = 'site' and r.ref_key = item ->> 'ref_key' and r.head = item ->> 'head';
            insert into site_offer (claim, offer_key, review_id) values (claim, set_key, row_id) on conflict do nothing;
        end loop;
    exception when sqlstate 'OMA01' then
        return sqlerrm;   -- (the block's offers are rolled back: none of the set is stored)
    end;
    return case when shadow then 'shadow'
                when 'conflict' = any(answers) then 'conflict'
                when 'acknowledged' = any(answers) then 'acknowledged'
                else 'merged' end;
end;
$$;

-- sole = true (the sole publisher, under .github/merger-publisher use): publisher_limits apply (in_use), and one call
-- opens admission for up to admit_window_seconds; the publisher refreshes it at most once a minute. Any other call
-- (a close, a drain, the dedicated writer's 028-style admission(window_end)) clears in_use: 028's limits and 75 s.
create or replace function merger_handoff.admission(window_end timestamptz, sole boolean)
returns boolean language sql set search_path = merger_handoff, pg_catalog as $$
    with mode as (
        update publisher_limits set in_use = coalesce(sole, false) and window_end is not null
        where singleton and in_use is distinct from (coalesce(sole, false) and window_end is not null)
        returning in_use
    ), changed as (
        update publisher set admit_until = case when window_end is not null
            then least(window_end, clock_timestamp() + make_interval(secs => (
                select case when coalesce(sole, false) then admit_window_seconds else 75 end
                from publisher_limits where singleton))) end
        where singleton
        returning singleton
    ) select exists(select from changed);
$$;

-- 028 signature (the dedicated writer): 028's 75 s window and limits.
create or replace function merger_handoff.admission(window_end timestamptz)
returns boolean language sql set search_path = merger_handoff, pg_catalog as $$
    select merger_handoff.admission(window_end, false);
$$;

-- 028 signature, PR lane. PR-lane rows still order by PR number; a row of another lane blocks when it was
-- filed before this PR's own durable row (or, with no such row yet, whenever it is undecided on the path). A PR row
-- whose filing time is not known (filing_known false: a 028-era row, or an offer without createdAt, kept at
-- to_timestamp(pr)) is never compared by time with a real one: every undecided row of another lane blocks it, as when
-- it has no row at all (round 3).
create or replace function merger_handoff.review_state(
    number integer, revision merger_handoff.oid, file_path text
) returns text language sql stable set search_path = merger_handoff, pg_catalog as $$
    select case
        when exists (select from review where lane = 'pr' and pr = number and head = revision and disposition = 'merged') then 'merged'
        when exists (select from review where lane = 'pr' and pr = number and head = revision and disposition is null) then 'pending'
        when exists (select from review_file f join review r on r.id = f.review_id
                     where f.path = file_path and r.disposition is null and (
                        (r.lane = 'pr' and r.pr < number) or
                        (r.lane <> 'pr' and f.filing_at < coalesce(
                            (select case when o.filing_known then o.filing_at end
                             from review o where o.lane = 'pr' and o.pr = number and o.head = revision),
                            'infinity'::timestamptz)))) then 'blocked'
        else 'ordinary'
    end;
$$;

-- Any lane: (path, filing_at, id) order.
create or replace function merger_handoff.review_state(
    lane_name text, key text, revision merger_handoff.oid, file_path text, filed timestamptz
) returns text language sql stable set search_path = merger_handoff, pg_catalog as $$
    select case
        when exists (select from review where lane = lane_name and ref_key = key and head = revision and disposition = 'merged') then 'merged'
        when exists (select from review where lane = lane_name and ref_key = key and head = revision and disposition is null) then 'pending'
        when exists (select from review_file f join review r on r.id = f.review_id
                     where f.path = file_path and f.filing_at < filed and r.disposition is null) then 'blocked'
        else 'ordinary'
    end;
$$;

-- For `writer_admission.py wait`. Round 11: a [site] receipt set (offer_site) is answered from its rows: pending while
-- any is undecided; else, when one of them landed, "merged" and one token per receipt of the set, ordered by receipt
-- number (round 12): "<seq>=<commit>" (that receipt's own row landed in <commit>) or "<seq>=returned:<reason>" (its row
-- was returned, the reason's first word). a19d591 answered "merged <c1> [<c2> ...]" for the whole set when ANY row had
-- landed, so a lane took a returned sibling as landed wherever a commit held the same bytes at its path. When none
-- landed: returned, with the reason of the earliest-filed row (a reason of its own before a prerequisite-* one, which
-- follows from another's).
create or replace function merger_handoff.outcome(lane_name text, key text, revision merger_handoff.oid)
returns text language sql stable set search_path = merger_handoff, pg_catalog as $$
    select case when lane_name = 'site' and exists (
                    select from site_offer s where s.claim = key and s.offer_key = revision) then (
        select case
            when bool_or(r.disposition is null) then 'pending'
            when bool_or(r.disposition = 'merged') then 'merged ' || (
                select string_agg(split_part(v.ref_key, ':', 2) || '=' || case
                        when v.disposition = 'merged' then coalesce(c.merge::text, 'unknown')
                        else 'returned:' || split_part(coalesce(v.returned_reason, v.disposition), ' ', 1) end,
                    ' ' order by split_part(v.ref_key, ':', 2)::numeric, v.id)
                from site_offer t join review v on v.id = t.review_id
                left join credit c on c.review_id = v.id
                where t.claim = key and t.offer_key = revision)
            else 'returned ' || (
                select coalesce(v.returned_reason, v.disposition)
                from site_offer t join review v on v.id = t.review_id
                where t.claim = key and t.offer_key = revision
                order by coalesce(v.returned_reason, '') like 'prerequisite-%', v.filing_at, v.id limit 1) end
        from site_offer s join review r on r.id = s.review_id where s.claim = key and s.offer_key = revision)
    else coalesce((
        select case when r.disposition = 'merged' then 'merged ' || coalesce(c.merge::text, 'unknown')
                    when r.disposition is null then 'pending'
                    else 'returned ' || coalesce(r.returned_reason, r.disposition) end
        from review r left join credit c on c.review_id = r.id
        where r.lane = lane_name and r.ref_key = key and r.head = revision), 'returned missing') end;
$$;

create or replace function merger_handoff.waiting()
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select * from review where disposition is null order by filing_at, id;
$$;

create or replace function merger_handoff.replay()
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select * from review where disposition is null or disposition = 'retry' order by filing_at, id;
$$;

create or replace function merger_handoff.completed()
returns table (pr integer, head merger_handoff.oid, merge merger_handoff.oid, queue_row text)
language sql stable set search_path = merger_handoff, pg_catalog as $$
    select r.pr, r.head, c.merge, r.queue_row from review r join credit c on c.review_id = r.id
    where r.lane = 'pr' order by r.id;
$$;

-- The oldest undecided row of each path, all lanes, in filing order (eligible(): first on every one of its paths, round 8).
create or replace function merger_handoff.pending(batch_width integer)
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select r.* from review r
    where r.disposition is null and r.id in (select merger_handoff.eligible())
    order by r.filing_at, r.id
    limit greatest(0, least(batch_width, (select stage_members from effective_limits())));
$$;

create or replace function merger_handoff.stage(plan jsonb)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    proposed attempt := jsonb_populate_record(null::attempt, plan);
    last_attempt timestamptz;
    member_count integer;
    limits publisher_limits;
begin
    select greatest(attempted_at, settled_at) into last_attempt from publisher where singleton for update;
    select * into limits from effective_limits();
    if last_attempt + make_interval(secs => limits.cooldown_seconds) > clock_timestamp()
       or exists (select from attempt) then
        return false;
    end if;
    member_count := jsonb_array_length(proposed.members);
    if member_count is null or member_count not between 1 and limits.stage_members or
       proposed.members -> -1 ->> 'merge' is distinct from proposed.main_after then
        return false;
    end if;
    if not (select count(distinct r.id) = member_count and count(*) = member_count
                   and count(m.merge) = member_count
                   -- pr and batch members each have their own merge; site members may share one commit.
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
    -- Each file lands once per push.
    if exists (select from jsonb_to_recordset(proposed.members) m(id bigint)
               join review_file f on f.review_id = m.id group by f.path having count(*) > 1) then
        return false;
    end if;
    insert into attempt (main_before, main_after, journal_before, journal_after, owner_before, owner_after, members)
    values (proposed.main_before, proposed.main_after, proposed.journal_before, proposed.journal_after,
            proposed.owner_before, proposed.owner_after, proposed.members);
    update publisher set attempted_at = clock_timestamp() where singleton;
    return true;
end;
$$;

-- The sole publisher's selection (PB3): the earliest-filed undecided row of each path across lanes, by (filing_at, id).
-- A row is in the frontier only when it is eligible() (first on every one of its paths: round 8), so frontier rows never
-- share a path; every row has one rank on all its paths (round 11), so the lowest-ranked undecided row is always eligible.
create or replace function merger_handoff.frontier(batch_width integer)
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select r.* from review r
    where r.disposition is null and r.id in (select merger_handoff.eligible())
    order by r.filing_at, r.id
    limit greatest(0, least(batch_width, (select stage_members from effective_limits())));
$$;

-- The sole publisher's stage: a start-based gap (gap_seconds after the previous attempt started, and never before it
-- settled) instead of the cool-down; members as stage(plan). The one-argument stage stays for the dedicated writer.
create or replace function merger_handoff.stage(plan jsonb, gap_seconds integer)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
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
$$;

-- The publisher gives a batch or site row back to its lane, with a reason `wait` answers ("returned <reason>"). The
-- lane plans again and offers the same key, which replaces the row (offer). Never during a push.
create or replace function merger_handoff.return_lane(items bigint[], why text)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
begin
    -- A reason, and the file it is about when it is about one file ("lint proofs/x.lean"): the lane plans again
    -- without that file (round 3), instead of offering the same row until its tries run out.
    if why is null or why !~ '^[a-z][a-z0-9-]{0,39}( (proofs|statements|reductions)/[A-Za-z0-9_.''-]+[.]lean)?$' then
        raise exception 'invalid return reason';
    end if;
    perform 1 from publisher where singleton for update;
    if exists (select from attempt) then
        return false;
    end if;
    update review set disposition = 'retry', returned_reason = why
        where id = any(items) and disposition is null and lane <> 'pr';
    return true;
end;
$$;

-- Never land a receipt (its entry hash) twice across site claims: true when another site row carrying one of this
-- row's entry hashes is merged, or undecided and filed earlier.
create or replace function merger_handoff.site_duplicate(item bigint)
returns boolean language sql stable set search_path = merger_handoff, pg_catalog as $$
    select exists (
        select from review r
        cross join lateral jsonb_array_elements(case when jsonb_typeof(r.receipts) = 'array'
                                                     then r.receipts else '[]'::jsonb end) e
        join review o on o.lane = 'site' and o.id <> r.id
                     and o.receipts @> jsonb_build_array(jsonb_build_object('entry', e ->> 'entry'))
        where r.id = item and r.lane = 'site' and coalesce(e ->> 'entry', '') <> ''
          and (o.disposition = 'merged' or (o.disposition is null and (o.filing_at, o.id) < (r.filing_at, r.id))));
$$;

-- A lane that has credited one landed row itself settles that row's credit (claim, then acknowledge_credit), so
-- batch and site credits never pile up to credit_stop. Unlike the batch claim, this one row is claimed whatever its
-- retry time.
create or replace function merger_handoff.claim_credit_lane(
    lane_name text, token uuid, batch_size integer, key text, revision merger_handoff.oid
) returns table (id bigint, lane text, ref_key text, head merger_handoff.oid, merge merger_handoff.oid, receipts jsonb)
language sql set search_path = merger_handoff, pg_catalog as $$
    with selected as (
        select c.review_id from credit c
        join review r on r.id = c.review_id and r.lane = lane_name and r.ref_key = key and r.head = revision
        where c.acknowledged_at is null and batch_size >= 1
        for update of c
    ), claimed as (
        update credit c set claim = token, next_attempt_at = statement_timestamp() + interval '5 minutes'
        from selected s where c.review_id = s.review_id and token is not null
        returning c.review_id, c.merge
    )
    select r.id, r.lane, r.ref_key, r.head, c.merge, r.receipts
    from claimed c join review r on r.id = c.review_id order by r.id;
$$;

-- The sole publisher's selection, per lane: frontier(batch_width)'s rows (first on every one of their paths across
-- lanes), the earliest batch_width of EACH lane. A deep backlog of one lane (thousands of PR rows during a drain) never
-- keeps the other lanes' rows out of the publisher's view; the publisher shares its width between them.
create or replace function merger_handoff.frontier_by_lane(batch_width integer)
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    with eligible as (
        select r.id, row_number() over (partition by r.lane order by r.filing_at, r.id) n
        from review r
        where r.disposition is null and r.id in (select merger_handoff.eligible())
    )
    select r.* from review r join eligible e on e.id = r.id
    where e.n <= greatest(0, least(batch_width, (select stage_members from effective_limits())))
    order by r.filing_at, r.id;
$$;

-- A batch or site lane settles the store's credit of the files it has actually credited, by the row they belong to (its
-- key: a [batch] row's ref_key, the pull request; a [site] row's receipt number, the <seq> of its ref_key
-- <claim>:<seq>), the commit they landed in and their paths (it knows all three after a crash, a sweep or a claim that
-- changed hands; never the whole row at once). A row is acknowledged once every one of its files is settled.
-- 'settled': every named file matched a landed file of that row and the row is now acknowledged; 'partial': every named
-- file matched, the row still has files to settle; 'none': not every named file matched (nothing is settled then).
-- Round 12: a19d591 matched (lane, commit, path) only, so a lane that took a returned receipt as landed settled (and
-- finalized) ANOTHER claim's row landed at that path in that commit, and answered 'settled' when only some of the named
-- files had matched.
drop function if exists merger_handoff.settle_lane_items(text, merger_handoff.oid, text[]);
drop function if exists merger_handoff.finalize_lane_items(text, merger_handoff.oid, text[]);
create or replace function merger_handoff.lane_row_key(lane_name text, ref_key text)
returns text language sql immutable set search_path = merger_handoff, pg_catalog as $$
    select case when lane_name = 'site' then split_part(ref_key, ':', 2) else ref_key end;
$$;
create or replace function merger_handoff.settle_lane_items(lane_name text, key text, landed_in merger_handoff.oid,
                                                            items text[])
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    row_ids bigint[];
    open_rows integer;
begin
    if lane_name is null or lane_name not in ('batch', 'site') or key is null or key = '' or items is null
       or cardinality(items) = 0 then
        raise exception 'invalid settle';
    end if;
    perform 1 from credit c join review r on r.id = c.review_id and r.lane = lane_name
        where c.merge = landed_in and lane_row_key(lane_name, r.ref_key) = key for update of c;
    -- (every named file must be a file of a row of that key landed in that commit; else nothing is settled)
    if exists (select from unnest(items) p where not exists (
                   select from credit c join review r on r.id = c.review_id and r.lane = lane_name
                   join review_file f on f.review_id = r.id and f.path = p
                   where c.merge = landed_in and lane_row_key(lane_name, r.ref_key) = key)) then
        return 'none';
    end if;
    select array_agg(distinct c.review_id) into row_ids
    from credit c join review r on r.id = c.review_id and r.lane = lane_name
    join review_file f on f.review_id = r.id and f.path = any(items)
    where c.merge = landed_in and lane_row_key(lane_name, r.ref_key) = key;
    update credit c set settled_paths = array(select distinct p from unnest(c.settled_paths || t.paths) p order by 1),
        -- ([batch]: the lane settles a file only once its credit is recorded at the site (tools/batch_pr.sh: CREDIT ok or
        -- "credited at merge", the paid marker), so its settle is final too. [site] settles first, then records the
        -- receipts' credit states at the site, then finalize_lane_items)
        final_paths = case when lane_name = 'batch'
                           then array(select distinct p from unnest(c.final_paths || t.paths) p order by 1)
                           else c.final_paths end
    from (select f.review_id, array_agg(f.path) paths
          from review_file f where f.review_id = any(row_ids) and f.path = any(items) group by f.review_id) t
    where c.review_id = t.review_id and c.acknowledged_at is null;
    update credit c set acknowledged_at = clock_timestamp(), claim = null
    where c.review_id = any(row_ids) and c.acknowledged_at is null
      and not exists (select from review_file f where f.review_id = c.review_id and f.path <> all(c.settled_paths));
    select count(*) into open_rows from credit c where c.review_id = any(row_ids) and c.acknowledged_at is null;
    return case when open_rows = 0 then 'settled' else 'partial' end;
end;
$$;

-- Round 8: the lane has recorded these files' credit at the site (D1) too: a [site] run or sweep calls this after the
-- site's queue took the receipts' credit states (tools/site_batch.sh), with the row's key, the commit they landed in and
-- their paths, as settle_lane_items. 'final': every named file matched and its row has every file final; 'partial':
-- every named file matched, the row still has files that are not; 'none': not every named file matched (an unknown
-- commit, another row's file, a row of the other lane: nothing is recorded then). The 035 rollback refuses while a batch
-- or site credit is not acknowledged here AND final there: a receipt whose site credit is still owed after a rollback
-- would be postponed by every later sweep (a 028 store cannot name the publisher's landings), so a rollback must find
-- none.
create or replace function merger_handoff.finalize_lane_items(lane_name text, key text, landed_in merger_handoff.oid,
                                                              items text[])
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    row_ids bigint[];
    open_rows integer;
begin
    if lane_name is null or lane_name not in ('batch', 'site') or key is null or key = '' or items is null
       or cardinality(items) = 0 then
        raise exception 'invalid finalize';
    end if;
    perform 1 from credit c join review r on r.id = c.review_id and r.lane = lane_name
        where c.merge = landed_in and lane_row_key(lane_name, r.ref_key) = key for update of c;
    if exists (select from unnest(items) p where not exists (
                   select from credit c join review r on r.id = c.review_id and r.lane = lane_name
                   join review_file f on f.review_id = r.id and f.path = p
                   where c.merge = landed_in and lane_row_key(lane_name, r.ref_key) = key)) then
        return 'none';
    end if;
    select array_agg(distinct c.review_id) into row_ids
    from credit c join review r on r.id = c.review_id and r.lane = lane_name
    join review_file f on f.review_id = r.id and f.path = any(items)
    where c.merge = landed_in and lane_row_key(lane_name, r.ref_key) = key;
    update credit c set final_paths = array(select distinct p from unnest(c.final_paths || t.paths) p order by 1)
    from (select f.review_id, array_agg(f.path) paths
          from review_file f where f.review_id = any(row_ids) and f.path = any(items) group by f.review_id) t
    where c.review_id = t.review_id;
    select count(*) into open_rows from credit c where c.review_id = any(row_ids)
      and exists (select from review_file g where g.review_id = c.review_id and g.path <> all(c.final_paths));
    return case when open_rows = 0 then 'final' else 'partial' end;
end;
$$;

-- Round 6: the durable record that a commit on main is the sole publisher's [batch] or [site] landing is this store, not a
-- GitHub read (7695359 read the publisher's journal ref, cached per run; a stale cache, a cold sweep and pre-trailer
-- landings each lost settlements). publisher_landings(commits): every one of these commits that a batch or site row
-- landed in, with its state: 'confirmed' (confirm() ran: the row's credit names it, settle_lane_items settles it) or
-- 'staged' (the merge of a batch or site member of the staged attempt: pushed perhaps, and confirm() not run yet, so
-- settle_lane_items answers 'none' until it has: the lanes keep that credit owed). Any other commit is not returned. The
-- lanes ask once per sweep for every commit they are about to credit (tools/batch_lib.sh publisher_landings_load).
create or replace function merger_handoff.publisher_landings(commits text[])
returns table (landing text, state text) language sql stable set search_path = merger_handoff, pg_catalog as $$
    select distinct c.merge::text, 'confirmed'
    from credit c join review r on r.id = c.review_id and r.lane in ('batch', 'site')
    where c.merge = any(commits)
    union
    select distinct m.merge, 'staged'
    from attempt a cross join lateral jsonb_to_recordset(a.members) m(id bigint, merge text)
    join review r on r.id = m.id and r.lane in ('batch', 'site')
    where m.merge = any(commits);
$$;

create or replace function merger_handoff.release_fenced(owner_tip merger_handoff.oid, journal_tip merger_handoff.oid)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    last_attempt timestamptz;
    sole_attempt boolean;
begin
    select attempted_at into last_attempt from publisher where singleton for update;
    select sole into sole_attempt from attempt where singleton;
    -- A sole-publisher attempt (staged by stage(plan, gap_seconds)), or any attempt while in use: hold at least the sole
    -- publisher's push kill (150 s, at most 300 s) plus margin, as a push may still land until then, even when the
    -- switch went off (admission(NULL) clears in_use) after the stage. Otherwise 028's 90 s.
    if owner_tip is null or last_attempt is null or last_attempt
           + make_interval(secs => (select case when in_use or coalesce(sole_attempt, false)
                                                then greatest(310, cooldown_seconds) else 90 end
                                    from effective_limits())) > clock_timestamp() then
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

-- 028 signature: PR-lane credits only (writer_credit.py credits PRs through credit.sh).
create or replace function merger_handoff.claim_credit(token uuid, batch_size integer)
returns table (id bigint, pr integer, head merger_handoff.oid, merge merger_handoff.oid)
language sql set search_path = merger_handoff, pg_catalog as $$
    with selected as (
        select c.review_id from credit c join review r on r.id = c.review_id and r.lane = 'pr'
        where c.acknowledged_at is null and c.next_attempt_at <= statement_timestamp()
        order by c.next_attempt_at, c.review_id
        limit greatest(0, least(batch_size, (select credit_claim_batch from effective_limits())))
        for update of c skip locked
    ), claimed as (
        update credit c set claim = token, next_attempt_at = statement_timestamp() + interval '5 minutes'
        from selected s where c.review_id = s.review_id and token is not null
        returning c.review_id, c.merge
    )
    select r.id, r.pr, r.head, c.merge from claimed c join review r on r.id = c.review_id order by r.id;
$$;

-- Credits of the batch and site lanes, settled with acknowledge_credit() like the PR lane.
create or replace function merger_handoff.claim_credit_lane(lane_name text, token uuid, batch_size integer)
returns table (id bigint, lane text, ref_key text, head merger_handoff.oid, merge merger_handoff.oid, receipts jsonb)
language sql set search_path = merger_handoff, pg_catalog as $$
    with selected as (
        select c.review_id from credit c join review r on r.id = c.review_id and r.lane = lane_name
        where c.acknowledged_at is null and c.next_attempt_at <= statement_timestamp()
        order by c.next_attempt_at, c.review_id
        limit greatest(0, least(batch_size, (select credit_claim_batch from effective_limits())))
        for update of c skip locked
    ), claimed as (
        update credit c set claim = token, next_attempt_at = statement_timestamp() + interval '5 minutes'
        from selected s where c.review_id = s.review_id and token is not null
        returning c.review_id, c.merge
    )
    select r.id, r.lane, r.ref_key, r.head, c.merge, r.receipts
    from claimed c join review r on r.id = c.review_id order by r.id;
$$;

create or replace function merger_handoff.cooled_down()
returns boolean language sql stable set search_path = merger_handoff, pg_catalog as $$
    select coalesce(greatest(attempted_at, settled_at)
                    + make_interval(secs => (select cooldown_seconds from effective_limits()))
                    <= statement_timestamp(), true)
        and not exists (select from attempt)
    from publisher where singleton;
$$;

-- Shadow rows are measurement only. Drop those older than the given age.
create or replace function merger_handoff.prune_shadow(older_than interval)
returns bigint language sql set search_path = merger_handoff, pg_catalog as $$
    with gone as (
        delete from review r where r.disposition = 'shadow' and r.offered_at < clock_timestamp() - older_than
            and not exists (select from credit c where c.review_id = r.id)
        returning 1
    ) select count(*) from gone;
$$;

-- Round 7: the store's schema, named explicitly (tools/writer_admission.py publisher-landings reads it; a store with 035's
-- tables but no row here, or an older revision, is an earlier 035 whose answers the lanes do not trust: unknown, never
-- "028"). Revision 7: publisher_landings(commits) and eligible() are present. Revision 8: per-file eligible() and
-- crossed(), credit.final_paths and finalize_lane_items() (the D1 side of a lane credit, which the rollback requires).
-- Revision 9: review.split_until and split_crossed() (a split row keeps its reservations until it is offered again).
-- Revision 10: review_file.seq / held / given_back, release_held(), cycle-only crossed() (holds never end by time).
-- Revision 11: a [site] row is one receipt file (offer_site, site_offer, the set's outcome), one rank per row; crossed(),
-- split_crossed(), release_held() and the split holds are gone (no cycle can form); the staged-admission guard compares
-- the whole rank. Revision 12: outcome() answers a [site] set per receipt; settle_lane_items() / finalize_lane_items()
-- take the row's key (the [batch] pull request, the [site] receipt number) and answer settled only when every named
-- file matched.
create table if not exists merger_handoff.schema_version (
    migration text primary key check (migration ~ '^[0-9]{3}$'),
    revision integer not null check (revision >= 1)
);
insert into merger_handoff.schema_version (migration, revision) values ('035', 12)
    on conflict (migration) do update set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);

revoke all on all tables in schema merger_handoff from public;
revoke all on all sequences in schema merger_handoff from public;
revoke execute on all functions in schema merger_handoff from public;

commit;
