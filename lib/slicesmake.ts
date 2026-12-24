import "server-only";
import { getProblem } from "@/lib/catalog";
import { CRON, deskOnline, dropBase, freeForTables, getStepRows, mergesDue, SOLVED_KEY, STEPS_COMPACT, type Solved } from "@/lib/db";
import { kvJsonKey } from "@/lib/edgecache";
import { ledgerInParts, physics } from "@/lib/ledger";
import { ESCROW_FROM, prKey, type EscrowRow, type LedgerEntry, type ProfileSlice } from "@/lib/ledgercore";
import { bucketOf, decodeSlice, encodeSlice, joinEscrow, joinSlices, mergedOrder, type MergedEntry, type SliceJSON } from "@/lib/profileslice";
import { longPr } from "@/lib/solvedrows";
import { bucketKey, copiesStored, ESCROW, lastCopies, LIGHT_ESCROW, lightKey, MAX_AGE_MS, putBucket, putEscrow, slicesLateOn } from "@/lib/profileslicekv";
import { REPO } from "@/lib/site";
import { REDUCTION_FILE_RE, STEP_RE, stepFacts, type StepRow } from "@/lib/steps";
import { rowsOf } from "@/lib/tablesmake";
import { env as cfEnv } from "cloudflare:workers";

/**
 * The profile slices (lib/profileslicekv.ts) that nobody has made: missing, or left to age because the runs that hold the whole
 * ledger are cut off at the Worker's 128 MB before they write them. 24 Dec 2026: buckets 8 to 18 of 128 had none, and every profile in them
 * answered 503 (Error 1102) at every opening, since a page without a slice builds the whole ledger too.
 *
 * This run never holds the ledger. It reads its shards a few at a time and keeps the entries of the people in the buckets it makes,
 * with the statements and reductions of everybody; points, first solves and closures come from the stored merged solved list, whose rows
 * are read a few at a time (lib/tablesmake.ts). Each bucket is stored as soon as it is made.
 *
 * It writes on keys of its own, never on those of a sweep or a visitor, and the reader joins the two (lib/profileslicekv.ts readBoth): whatever KV answers
 * here, nothing they stored is lost. The copies carry the date of the list. Its own are replaced only when the list is clearly newer (SURE_MS), and what
 * the last copy has and the new one lacks is carried over, so that no page shows less than before.
 */
const MARK_KEY = "slices-run:v1";
/** A bucket (or the escrow table) older than this is made here: past it a page says that it is late. Complete sweeps leave none that old. */
const OLD_MS = MAX_AGE_MS;
/** At most this many buckets in a run; half as many after each run in a row that was cut off. */
const AT_MOST = 12;
/** The list is dated when it was stored, but whoever stored it may have held the ledger for 5 minutes (lib/db.ts MERGE_TTL) and the database's
 * rows for 10. Within this time of a copy it may be the older of the two, and would lower a figure: the copy stays. */
const SURE_MS = 15 * 60_000;
/** A run that KV or the database keeps waiting gives up, before another one or the merges may begin in this isolate (lib/db.ts CRON: 2 minutes);
 * what it has stored stays. The questions asked every minute have LOOK_MS, and the merges then have the minute, as without this run. */
const RUN_MS = 90_000, LOOK_MS = 10_000;
async function within<T>(ms: number, p: Promise<T>): Promise<T> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  return Promise.race([p, new Promise<never>((_, no) => { timer = setTimeout(() => no(new Error(`no answer in ${ms / 1000} s`)), ms); })]).finally(() => clearTimeout(timer));
}
type KV = { get(k: string, o: { type: "text" | "arrayBuffer"; cacheTtl?: number }): Promise<unknown>; put(k: string, v: string, o: { expirationTtl: number }): Promise<void> };
const kv = () => (cfEnv as unknown as { DESK_KV?: KV }).DESK_KV ?? null;

/** Called by the cron every minute, after the tables and before the merges; at: the minute it stands for. Null when the minute is not taken, else how
 * many copies were stored. It takes one minute in three (not the one of the tables): two runs, 100 seconds each at most, are never
 * near enough for the second to be answered a copy from before the first. */
export async function renewSlices(at = Date.now()): Promise<number | null> {
  const work = await within(LOOK_MS, toMake(at));
  if (!work) return null;
  const { want, escrow, failed } = work;
  // (asked again: while KV answered, the run of another minute may have begun the merges here, and dropBase would take their ledger away)
  if (!(await freeForTables())) return null;
  CRON.slices = Date.now();
  try {
    const note = (n: number) => within(LOOK_MS, kv()!.put(MARK_KEY, `${n} ${Date.now()}`, { expirationTtl: 86_400 }));
    await note(failed + 1);
    await dropBase();
    const written = await within(RUN_MS + LOOK_MS, makeSlices(want, escrow, Date.now() + RUN_MS));
    if (written) await note(0).catch(() => undefined); // (nothing to make them from, or only a list too old: wait too)
    return written ?? 0;
  } catch (e) {
    console.error({ event: "slices_error", error: String(e).slice(0, 300) });
    return 0; // (the merges wait for the next minute all the same)
  } finally {
    CRON.slices = 0;
  }
}
/** What a run of this minute has to make, and how many before it failed in a row; null: not this minute. */
async function toMake(at: number): Promise<{ want: number[]; escrow: boolean; failed: number } | null> {
  if (!deskOnline || !slicesLateOn() || !(await freeForTables())) return null;
  const { listAt } = await mergesDue();
  if (!listAt || Math.floor(at / 60_000) % 3 !== 2) return null;
  const made = await copiesStored(), now = Date.now();
  if (!made) return null;
  const old = (t: number) => now - t > OLD_MS;
  const want = made.buckets.map((t, i) => ({ t, i })).filter((b) => old(b.t)).sort((a, b) => a.t - b.t).map((b) => b.i);
  if (!want.length && !old(made.escrow)) return null;
  const text = await kv()!.get(MARK_KEY, { type: "text" }), [n, last] = typeof text === "string" ? text.split(" ").map(Number) : [0, 0], failed = n || 0;
  // After a run that did not end: 3, 6, then 10 minutes. Noted before the work, so that a run cut off counts.
  if (failed && now - last < Math.min(10, 3 * failed) * 60_000) return null;
  // (and with other buckets first: one that cannot be made must not keep the others from their turn; the escrow table, made before them, is left out of every other try)
  const from = want.length ? failed % want.length : 0, most = Math.max(2, AT_MOST >> Math.min(failed, 3));
  return { want: [...want.slice(from), ...want.slice(0, from)].slice(0, most), escrow: old(made.escrow) && !(want.length && failed % 2), failed };
}

type When = { merged_at: string; pr: number };
/** The ledger's order (lib/ledgercore.ts computeWorld). */
const order = (a: When, b: When) => (a.merged_at < b.merged_at ? -1 : a.merged_at > b.merged_at ? 1 : a.pr - b.pr);
type Reduction = When & { rid: string; target: string; handle: string; n: number | null };

/** Every step of the database, a few at a time from the copy that lib/db.ts api() keeps (parsed whole it is about 30 MB); without one of the last
 * 6 hours, as the site reads them. Throws when there is none: people would lose the proofs of steps. */
async function eachStep(look: (s: ReturnType<typeof stepFacts>) => void): Promise<void> {
  const bytes = await kv()!.get(`v1:${STEPS_COMPACT}`, { type: "arrayBuffer", cacheTtl: 60 });
  const copy = bytes instanceof ArrayBuffer ? rowsOf(new Uint8Array(bytes), (r: StepRow) => stepFacts(r)) : null;
  if (copy?.length && Date.now() - copy.at < 6 * 3_600_000) { for (const s of copy.rows()) look(s); return; }
  const rows = await getStepRows();
  if (!rows.length) throw new Error("no steps");
  for (const r of rows) look(stepFacts(r));
}

/** Makes and stores these buckets, and the escrow table when asked. Answers how many copies were stored, or null when
 * something it needs cannot be read. until: when it stops. */
export async function makeSlices(buckets: number[], escrow: boolean, until = Infinity): Promise<number | null> {
  const picked = new Set(buckets), here = (k: string) => picked.has(bucketOf(k));
  const read = Date.now();
  const mine = new Map<string, LedgerEntry[]>(), formalized = new Map<string, When>(), reds: Reduction[] = [];
  const add = <T>(m: Map<string, T[]>, k: string, v: T) => { const l = m.get(k); if (l) l.push(v); else m.set(k, [v]); };
  // (one string for each name: parsed, every entry has its own)
  const names = new Map<string, string>(), one = <T extends string | null>(x: T): T => (x === null ? x : (names.get(x) ?? (names.set(x, x), x)) as T);
  const slim = <T extends { handle: string; agent: string | null; model: string | null }>(e: T): T => ({ ...e, handle: one(e.handle), agent: one(e.agent), model: one(e.model) });
  let entries = 0;
  for await (const part of ledgerInParts()) {
    if (Date.now() > until) throw new Error("the ledger took too long");
    entries += part.length;
    for (const e of part) {
      if (e.kind === "statement") {
        const f = formalized.get(e.id);
        if ((!f || order(e, f) < 0) && getProblem(e.id)?.kind === "unformalized") formalized.set(e.id, { merged_at: e.merged_at, pr: e.pr });
      } else if (e.kind === "reduction") {
        const m = REDUCTION_FILE_RE.exec(e.path);
        if (m) reds.push({ rid: `${m[1]}.R${m[2]}`, target: m[1], handle: one(e.handle), n: e.hyps, merged_at: e.merged_at, pr: e.pr });
      }
      const k = e.handle.toLowerCase();
      if (here(k)) add(mine, one(k), { ...slim(e), path: "" });
    }
  }
  if (!entries) return null;

  // The database's steps: the points of those these people proved, whether a reduced step exists, the size of a reduction that does not say it.
  const ids = new Set<string>(), prs = new Set<string>();
  for (const l of mine.values()) for (const e of l) if (e.kind === "proof") { ids.add(e.id); prs.add(String(e.pr)); }
  const sizes = new Map<string, number>();
  for (const r of reds) { if (STEP_RE.test(r.target)) ids.add(r.target); if (r.n === null) sizes.set(r.rid, 0); }
  const steps = new Map<string, number>();
  await eachStep((s) => {
    if (ids.has(s.id)) steps.set(s.id, s.points);
    const n = sizes.get(s.reduction);
    if (n !== undefined) sizes.set(s.reduction, n + 1);
  });
  // The registered reductions, with computeWorld's rules.
  const valid = new Map<string, Reduction & { n: number }>(), perTarget = new Map<string, number>();
  const isStep = (id: string, before: When) => {
    if (steps.has(id)) return true;
    const m = STEP_RE.exec(id), r = m && valid.get(`${m[1]}.R${m[2]}`);
    return !!r && Number(m![3]) <= r.n && order(r, before) < 0;
  };
  for (const r of reds.sort(order)) {
    const n = r.n ?? sizes.get(r.rid) ?? 0, before = perTarget.get(r.target) ?? 0;
    if (valid.has(r.rid) || n < 2 || n > 4 || before >= 3 || !(getProblem(r.target) || isStep(r.target, r))) continue;
    perTarget.set(r.target, before + 1);
    valid.set(r.rid, Object.assign(r, { n }));
  }
  reds.length = 0;

  // (let go of below, before the buckets are made: with its bytes it is about 17 MB)
  let list = await kv()!.get(kvJsonKey(SOLVED_KEY), { type: "arrayBuffer", cacheTtl: 30 }).then((b) => (b instanceof ArrayBuffer ? rowsOf(new Uint8Array(b)) : null));
  if (!list?.length) return null;
  const at = Math.min(read, list.at);
  const record = new Map<string, Solved>(), solved = new Set<string>(), closed = new Map<string, Solved[]>(), helped = new Map<string, Solved[]>(), paid = new Set<string>();
  for (const s of list.rows()) {
    const pr = prKey(s.pr_url), k = s.handle.toLowerCase();
    if (prs.has(pr)) record.set(pr, slim(s));
    if (ids.has(s.problem_id)) solved.add(s.problem_id);
    if (pr.endsWith("#closed")) {
      if (here(k)) add(closed, k, s);
      for (const c of new Set(s.contributors?.map((h) => h.toLowerCase()))) if (c !== k && here(c)) add(helped, c, s);
    }
    // (a step proof since the escrow is paid only once its tree is released)
    if (escrow && s.points > 0 && s.polarity === "proof" && Date.parse(s.created_at) >= ESCROW_FROM) {
      const m = STEP_RE.exec(s.problem_id);
      if (m) paid.add(`${m[1]}.R${m[2]}`);
    }
  }
  list = null;
  let written = 0;
  if (escrow) {
    const [old, near] = (await lastCopies<{ r: EscrowRow[] }>([ESCROW, LIGHT_ESCROW])).filter((t) => Array.isArray(t.r));
    if (!old?.usable || old.at < at) {
      const last = new Map((old ? joinEscrow(old.r, near?.r ?? []) : []).map((r) => [r[0], r])), out: EscrowRow[] = [];
      for (const [rid, r] of valid) {
        // (the last table's own row, changed: two tables of tens of thousands of rows are not held at once)
        const row = last.get(rid) ?? [rid, 0, 0, ""];
        [row[1], row[2], row[3]] = [r.n, paid.has(rid) || row[2] ? 1 : 0, one(r.handle.toLowerCase())];
        out.push(row);
        last.delete(rid);
      }
      await putEscrow([...out, ...last.values()], at);
      written++;
    }
  }

  const url = (pr: number) => `https://github.com/${REPO}/pull/${pr}`;
  const byPr = new Map([...valid.values()].map((r) => [String(r.pr), r.rid]));
  const results = new Map<string, ReturnType<typeof physics>>(), won = new Set<string>();
  for (const c of physics()) {
    if (c.first && won.has(c.problem_id)) continue;
    if (c.first) won.add(c.problem_id);
    if (here(c.handle.toLowerCase())) add(results, c.handle.toLowerCase(), c);
  }
  const sliceOf = (k: string): ProfileSlice => {
    const credits: { t: number; handle: string; row: ProfileSlice["rows"][number] }[] = [], events: ProfileSlice["events"] = [];
    const event = (handle: string, kind: string, problem_id: string, detail: string, created_at: string, pr: string) =>
      events.push({ id: -1 - events.length, kind, problem_id, detail, created_at, handle, pr });
    const credit = (t: string, handle: string, row: ProfileSlice["rows"][number]["row"]) => credits.push({ t: Date.parse(t), handle, row: { pk: prKey(row.pr_url), row } });
    for (const e of (mine.get(k) ?? []).sort(order)) {
      const pr = url(e.pr), problem = getProblem(e.id);
      if (e.kind === "statement") { if (problem) event(e.handle, "formalized", e.id, pr, e.merged_at, pr); }
      else if (e.kind === "shorter") event(e.handle, "shorter", e.id, pr, e.merged_at, pr);
      else if (e.kind === "reduction") {
        const rid = byPr.get(String(e.pr)), r = rid && valid.get(rid);
        if (r) event(e.handle, "reduced", r.target, `${rid} into ${r.n} steps`, e.merged_at, pr);
      } else {
        const f = formalized.get(e.id), d = record.get(String(e.pr));
        if (problem ? problem.kind === "unformalized" && !(f && order(f, e) < 0) : !(STEP_RE.test(e.id) && isStep(e.id, e))) continue;
        if (!d && !solved.has(e.id)) continue; // (merged since the list was made: with the next copy)
        const held = d && !d.points && Date.parse(d.created_at) >= ESCROW_FROM ? steps.get(e.id) : 0;
        credit(e.merged_at, e.handle, { ...(held ? { held } : {}), problem_id: d?.problem_id ?? e.id, polarity: d?.polarity ?? e.polarity, pr_url: pr,
          agent: d?.agent ?? e.agent, model: d?.model ?? e.model, points: d?.points ?? 0, created_at: d?.created_at ?? e.merged_at });
        event(e.handle, "accepted", e.id, pr, e.merged_at, pr);
      }
    }
    for (const s of closed.get(k) ?? []) {
      const pr = prKey(s.pr_url).slice(0, -7), rid = byPr.get(pr), link = `${url(Number(pr))}#closed`, when = new Date(s.created_at).toISOString();
      if (!rid) continue; // (not a reduction of the ledger: the database's profile has it)
      credit(s.created_at, s.handle, { problem_id: s.problem_id, polarity: s.polarity, pr_url: link, agent: s.agent ?? "reduction", model: s.model, points: s.points, created_at: s.created_at });
      event(s.handle, "accepted", s.problem_id, `closed by reduction ${rid}`, when, link);
    }
    credits.sort((a, b) => a.t - b.t);
    events.sort((a, b) => Date.parse(a.created_at) - Date.parse(b.created_at));
    for (const c of results.get(k) ?? []) {
      credit(c.created_at, c.handle, { problem_id: c.problem_id, polarity: c.polarity, pr_url: c.pr_url, agent: c.agent, model: c.model, points: c.points, created_at: c.created_at });
      event(c.handle, "accepted", c.problem_id, c.pr_url, c.created_at, c.pr_url);
    }
    return { name: credits[0]?.handle ?? events[0]?.handle ?? null, rows: credits.map((c) => c.row), events,
      closures: (helped.get(k) ?? []).map((s) => ({ problem_id: s.problem_id, lead: s.handle, created_at: s.created_at })) };
  };

  for (const i of buckets) {
    if (Date.now() > until) break;
    const [old, near] = await lastCopies<{ h: Record<string, unknown> }>([bucketKey(i), lightKey(i)]);
    if (old?.usable && old.at > at - SURE_MS) continue;
    const people = new Set([...mine.keys(), ...closed.keys(), ...helped.keys(), ...results.keys()].filter((k) => bucketOf(k) === i));
    const h: Record<string, SliceJSON> = Object.create(null), before = old?.h && typeof old.h === "object" ? old.h : {};
    if (near?.h && typeof near.h === "object") for (const [k, x] of Object.entries(near.h)) if (decodeSlice(x)) before[k] = Object.hasOwn(before, k) && decodeSlice(before[k]) ? joinSlices(before[k] as SliceJSON, x as SliceJSON) : x;
    for (const k of people) {
      const made = { slice: sliceOf(k), merged: mergedOrder(mine.get(k) ?? []) as MergedEntry[] };
      const all = Object.hasOwn(before, k) ? together(before[k], made) : made;
      mine.delete(k);
      delete before[k];
      h[k] = encodeSlice(all.slice, all.merged);
    }
    for (const k of Object.keys(before)) if (!h[k] && decodeSlice(before[k])) h[k] = before[k] as SliceJSON;
    await putBucket(i, h, at);
    written++;
  }
  return written;
}

type Part = { slice: ProfileSlice; merged: MergedEntry[] };
/** The new part, with what only the last one has: only that is taken out of its stored form. A proof that still gives 0 points keeps the
 * amount said to be on hold: this run does not work it out for a step the database does not have. */
function together(stored: unknown, made: Part): Part {
  if (!Array.isArray(stored) || stored.length < 5 || !stored.slice(1, 5).every(Array.isArray)) return made;
  const [name, rows, events, closures, merged] = stored as SliceJSON, b = made.slice;
  const pk = (a: SliceJSON[1][number]) => prKey(longPr(String(a[2]))), row = new Map(b.rows.map((r) => [r.pk, r.row]));
  const event = new Set(b.events.map((e) => `${e.kind} ${e.pr}`)), closure = new Set(b.closures.map((c) => c.problem_id)), prs = new Set(made.merged.map((m) => m.pr));
  for (const a of rows) {
    const is = Number(a[7]) > 0 ? row.get(pk(a)) : undefined;
    if (is && !is.points && !is.held) is.held = Number(a[7]);
  }
  const { slice: a, merged: more } = decodeSlice([name, rows.filter((x) => !row.has(pk(x))), events.filter((x) => !event.has(`${x[1]} ${longPr(String(x[5]))}`)),
    closures.filter((x) => !closure.has(String(x[0]))), merged.filter((x) => !prs.has(Number(x[0])))])!;
  return {
    slice: { name: b.name ?? a.name, rows: [...a.rows, ...b.rows], events: [...a.events, ...b.events], closures: [...a.closures, ...b.closures] },
    merged: more.length ? mergedOrder([...more, ...made.merged]) : made.merged,
  };
}
