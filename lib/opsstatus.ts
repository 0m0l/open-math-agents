import "server-only";
import { env } from "cloudflare:workers";
import { cachedJSON } from "@/lib/edgecache";
import { ledgerStatus } from "@/lib/ledgerstatus";
import { ledgerStatusEnv } from "@/lib/ledgerstatusenv";
import { SITE } from "@/lib/site";
import { OTHERS_KEY, PRS_KEY, snapshotPages, type PendingKv } from "@/lib/pending-snapshot";
import { submitLiveStrict, submitStore } from "@/lib/submitenv";
import type { D1Like } from "@/lib/submitstore";
import { ALERTED, alertFor, assess, countsOf, dayOf, hourOf, mergerLine, newMerges, waiting, SAMPLE_MS, type Day, type LastMerge, type Sample } from "@/lib/opsstatus-core";

/**
 * The collector behind /live/status and /live/queue (docs/ops-status.md). The Worker's cron runs it every five minutes;
 * the pages only read what it stored, so a visitor never causes a request to GitHub. It reads and counts: nothing here
 * can change what is checked, merged or credited.
 */
const STATE = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/merger-state";
const KEEP_HOURS = 24 * 35, KEEP_DAYS = 400;
export const CHART_HOURS = 48, BAR_DAYS = 30;

const SCHEMA = [
  // (h:<hour> and d:<day> counters; see lib/opsstatus-core.ts countsOf)
  "CREATE TABLE IF NOT EXISTS ops_counts (bucket TEXT NOT NULL, k TEXT NOT NULL, n INTEGER NOT NULL, PRIMARY KEY (bucket, k)) WITHOUT ROWID",
  "CREATE TABLE IF NOT EXISTS ops_state (k TEXT PRIMARY KEY, v TEXT NOT NULL) WITHOUT ROWID",
];
type Env = { SUBMISSIONS?: D1Like; DESK_KV?: PendingKv; OPS_SAMPLES?: unknown; OPS_ALERT_WEBHOOK?: unknown; STATUS_PARTS?: unknown };
const bindings = () => env as unknown as Env;

/** The fuller status page (components/StatusParts.tsx), off unless STATUS_PARTS is "1". */
export const statusPartsOn = () => String(bindings().STATUS_PARTS ?? "").trim() === "1";

async function text(name: string): Promise<string | null> {
  try {
    const r = await fetch(`${STATE}/${name}`, { signal: AbortSignal.timeout(15_000) });
    return r.ok ? await r.text() : null;
  } catch { return null; }
}
const or = <T>(p: Promise<T>): Promise<T | null> => p.catch(() => null);
const time = (v: unknown) => { const t = typeof v === "string" ? Date.parse(v) : NaN; return Number.isNaN(t) ? null : t; };

async function readMerger(now: number, known: LastMerge | null): Promise<{ merger: Sample["merger"]; merges: number[]; last: LastMerge | null }> {
  const [saved, status, vlog, queue] = await Promise.all(["saved", "status.txt", "vlog.txt", "queue.tsv"].map(text));
  const savedAt = Number(saved?.trim() || NaN) * 1000, line = status === null ? null : mergerLine(status);
  if (!Number.isFinite(savedAt) || !line || vlog === null) return { merger: null, merges: [], last: known };
  const { times, last } = newMerges(vlog, savedAt, known);
  // (the queue itself when it was read: the count in the status line is minutes older and includes failed checks)
  const q = queue === null ? null : waiting(queue, now);
  return { merger: { savedAt, ...line, waiting: q?.passed ?? null, failed: q?.failed ?? null, lastMergeAt: last?.t ?? null, ages: q?.ages ?? null }, merges: times, last };
}

async function readSite(db: D1Like, now: number): Promise<{ site: Sample["site"]; hours: { h: string; n: number }[] }> {
  const store = submitStore();
  if (!store) return { site: null, hours: [] };
  const since = new Date(now - CHART_HOURS * 3_600_000).toISOString();
  const [live, c, r] = await Promise.all([submitLiveStrict(), store.counts(),
    // Match migration 0021’s partial index when present. Accepted files have not landed yet.
    db.prepare("SELECT substr(landed_at, 1, 13) AS h, COUNT(*) AS n, MAX(landed_at) AS last FROM sub_queue WHERE state IN ('landed', 'accepted') AND state = 'landed' AND landed_at >= ?1 GROUP BY h ORDER BY h")
      .bind(since).all<{ h: string; n: number; last: string }>()]);
  if (live === null) return { site: null, hours: [] };
  return { site: { live, waiting: c.queued ?? 0, landed: c.landed ?? 0, rejected: c.rejected ?? 0, lastLandedAt: time(r.results.at(-1)?.last), creditOwed: c.credit_owed ?? 0 },
    hours: r.results.map((x) => ({ h: x.h, n: Number(x.n) })) };
}

async function readLedger(now: number): Promise<Sample["ledger"]> {
  const s = ledgerStatusEnv();
  const l = await ledgerStatus(s.db, s, new Date(now)) as unknown as { main?: { observed_at?: unknown } | null; credit_check?: Report; sender?: Report };
  type Report = { updated_at?: unknown; red?: unknown; error?: unknown; bad_count?: unknown } | null | undefined;
  const report = (r: Report) => { const at = time(r?.updated_at); return at === null ? null : { at, red: r?.red !== false, unread: r?.error != null, bad: typeof r?.bad_count === "number" ? r.bad_count : null }; };
  return { mainObservedAt: time(l.main?.observed_at), creditCheck: report(l.credit_check), sender: report(l.sender) };
}

/** The totals of the merger's list of pull requests: its first page has them. Read straight from KV, as the next one is:
 *  lib/submissions.ts and lib/otherprs.ts load the whole problem catalogue, too much for a job that runs every minute. */
async function readChecks(): Promise<Sample["checks"]> {
  const l = await bindings().DESK_KV?.get(PRS_KEY, { type: "json", cacheTtl: 60 }) as { at: string; open?: number[]; queue: { running: number; queued: number | null } } | null | undefined;
  return l ? { at: Date.parse(l.at), running: l.queue.running, queued: l.queue.queued, open: l.open?.length ?? null } : null;
}

/** The open pull requests that the proposal vote reads: tools/proposal_vote.py goes by the same start of the title. */
async function readProposals(now: number): Promise<number | null> {
  const kv = bindings().DESK_KV;
  const l = await kv?.get(OTHERS_KEY, { type: "json", cacheTtl: 60 }) as { at: string; others: { title: string }[] } | null | undefined;
  if (!kv || !l || !(now - Date.parse(l.at) < 7200_000)) return null;
  let n = 0;
  for await (const page of snapshotPages<{ title: string }, "others">(kv, OTHERS_KEY, "others", l)) n += page.filter((p) => /^problem proposal/i.test(p.title)).length;
  return n;
}

async function getState(db: D1Like, k: string): Promise<string | null> {
  return (await db.prepare("SELECT v FROM ops_state WHERE k = ?1").bind(k).first<{ v: string }>())?.v ?? null;
}
const putState = (db: D1Like, k: string, v: string) =>
  db.prepare("INSERT INTO ops_state (k, v) VALUES (?1, ?2) ON CONFLICT (k) DO UPDATE SET v = excluded.v").bind(k, v);

/** One sample, at most every five minutes. Off unless OPS_SAMPLES is "1". */
export async function runOpsSample(now = Date.now()): Promise<Sample | null> {
  const db = bindings().SUBMISSIONS;
  if (!db || String(bindings().OPS_SAMPLES ?? "").trim() !== "1") return null;
  // (every minute's cron asks; the fifth's slot is taken by one run, whichever comes first)
  const slot = String(Math.floor(now / SAMPLE_MS));
  let claimed: { v: string } | null;
  const claim = () => db.prepare("INSERT INTO ops_state (k, v) VALUES ('slot', ?1) ON CONFLICT (k) DO UPDATE SET v = excluded.v WHERE CAST(ops_state.v AS INTEGER) < CAST(excluded.v AS INTEGER) RETURNING v")
    .bind(slot).first<{ v: string }>();
  try { claimed = await claim(); } catch { await db.batch(SCHEMA.map((q) => db.prepare(q))); claimed = await claim(); }
  if (!claimed) return null;

  // The last merge seen is kept across samples: the saved log rolls over, and its lines carry no date.
  const known = JSON.parse((await getState(db, "merges")) ?? "null") as LastMerge | null;
  const [m, site, ledger, checks, proposals] = await Promise.all([readMerger(now, known), or(readSite(db, now)), or(readLedger(now)), or(readChecks()), or(readProposals(now))]);
  const sample: Sample = { at: now, merger: m.merger, site: site?.site ?? null, ledger, checks, proposals };
  const counts = countsOf(sample, m.merges, undefined, statusPartsOn());
  // (the site's own landings are counted from the queue's record each time, so a missed sample leaves no hole)
  // GROUP BY omits empty hours. Exclude the partial hour at the cutoff by time, never by position.
  const cutoff = hourOf(now - CHART_HOURS * 3_600_000);
  for (const h of site?.hours ?? []) {
    const bucket = `h:${h.h}`;
    if (bucket > cutoff) counts.push({ bucket, k: "site", n: h.n, set: true });
  }
  await db.batch([
    ...counts.map((c) => db.prepare(`INSERT INTO ops_counts (bucket, k, n) VALUES (?1, ?2, ?3) ON CONFLICT (bucket, k) DO UPDATE SET n = ${c.set ? "" : "ops_counts.n + "}excluded.n`).bind(c.bucket, c.k, c.n)),
    putState(db, "latest", JSON.stringify(sample)),
    putState(db, "merges", JSON.stringify(m.last)),
    db.prepare("DELETE FROM ops_counts WHERE (bucket >= 'h:' AND bucket < ?1) OR (bucket >= 'd:' AND bucket < ?2)")
      .bind(hourOf(now - KEEP_HOURS * 3_600_000), dayOf(now - KEEP_DAYS * 86_400_000)),
  ]);
  await sendAlerts(db, sample);
  return sample;
}

/** Posts to the Discord webhook in the Worker secret OPS_ALERT_WEBHOOK; without it nothing is sent. An alert that could
 *  not be posted is tried again at the next sample. */
async function sendAlerts(db: D1Like, s: Sample): Promise<void> {
  const hook = bindings().OPS_ALERT_WEBHOOK;
  if (typeof hook !== "string" || !hook.startsWith("https://")) return;
  for (const c of assess(s).flatMap((g) => g.items)) {
    if (!(ALERTED as readonly string[]).includes(c.key)) continue;
    const open = Number((await getState(db, `alert:${c.key}`)) || 0) || null;
    const last = c.key === "site" ? s.site?.lastLandedAt : s.merger?.lastMergeAt;
    // (the clock now, not the sample's start: a file that landed while the sample was read is still a landing)
    const a = alertFor(c, open, Math.max(s.at, Date.now()), SITE, last ?? null);
    if (!a) continue;
    // (the address is a secret: a failure is logged without it)
    const sent = await fetch(hook, { method: "POST", headers: { "Content-Type": "application/json" }, signal: AbortSignal.timeout(10_000),
      body: JSON.stringify({ content: a.text, allowed_mentions: { parse: [] } }) }).then((r) => r.ok, () => false);
    if (sent) await putState(db, `alert:${c.key}`, String(a.open ?? 0)).run(); else console.error({ event: "ops_alert_not_sent", component: c.key });
  }
}

async function latest(db: D1Like): Promise<Sample | null> {
  try { return JSON.parse((await getState(db, "latest")) ?? "null") as Sample | null; } catch { return null; }
}

export type Hour = { at: number; pr: number | null; site: number | null; waitPr: number | null; waitSite: number | null; prStopped: boolean; doneSite?: number | null };
/** `stops`: the hours a sample saw a part stopped, with how many samples did. */
export type OpsView = { sample: Sample | null; hours: Hour[]; days: Record<string, Day[]>; stops?: { key: string; at: number; n: number }[] };
/** What the two pages show: the last sample, 48 hours and 30 days. Read at most once a minute per data centre. */
export function opsView(): Promise<OpsView> {
  const none: OpsView = { sample: null, hours: [], days: {} };
  if (String(bindings().OPS_SAMPLES ?? "").trim() !== "1") return Promise.resolve(none);
  return cachedJSON("ops-view:v2", 60, async () => {
    const db = bindings().SUBMISSIONS, now = Date.now();
    if (!db) return none;
    const start = Math.floor(now / 3_600_000) * 3_600_000 - (CHART_HOURS - 1) * 3_600_000;
    // Both questions at once: one after the other, each waited for the way to the database and back.
    const counted = db.prepare("SELECT bucket, k, n FROM ops_counts WHERE (bucket >= ?1 AND bucket < 'h;') OR (bucket >= ?2 AND bucket < 'd;')")
      .bind(hourOf(start), dayOf(now - (BAR_DAYS - 1) * 86_400_000)).all<{ bucket: string; k: string; n: number }>();
    counted.catch(() => undefined); // (without a sample its failure says nothing; with one it is met below)
    const sample = await latest(db);
    if (!sample) return none;
    const { results } = await counted;
    const at = new Map(results.map((r) => [`${r.bucket} ${r.k}`, Number(r.n)]));
    const hours = Array.from({ length: CHART_HOURS }, (_, i) => {
      const t = start + i * 3_600_000, h = hourOf(t), get = (k: string) => at.get(`${h} ${k}`) ?? null;
      const waitPr = get("wait_pr"), waitSite = get("wait_site");
      // (an hour the collector saw with no merge is 0; an hour before it ran is not known)
      const siteSeen = sample.site && t <= sample.at && h > hourOf(sample.at - CHART_HOURS * 3_600_000);
      return { at: t, pr: get("pr") ?? (waitPr === null ? null : 0), site: get("site") ?? (!siteSeen && waitSite === null ? null : 0), waitPr, waitSite, prStopped: (get("down:merger") ?? 0) > 0, doneSite: get("done_site") };
    });
    const days: Record<string, Day[]> = {};
    for (const key of ALERTED) {
      days[key] = Array.from({ length: BAR_DAYS }, (_, i) => {
        const d = dayOf(now - (BAR_DAYS - 1 - i) * 86_400_000);
        return { day: d.slice(2), seen: at.get(`${d} seen:${key}`) ?? 0, down: at.get(`${d} down:${key}`) ?? 0 };
      });
    }
    const stops = results.filter((r) => r.bucket.startsWith("h:") && r.k.startsWith("down:"))
      .map((r) => ({ key: r.k.slice(5), at: Date.parse(`${r.bucket.slice(2)}:00:00Z`), n: Number(r.n) }));
    return { sample, hours, days, stops };
  });
}
