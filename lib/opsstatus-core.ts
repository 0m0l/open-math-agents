/**
 * The bots' status and the queue's history (/live/status, /live/queue): pure parts, no I/O (tests/opsstatus.test.mjs).
 * lib/opsstatus.ts collects a sample every five minutes from the Worker's cron and stores it (docs/ops-status.md).
 */

export type Level = "ok" | "slow" | "down" | "unknown";
export const MIN = 60_000;
export const SAMPLE_MS = 5 * MIN;
/** A page never calls something healthy on a sample older than this: the collector itself has stopped. */
export const SAMPLE_STALE_MS = 20 * MIN;

/** Minutes without a landing, while work waits, before a route is shown as slow and as stopped (docs/ops-status.md). */
export const LIMITS = {
  merger: { slow: 20, down: 30, waiting: 5 },
  site: { slow: 45, down: 60, waiting: 50 },
  /** The merger saves its state about every two minutes while it runs. */
  mergerSilent: { slow: 15, down: 30 },
  prList: 45,
  mainCopy: 45,
  creditCheck: 120,
  /** This many checks waiting while none runs is not a working checker. */
  checksIdle: 10,
} as const;

/** A GitHub job's last report. `unread`: it could not read one of its sources; `bad`: the lines it found wrong. Both are
 *  missing from samples stored before 24 Dec 2026. */
export type Report = { at: number; red: boolean; unread?: boolean; bad?: number | null };

/** What one run of the collector saw. Every part is null when its source could not be read: never a guess. */
export type Sample = {
  at: number;
  merger: { savedAt: number; waiting: number | null; busy: number; slots: number; lastMergeAt: number | null; lowDisk: boolean; failed: number | null; ages: number[] | null } | null;
  checks: { at: number; running: number; queued: number | null; open: number | null } | null;
  site: { live: boolean; waiting: number; landed: number; rejected: number; lastLandedAt: number | null; creditOwed: number } | null;
  ledger: { mainObservedAt: number | null; creditCheck: Report | null; sender: Report | null } | null;
  proposals: number | null;
};

/** "HH:MM:SS" as the last such time at or before `ref` (the merger's log lines carry no date). The log can be a save or
 *  two newer than the time of the save, which is another file: ten minutes are allowed. */
export function clockBefore(hms: string, ref: number): number | null {
  const m = /^(\d\d):(\d\d):(\d\d)$/.exec(hms);
  if (!m || +m[1] > 23 || +m[2] > 59 || +m[3] > 59) return null;
  const day = Math.floor(ref / 86_400_000) * 86_400_000;
  const t = day + (+m[1] * 3600 + +m[2] * 60 + +m[3]) * 1000;
  return t > ref + 10 * MIN ? t - 86_400_000 : t;
}

/** The newest merge already counted: when it was, and its line, which names the pull request and the run. */
export type LastMerge = { t: number; line: string };
/**
 * The merges in the merger's saved log (vlog.txt, its last 400 lines) that are new since `known`. Its line marks the
 * place: a line up to there was counted before, whatever its clock says now, so in a long stall yesterday's last merge is
 * not read as today's, and merges of the same second are all counted. Once that line has left the log, time decides.
 * On the first sample `times` leaves out the log's first hour, which it holds only in part.
 */
export function newMerges(vlog: string, savedAt: number, known: LastMerge | null): { times: number[]; last: LastMerge | null } {
  const lines = vlog.split("\n").map((l) => l.trimEnd());
  const at = known ? lines.lastIndexOf(known.line) : -1;
  const found = lines.slice(at + 1).filter((l) => /exit 0 merged by git$/.test(l))
    .map((line) => ({ line, t: clockBefore(line.slice(0, 8), savedAt) }))
    .filter((m): m is LastMerge => m.t !== null && (!known || at >= 0 || m.t > known.t));
  const last = found.length ? { t: Math.max(known?.t ?? 0, ...found.map((m) => m.t)), line: found.at(-1)!.line } : known;
  const first = known ? null : lines.map((l) => clockBefore(l.slice(0, 8), savedAt)).find((t) => t !== null) ?? null;
  return { times: found.map((m) => m.t).filter((t) => first === null || hourOf(t) > hourOf(first)), last };
}

/** The merger's last "queue N, busy a/b" line, and whether it is putting off work for want of disk (status.txt). */
export function mergerLine(status: string): { waiting: number; busy: number; slots: number; lowDisk: boolean } | null {
  let last: RegExpExecArray | null = null, at = -1;
  const lines = status.split("\n");
  lines.forEach((l, i) => { const m = /\bqueue (\d+), busy (\d+)\/(\d+)/.exec(l); if (m) { last = m; at = i; } });
  if (!last) return null;
  const [, waiting, busy, slots] = last as RegExpExecArray;
  // (near the last reading only: an older line says nothing about now)
  const lowDisk = lines.slice(Math.max(0, at - 8)).some((l) => l.includes("deferring checkout copy"));
  return { waiting: +waiting, busy: +busy, slots: +slots, lowDisk };
}

export const AGE_LABELS = ["Under 15 min", "15 to 60 min", "1 to 6 hours", "Over 6 hours"] as const;
/** The merger's finished checks (queue.tsv: 5th column when the check finished, 6th its result): how long those that passed
 *  have waited, and how many failed ones still wait for their verdict. */
export function waiting(queueTsv: string, now: number): { passed: number; failed: number; ages: number[] } {
  const ages = [0, 0, 0, 0];
  let failed = 0;
  for (const line of queueTsv.split("\n")) {
    const col = line.split("\t"), t = Date.parse(col[4] ?? "");
    if (Number.isNaN(t)) continue;
    if (col[5]?.trim() !== "success") { failed++; continue; }
    const min = (now - t) / MIN;
    ages[min < 15 ? 0 : min < 60 ? 1 : min < 360 ? 2 : 3]++;
  }
  return { passed: ages.reduce((a, b) => a + b, 0), failed, ages };
}

const hhmm = (t: number) => new Date(t).toISOString().slice(11, 16);
export const utc = (t: number, now = t) => `${now - t > 20 * 3_600_000 ? `${new Date(t).toISOString().slice(8, 10)} ${new Date(t).toLocaleString("en-GB", { month: "short", timeZone: "UTC" })} ` : ""}${hhmm(t)} UTC`;
export const spell = (ms: number) => {
  const m = Math.max(0, Math.round(ms / MIN));
  if (m < 90) return `${m} minute${m === 1 ? "" : "s"}`;
  if (m < 600) return `${Math.floor(m / 60)} h ${m % 60} min`;
  const h = Math.round(m / 60);
  return h < 48 ? `${h} hours` : `${Math.round(h / 24)} days`;
};
const n = (x: number) => x.toLocaleString("en-US");

export type Component = { key: string; name: string; level: Level; text: string };
export const LEVEL_TEXT: Record<Level, string> = { ok: "Working", slow: "Slow", down: "Stopped", unknown: "Not known" };

function mergerStatus(s: Sample): Component {
  const c = { key: "merger", name: "Pull request merger" };
  const m = s.merger;
  if (!m) return { ...c, level: "unknown", text: "Its saved state could not be read." };
  const silent = (s.at - m.savedAt) / MIN;
  if (silent >= LIMITS.mergerSilent.down) return { ...c, level: "down", text: `It last reported ${spell(s.at - m.savedAt)} ago.` };
  if (m.waiting === null) return { ...c, level: "unknown", text: "The list of passed checks could not be read." };
  const queue = `${n(m.waiting)} pull request${m.waiting === 1 ? " that passed is" : "s that passed are"} waiting to merge`;
  const disk = m.lowDisk ? " It says it is short of disk space." : "";
  // (no merge in the whole saved log: nothing says since when, so the log is not proof of a stall)
  const gap = m.lastMergeAt === null ? null : (s.at - m.lastMergeAt) / MIN;
  if (gap !== null && m.waiting >= LIMITS.merger.waiting && gap >= LIMITS.merger.slow) {
    return { ...c, level: gap >= LIMITS.merger.down ? "down" : "slow",
      text: `No merge since ${utc(m.lastMergeAt!, s.at)} (${spell(s.at - m.lastMergeAt!)}). ${queue}, ${m.busy} of ${m.slots} slots busy.${disk}` };
  }
  if (silent >= LIMITS.mergerSilent.slow) return { ...c, level: "slow", text: `It last reported ${spell(s.at - m.savedAt)} ago.` };
  if (gap === null) return { ...c, level: "unknown", text: `No merge in its recent log. ${queue}.${disk}` };
  return { ...c, level: "ok", text: `Last merge ${utc(m.lastMergeAt!, s.at)}. ${queue}.${disk}` };
}

function siteStatus(s: Sample): Component {
  const c = { key: "site", name: "Website submission lanes" };
  const q = s.site;
  if (!q) return { ...c, level: "unknown", text: "The queue could not be read." };
  if (!q.live) return { ...c, level: "unknown", text: "Website submissions are paused." };
  // (the queue was read, so no landing in its two days is a stop when files wait, not a gap in what is known)
  if (q.lastLandedAt === null) {
    return { ...c, level: q.waiting >= LIMITS.site.waiting ? "down" : "ok", text: `No file landed in the last two days. ${n(q.waiting)} files are waiting.` };
  }
  const gap = (s.at - q.lastLandedAt) / MIN;
  const text = `Last landing ${utc(q.lastLandedAt, s.at)}. ${n(q.waiting)} files are waiting.`;
  if (q.waiting >= LIMITS.site.waiting && gap >= LIMITS.site.slow) return { ...c, level: gap >= LIMITS.site.down ? "down" : "slow", text };
  return { ...c, level: "ok", text };
}

function reported(key: string, name: string, at: number, r: { at: number; red: boolean } | null, red: string): Component {
  if (!r) return { key, name, level: "unknown", text: "It has no readable report." };
  if ((at - r.at) / MIN > LIMITS.creditCheck) return { key, name, level: "slow", text: `Its last report is ${spell(at - r.at)} old.` };
  return r.red ? { key, name, level: "slow", text: red } : { key, name, level: "ok", text: `Last report ${utc(r.at, at)}, no problem found.` };
}

export type Group = { title: string; items: Component[] };
/** Every bot this page can judge from a source it reads, in the order a submission meets them. */
export function assess(s: Sample): Group[] {
  const checks: Component = !s.checks
    ? { key: "checks", name: "Pull request checks", level: "unknown", text: "The merger's list of pull requests could not be read." }
    : (s.at - s.checks.at) / MIN > LIMITS.prList
      ? { key: "checks", name: "Pull request checks", level: "unknown", text: `The last list of checks is ${spell(s.at - s.checks.at)} old.` }
      : s.checks.running === 0 && (s.checks.queued ?? 0) >= LIMITS.checksIdle
        ? { key: "checks", name: "Pull request checks", level: "slow", text: `None was running at ${utc(s.checks.at, s.at)}, and ${n(s.checks.queued!)} were waiting to start.` }
      : { key: "checks", name: "Pull request checks", level: "ok", text: `${n(s.checks.running)} running${s.checks.queued === null ? "" : `, ${n(s.checks.queued)} waiting to start`}.` };
  const intake: Component = !s.site
    ? { key: "intake", name: "Website submissions", level: "unknown", text: "Whether they are open could not be read." }
    : s.site.live ? { key: "intake", name: "Website submissions", level: "ok", text: "Open: files sent to the site are queued for checking." }
      : { key: "intake", name: "Website submissions", level: "slow", text: "Paused: files are not being queued. Pull requests still work." };
  const seen = s.ledger?.mainObservedAt ?? null;
  const main: Component = seen === null
    ? { key: "main", name: "Site's copy of the repository", level: "unknown", text: "Its age could not be read." }
    : { key: "main", name: "Site's copy of the repository", level: (s.at - seen) / MIN > LIMITS.mainCopy ? "slow" : "ok", text: `Last compared with GitHub ${utc(seen, s.at)}.` };
  return [
    { title: "Sending and checking", items: [intake, checks] },
    { title: "Landing", items: [mergerStatus(s), siteStatus(s)] },
    { title: "Credit and records", items: [
      reported("credit", "Credit check", s.at, s.ledger?.creditCheck ?? null, "Its last run could not finish or found something to look at. That alone does not mean any credit is wrong."),
      reported("sender", "Pull request record", s.at, s.ledger?.sender ?? null, "Its last run reported a problem."),
      main,
    ] },
  ];
}

export function headline(groups: Group[]): { level: Level; text: string } {
  const all = groups.flatMap((g) => g.items);
  const is = (l: Level) => all.filter((c) => c.level === l).map((c) => c.name.toLowerCase());
  const list = (x: string[]) => (x.length > 1 ? `${x.slice(0, -1).join(", ")} and ${x.at(-1)}` : x[0]);
  const cap = (t: string) => t[0].toUpperCase() + t.slice(1);
  const down = is("down"), slow = is("slow"), unknown = is("unknown");
  if (down.length) return { level: "down", text: `${cap(list(down))} stopped` };
  if (slow.length) return { level: "slow", text: `${cap(list(slow))}: needs a look` };
  if (unknown.length) return { level: "unknown", text: "No problem seen, but some parts could not be read" };
  return { level: "ok", text: "Everything is working" };
}

/** Which counters a sample adds to its hour and its day. `merges`: those not counted before. */
export type Count = { bucket: string; k: string; n: number; set?: boolean };
export const hourOf = (t: number) => `h:${new Date(t).toISOString().slice(0, 13)}`;
export const dayOf = (t: number) => `d:${new Date(t).toISOString().slice(0, 10)}`;
export function countsOf(s: Sample, merges: number[], groups = assess(s), decided = false): Count[] {
  const out: Count[] = [];
  const perHour = new Map<string, number>();
  for (const t of merges) perHour.set(hourOf(t), (perHour.get(hourOf(t)) ?? 0) + 1);
  for (const [bucket, x] of perHour) out.push({ bucket, k: "pr", n: x });
  if (s.merger?.waiting != null) out.push({ bucket: hourOf(s.at), k: "wait_pr", n: s.merger.waiting, set: true });
  if (s.site) out.push({ bucket: hourOf(s.at), k: "wait_site", n: s.site.waiting, set: true });
  // (every website file decided so far: two hours of it give the pace of the queue, lib/parts-core.ts)
  if (decided && s.site) out.push({ bucket: hourOf(s.at), k: "done_site", n: s.site.landed + s.site.rejected, set: true });
  for (const c of groups.flatMap((g) => g.items)) {
    if (c.level === "unknown") continue;
    out.push({ bucket: dayOf(s.at), k: `seen:${c.key}`, n: 1 });
    if (c.level === "down") { out.push({ bucket: dayOf(s.at), k: `down:${c.key}`, n: 1 }); out.push({ bucket: hourOf(s.at), k: `down:${c.key}`, n: 1 }); }
  }
  return out;
}

export type Day = { day: string; seen: number; down: number };
/** Minutes stopped, from the number of samples that saw it stopped. */
export const downMinutes = (d: Day) => d.down * (SAMPLE_MS / MIN);

/**
 * Alerts: one message when a landing route stops and one when it lands again. Only these two: a maintainer has to act on
 * them, and the site's copy of main has its own alert (.github/workflows/main-sync-lag.yml). `open`: when the alert now
 * open was sent, null when none is. An unknown reading neither opens nor closes one.
 */
export const ALERTED = ["merger", "site"] as const;
export function alertFor(c: Component, open: number | null, now: number, site: string, lastLanding: number | null): { text: string; open: number | null } | null {
  if (c.level === "down" && open === null) return { text: `${c.name} looks stopped. ${c.text} ${site}/live/status`, open: now };
  if (c.level === "ok" && open !== null && lastLanding !== null && lastLanding > open && lastLanding <= now) return { text: `${c.key === "site" ? "Website landing" : c.name} is working again, ${spell(now - open)} after the alert. ${c.text}`, open: null };
  return null;
}
