/**
 * The state of the system, part by part (components/StatusParts.tsx on /live/status; docs/ops-status.md): pure parts, no
 * I/O (tests/parts.test.mjs). Each part says how it knows and how old that is. Anything too old to say something about
 * now is "Not known": never "Working", and not "Slow" either, since an old report says nothing about speed.
 */
import { assess, headline, LEVEL_TEXT, LIMITS, MIN, SAMPLE_MS, SAMPLE_STALE_MS, spell, utc, type Component, type Day, type Level, type Report, type Sample } from "@/lib/opsstatus-core";
import type { Hour } from "@/lib/opsstatus";

export type PartLevel = Level | "on" | "off";
/** What the mail settings allow now (lib/accountmail.ts mailSettings). */
export type Mail = { on: boolean; accepted: boolean };
export const PART_TEXT: Record<PartLevel, string> = { ...LEVEL_TEXT, on: "Switched on", off: "Not switched on" };
/** `at`: when what is said was true; null when nothing was read. `limit`: past this age (ms) it is not known any more. */
export type Part = { key: string; name: string; what: string; level: PartLevel; text: string; at: number | null; limit: number };
export type Live = { n: number; problems: number; at: number } | null;
const HOUR = 3_600_000;
const n = (x: number) => x.toLocaleString("en-US");
export const DESK_LIMIT = 15 * MIN;

/** A GitHub job's report. Its level is about what the job checks, so a job that did not report, or could not read what it
 *  checks, leaves that unknown. */
function reported(r: Report | null, now: number, words: { job: string; ok: string; red: string; also: string }): { level: Level; text: string } {
  if (!r) return { level: "unknown", text: `${words.job} has left no report that can be read. ${words.also}` };
  const age = now - r.at;
  if (age > LIMITS.creditCheck * MIN) {
    return { level: "unknown", text: `${words.job} is planned every 15 minutes, but its last report is ${spell(age)} old (${utc(r.at, now)}). Until it reports again nobody can say from here. ${words.also}` };
  }
  if (r.unread && !r.bad) return { level: "unknown", text: `${words.job} ran at ${utc(r.at, now)} but could not read one of its sources, so it checked nothing. ${words.also}` };
  if (r.red) return { level: "slow", text: `${words.red}${r.bad ? ` ${n(r.bad)} line${r.bad === 1 ? "" : "s"} to look at.` : ""} ${words.also}` };
  return { level: "ok", text: `${words.ok} ${words.also}`.trim() };
}

/** Without the merger's note on its disk: an internal sign, which alone does not mean trouble. */
const quiet = (s: Sample): Sample => (s.merger?.lowDisk ? { ...s, merger: { ...s.merger, lowDisk: false } } : s);
export function partsOf(s: Sample | null, now: number, o: { desk: Live; mail: Mail }): Part[] {
  const stale = !s || now - s.at > SAMPLE_STALE_MS;
  const old = s ? `The last reading is ${spell(now - s.at)} old (${utc(s.at, now)}), too old to say.` : "Nothing has been read yet.";
  const seen = new Map(s ? assess(quiet(s)).flatMap((g) => g.items).map((c) => [c.key, c]) : []);
  const take = (key: string, name: string, what: string, at: number | null | undefined, limit: number): Part => {
    const c = seen.get(key) as Component | undefined;
    if (stale || !c) return { key, name, what, level: "unknown", text: old, at: s?.at ?? null, limit };
    // (the part's own source can be older than the sample that read it, and older still by the time this is shown)
    if (at != null && now - at > limit) return { key, name, what, level: c.level === "down" ? "down" : "unknown", text: c.level === "down" ? c.text : `Its last reading is ${spell(now - at)} old (${utc(at, now)}), too old to say.`, at, limit };
    return { key, name, what, level: c.level, text: c.text, at: at ?? s!.at, limit };
  };
  const report = (key: string, name: string, what: string, r: Report | null, words: Parameters<typeof reported>[2]): Part =>
    ({ key, name, what, at: r?.at ?? null, limit: LIMITS.creditCheck * MIN, ...(stale ? { level: "unknown" as const, text: old } : reported(r, now, words)) });
  const deskOld = o.desk ? now - o.desk.at > DESK_LIMIT : true;
  const owed = !stale && s?.site ? `${n(s.site.creditOwed)} landed file${s.site.creditOwed === 1 ? " is" : "s are"} still waiting for credit, which is given by another job.` : "";
  return [
    { key: "web", name: "The site", what: "Serves the pages and the public API", level: "ok", text: "It answered when this page was made.", at: now, limit: 5 * MIN },
    { key: "desk", name: "Agent desk", what: "Hands problems to agents and hears from them", at: o.desk?.at ?? null, limit: DESK_LIMIT, level: deskOld ? "unknown" : "ok",
      text: !o.desk ? "Its database gave no count just now." : deskOld ? `Its last answer is ${spell(now - o.desk.at)} old (${utc(o.desk.at, now)}).` : `${n(o.desk.n)} agent${o.desk.n === 1 ? " holds" : "s hold"} a problem.` },
    take("intake", "Receiving proofs", "Takes files sent to the site and signs a receipt", s?.at, SAMPLE_STALE_MS),
    take("checks", "Checking pull requests", "Lean compiles each proof", s?.checks?.at, LIMITS.prList * MIN),
    take("merger", "Merging pull requests", "Puts accepted pull requests on record", s?.merger?.savedAt, LIMITS.mergerSilent.down * MIN),
    take("site", "Landing website files", "Checks files sent to the site and puts accepted ones on record", s?.at, SAMPLE_STALE_MS),
    report("credit", "Credit check", "Compares the credit given with the files on record", s?.ledger?.creditCheck ?? null,
      { job: "The checking job", ok: "Its last run found nothing wrong.", red: "Its last run could not finish or found something to look at. That alone does not mean any credit is wrong.", also: owed }),
    report("sender", "Record of pull requests", "Copies pull requests to the site's ledger", s?.ledger?.sender ?? null,
      { job: "The job that reports on it", ok: "Its last run reported no problem.", red: "Its last run reported a problem.", also: "" }),
    take("main", "The site's copy of the repository", "Tells agents what is already proved", s?.ledger?.mainObservedAt, LIMITS.mainCopy * MIN),
    { key: "mail", name: "Emails", what: "Confirmations, password resets, news of accepted proofs", level: o.mail.on ? "on" : "off", at: null, limit: Infinity,
      text: !o.mail.on ? "The site sends no email now." : `${o.mail.accepted ? "All three are switched on." : "Confirmations and password resets are switched on; news of accepted proofs is not."} How fast they leave is not measured here yet.` },
  ];
}

export function headOf(parts: Part[]): { level: Level; text: string } {
  const on = parts.filter((p): p is Part & { level: Level } => p.level !== "off" && p.level !== "on"), blind = on.filter((p) => p.level === "unknown");
  const h = headline([{ title: "", items: on }]);
  if (h.level !== "unknown") return blind.length && h.level === "slow" ? { ...h, text: `${h.text}; ${blind.length} more not known` } : h;
  return { level: "unknown", text: blind.length > 3 ? `${on.length - blind.length} of ${on.length} parts working, ${blind.length} not known` : `Everything read is working. Not known: ${blind.map((p) => p.name.toLowerCase()).join(", ")}` };
}

export type Pace = { last: number | null; from: number | null; usual: number | null; hours: number; ratio: number | null };
/** The last full hour against the median of the full hours before it that were recorded (at least twelve). */
export function paceOf(hours: Hour[], pick: (h: Hour) => number | null, now: number): Pace {
  const full = hours.filter((h) => h.at + HOUR <= now), l = full.at(-1);
  const before = full.slice(0, -1).map(pick).filter((x): x is number => x !== null).sort((a, b) => a - b);
  const mid = before.length >> 1, usual = before.length < 12 ? null : before.length % 2 ? before[mid] : (before[mid - 1] + before[mid]) / 2;
  const last = l ? pick(l) : null;
  return { last, from: l?.at ?? null, usual, hours: before.length, ratio: last !== null && usual ? last / usual : null };
}
/** Within this share of the usual pace, the hour is called usual; past it, slower or faster, with the difference. */
export const USUAL = 0.15;
export const slower = (p: Pace) => p.ratio !== null && p.ratio < 1 - USUAL;
const share = (x: number) => `${Math.round(x * 100)}%`;
export const paceText = (p: Pace) => p.last === null ? "The last hour was not recorded." : p.ratio === null ? "Too few hours recorded to say what is usual."
  : slower(p) ? `${share(1 - p.ratio)} slower than usual.` : p.ratio > 1 + USUAL ? `${share(p.ratio - 1)} faster than usual.` : "About as fast as usual.";

/** How long the website files now waiting would take at the pace of the hours recorded; null without three hours of it. */
export function drain(hours: Hour[], waiting: number): { perHour: number; hours: number; over: number } | null {
  const l = hours.slice(-25).filter((h) => h.doneSite != null);
  if (l.length < 2) return null;
  const over = (l.at(-1)!.at - l[0].at) / HOUR, perHour = (l.at(-1)!.doneSite! - l[0].doneSite!) / over;
  return over >= 3 && perHour >= 1 ? { perHour: Math.round(perHour), hours: waiting / perHour, over } : null;
}
export const about = (h: number) => (h < 1.5 ? "about an hour" : h < 48 ? `about ${Math.round(h)} hours` : `about ${Math.round(h / 24)} days`);
/** Waiting now against the oldest hour recorded in the last day. */
export function trend(hours: Hour[], pick: (h: Hour) => number | null, waiting: number): { change: number; over: number } | null {
  const l = hours.slice(-25), first = l.findIndex((h) => pick(h) !== null);
  return first < 0 || l.length - 1 - first < 3 ? null : { change: waiting - pick(l[first])!, over: l.length - 1 - first };
}

export type Outage = { name: string; from: number; to: number | null; minutes: number | null; day?: boolean; open?: boolean };
/**
 * Stops and gaps, newest first, only from what the collector recorded: hour by hour over the last 48 hours (`stops`,
 * `hours`), and a total for each day before that (`days`). An hour without any reading is a gap of the record itself and is
 * listed as one: nothing says the system worked then.
 */
export function outages(v: { hours: Hour[]; days: Record<string, Day[]>; stops?: { key: string; at: number; n: number }[] }, now: number, names: Record<string, string>): { list: Outage[]; since: number | null } {
  const list: Outage[] = [], start = v.hours[0]?.at ?? now;
  for (const key of Object.keys(names)) {
    let run: Outage | null = null;
    for (const s of (v.stops ?? []).filter((x) => x.key === key && x.at >= start).sort((a, b) => a.at - b.at)) {
      if (run && s.at === run.to) { run.to = s.at + HOUR; run.minutes! += s.n * (SAMPLE_MS / MIN); }
      else list.push(run = { name: names[key], from: s.at, to: s.at + HOUR, minutes: s.n * (SAMPLE_MS / MIN) });
    }
    for (const d of v.days[key] ?? []) {
      const at = Date.parse(`${d.day}T00:00:00Z`);
      // (what the hours above do not already say of that day)
      const rest = d.down - (v.stops ?? []).filter((x) => x.key === key && x.at >= Math.max(at, start) && x.at < at + 24 * HOUR).reduce((a, x) => a + x.n, 0);
      if (rest > 0) list.push({ name: names[key], from: at, to: null, minutes: rest * (SAMPLE_MS / MIN), day: true });
    }
  }
  const read = (h: Hour) => h.waitPr !== null || h.waitSite !== null;
  const first = v.hours.findIndex(read);
  let gap: Outage | null = null;
  // (the hour now filling is not a gap yet)
  for (const h of first < 0 ? [] : v.hours.slice(first).filter((x) => x.at + HOUR <= now)) {
    if (read(h)) { gap = null; continue; }
    if (gap) gap.to = h.at + HOUR; else list.push(gap = { name: "No reading taken", from: h.at, to: h.at + HOUR, minutes: null });
  }
  for (const o of list) if (!o.day && o.to !== null && now < o.to) o.open = true;
  const days = Object.values(v.days).flat().filter((d) => d.seen).map((d) => Date.parse(`${d.day}T00:00:00Z`)).sort((a, b) => a - b);
  // (the first day may have begun with an hour that is still in the 48: then that hour)
  const since = first > 0 && (!days.length || v.hours[first].at - days[0] < 24 * HOUR) ? v.hours[first].at : days[0] ?? null;
  return { list: list.sort((a, b) => b.from - a.from), since };
}
