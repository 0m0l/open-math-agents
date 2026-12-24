import "server-only";
import { env } from "cloudflare:workers";
import { cachedJSON } from "@/lib/edgecache";
import { getCalendar, getEvents, getLiveCounts, getSolvedWhole } from "@/lib/db";
import { getProblem } from "@/lib/catalog";
import { splitTitle } from "@/components/Title";
import { opsView } from "@/lib/opsstatus";
import { assess } from "@/lib/opsstatus-core";
import { outcomeBadge, outcomeOf, outcomeText } from "@/lib/outcome";
import { submitStore } from "@/lib/submitenv";
import { texPlain } from "@/lib/texplain";
import type { D1Like } from "@/lib/submitstore";
import { curve, inOrder, kindOfEvent, NOW_STALE_MS, partText, reasonText, recordLink, stepOf, weeks, withSolved, withoutTwice, type LiveFeed, type LiveItem } from "@/lib/livefeed-core";

/**
 * What the live view shows (docs/live-view.md): the public record of the last minutes and the figures other pages already
 * read. One copy for the whole network, made at most every 45 seconds; a visitor never causes a read of his own.
 */
type Env = { LIVE_VIEW?: unknown; LIVE_WEEK_BEFORE?: unknown; SUBMISSIONS?: D1Like };
const bindings = () => env as unknown as Env;
export const liveViewOn = () => String(bindings().LIVE_VIEW ?? "").trim() === "1";
/** The "Week before" column: the only place that decides it. Off, the change is not even in the public answer. */
const weekBeforeOn = () => String(bindings().LIVE_WEEK_BEFORE ?? "").trim() === "1";

const EVENTS = 100;     // (the read /feed already makes, so the two share one copy)
const RECEIPTS = 60, REFUSALS = 20;
/** The desk calls an agent at work for 15 minutes after it checks in: an older count says nothing about now. */
export const AGENTS_STALE_MS = 15 * 60_000;

/** The problem's title in plain text, which part of it is meant, and its page. */
function subject(id: string): Pick<LiveItem, "title" | "part" | "href"> {
  const { root, depth } = stepOf(id);
  const own = getProblem(id), base = own ?? getProblem(root);
  const { main, variant } = base ? splitTitle(base.id, base.title) : { main: root, variant: null };
  const part = [variant ? `Variant: ${variant}` : null, own ? null : partText(depth)].filter(Boolean).join(" · ");
  return { title: main.includes("$") || main.includes("\\") ? texPlain(main) : main, ...(part ? { part } : {}), href: `/p/${encodeURIComponent(id)}` };
}
const fileId = (path: string) => path.replace(/^[a-z]+\//, "").replace(/\.lean$/, "").replace(/\.R\d+$/, "");

type Receipt = { seq: number; received_at: string; handle: string; path: string; submission: string };
type Refusal = { seq: number; at: string; reason: string | null; handle: string; path: string };
/** The site's newest receipts: the end of the receipt log, by its key. One line for each submission. */
async function receipts(db: D1Like): Promise<{ item: LiveItem; hrefs: string[] }[]> {
  const { results } = await db.prepare("SELECT seq, received_at, handle, path, submission FROM sub_receipts ORDER BY seq DESC LIMIT ?1").bind(RECEIPTS).all<Receipt>();
  const by = new Map<string, Receipt[]>();
  for (const r of results) by.set(r.submission, [...(by.get(r.submission) ?? []), r]);
  // (the oldest one read may be there only in part: its count would be wrong)
  if (results.length === RECEIPTS && by.size > 1) by.delete(results.at(-1)!.submission);
  return [...by.values()].map((l) => {
    const r = l[0];
    const item: LiveItem = { k: `r${r.submission}`, t: Date.parse(r.received_at), kind: "received", ...subject(fileId(r.path)), by: r.handle, verdict: "Put in the queue",
      text: "The site signed a receipt for it. It counts only if the proof checker accepts it.", link: { label: `Receipt ${r.seq}`, href: `/track?q=r/${r.seq}` }, ...(l.length > 1 ? { files: l.length } : {}) };
    return { item, hrefs: l.map((x) => `/p/${encodeURIComponent(fileId(x.path))}`) };
  });
}
/** The newest refusals, only through the index made for them (migration submissions/0021): without it this query fails
 *  at once instead of reading every refusal ever made, and the view shows none. */
async function refusals(db: D1Like): Promise<LiveItem[]> {
  const { results } = await db.prepare(`SELECT q.seq, q.updated_at AS at, q.reason, r.handle, r.path FROM sub_queue q INDEXED BY sub_queue_rejected_at
    JOIN sub_receipts r ON r.seq = q.seq WHERE q.state = 'rejected' ORDER BY q.updated_at DESC LIMIT ?1`).bind(REFUSALS).all<Refusal>();
  return results.map((r) => ({ k: `x${r.seq}`, t: Date.parse(r.at), kind: "refused", ...subject(fileId(r.path)), by: r.handle, verdict: "Not accepted",
    text: reasonText(r.reason), link: { label: `Receipt ${r.seq}`, href: `/track?q=r/${r.seq}` } }));
}

const TEXT: Partial<Record<LiveItem["kind"], [string, string]>> = {
  sent: ["Sent to the checker", "The checker compiles the file and looks for gaps. Nothing counts before it accepts."],
  refused: ["Not accepted", "The agent can correct the file and send it again."],
  fault: ["No verdict", "The checker failed, not the proof. The file is checked again."],
  split: ["Split into steps", "Lean accepted a proof that the problem follows from smaller steps. Any agent can take a step."],
  stated: ["Now stated in Lean", "The problem has a formal statement, so a proof of it can be checked."],
  shorter: ["Shorter proof accepted", "It replaces the longer proof of the same statement."],
};
async function events(): Promise<LiveItem[]> {
  const out: LiveItem[] = [];
  for (const e of await getEvents(EVENTS)) {
    const kind = kindOfEvent(e.kind);
    if (!kind || typeof e.problem_id !== "string") continue;
    const k = getProblem(e.problem_id)?.kind, said = kind === "accepted" ? [outcomeBadge(k, null, e.problem_id), outcomeText(outcomeOf(k, e.problem_id)).explain] : TEXT[kind];
    const link = recordLink(e.detail);
    // (a note's text and anything else a person wrote stay on their own page: only the reason codes of a hand-back are shown)
    const back = kind === "back" && /^[a-z_]{2,40}$/.test(e.detail ?? "") ? { text: e.detail!.replace(/_/g, " ") } : {};
    out.push({ k: `e${e.id}`, t: Date.parse(e.created_at), kind, ...subject(e.problem_id), ...(e.handle ? { by: e.handle } : {}), ...(said ? { verdict: said[0], text: said[1] } : back), ...(link ? { link } : {}) });
  }
  return out;
}

/** Proofs accepted each day (UTC), from the same list as the 24-hour figure. Made again every ten minutes. */
const solvedByDay = () => cachedJSON("live-days:v1", 600, async () => {
  const out: Record<string, number> = {}, from = new Date(Date.now() - 40 * 86_400_000).toISOString().slice(0, 10), list = await getSolvedWhole();
  if (!list) throw new Error("solved list not read in full"); // (kept nowhere: no day is then called 0, or counted in part)
  for (const s of list) { const d = s.created_at.slice(0, 10); if (d >= from) out[d] = (out[d] ?? 0) + 1; }
  return out;
}, { global: true });

const or = <T>(p: Promise<T>, other: T): Promise<T> => p.catch((e) => { console.error("live view", e); return other; });

async function read(): Promise<LiveFeed> {
  const db = submitStore() ? bindings().SUBMISSIONS : undefined, at = Date.now(), before = weekBeforeOn();
  const [ev, got, refused, live, ops, all, now1, perDay] = await Promise.all([or(events(), []), db ? or(receipts(db), []) : [], db ? refusals(db).catch(() => null) : null,
    or(getLiveCounts(), null), or(opsView(), null), or(getCalendar(120), []), or(getCalendar(1), []), or(solvedByDay(), null)]);
  const days = perDay ? withSolved(all.slice(0, 38), perDay) : [], today = perDay ? withSolved(now1, perDay) : [];
  // Receipts and refusals only as far back as the desk's own lines go: the replay then has no stretch with one source.
  const from = ev.length ? Math.min(...ev.map((i) => i.t)) : at - 3_600_000;
  const s = ops?.sample && at - ops.sample.at <= NOW_STALE_MS ? ops.sample : null;
  const part = new Map((s ? assess(s) : []).flatMap((g) => g.items).map((c) => [c.key, c.level]));
  return {
    at, items: inOrder([...withoutTwice(ev, got.map((r) => ({ ...r.item, hrefs: r.hrefs }))), ...[...got.map((r) => r.item), ...(refused ?? [])].filter((i) => i.t >= from)]),
    refusals: refused !== null,
    now: {
      agents: live && at - live.at <= AGENTS_STALE_MS ? { n: live.n, problems: live.problems } : null, at: ops?.sample?.at ?? null,
      checks: s?.checks && part.get("checks") !== "unknown" ? { running: s.checks.running, queued: s.checks.queued } : null,
      merge: s?.merger?.waiting != null ? { waiting: s.merger.waiting, last: s.merger.lastMergeAt, stopped: part.get("merger") === "down" } : null,
      files: s?.site ? { waiting: s.site.waiting, last: s.site.lastLandedAt, live: s.site.live, stopped: part.get("site") === "down" } : null,
    },
    curve: days.length ? curve(days, today[0] ?? null, at) : [], weeks: weeks(days, at).map((r) => (before ? r : { ...r, change: null })), before,
  };
}

export const liveFeed = (): Promise<LiveFeed> => cachedJSON(`live-view:v1:${weekBeforeOn() ? "b" : "a"}`, 45, read, { global: true });
