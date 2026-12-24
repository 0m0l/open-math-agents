import { kindOf, type QueueKind } from "@/lib/queueplace";

/**
 * Following a problem or a person: the switch, what may be followed, and what is new for each. Pure (no Workers imports), so
 * node --test runs it. The reads are in lib/follow.ts, the storage in supabase/migrations/048_account_follow.sql.
 */
/** Off unless the Worker has ACCOUNT_FOLLOW = "1" (and sign-in itself is on: lib/auth.ts authEnabled). */
export const followSwitch = () => process.env.ACCOUNT_FOLLOW === "1";

export type FollowKind = "problem" | "person";
export type Follow = { kind: FollowKind; target: string; shown: string; at: string };
/** The same numbers as in 048 (oma_follow_set). */
export const FOLLOW_MAX = 200, FOLLOW_HOUR = 120;

export type FollowError = "not_signed_in" | "full" | "too_fast" | "unknown" | "unavailable" | "forbidden";
export const FOLLOW_ERRORS: Record<FollowError, string> = {
  not_signed_in: "Log in to follow.",
  full: `You already follow ${FOLLOW_MAX}, the most an account can. Stop following one first.`,
  too_fast: `At most ${FOLLOW_HOUR} can be added in an hour. Try again later.`,
  unknown: "There is no such problem or person here.",
  unavailable: "This is not available just now. Try again in a few minutes.",
  forbidden: "That request did not come from this page. Try again.",
};
/** What is said when a change was refused or got no answer. */
export const notSaved = (e: FollowError) => (e === "unavailable" ? "This could not be saved just now. Try again in a few minutes." : `Not saved. ${FOLLOW_ERRORS[e]}`);
export const isFollowError = (e: unknown): e is FollowError => typeof e === "string" && Object.hasOwn(FOLLOW_ERRORS, e);

export type NewsKind = "accepted" | "received" | "refused" | "reduction";
/** sent: the time is when it was sent, not when this happened (the list of open pull requests does not say when one was refused). */
export type News = { kind: NewsKind; at: string; text: string; by: string | null; href: string; sent?: boolean; fresh: boolean };
export type Followed = Follow & { news: News[]; more: number; fresh: Partial<Record<NewsKind, number>>; freshTotal: number };

type SolvedRow = { problem_id: string; handle: string; polarity: string; pr_url: string; created_at: string };
type PrRow = { pr: number; id: string; by: string; since: string; st?: string; f?: string; kind?: QueueKind };
/** An accepted result of a problem settled without Lean (lib/followdomain.ts); only its day is known. */
export type ResultRow = { id: string; by: string | null; pr: number; day: string; outcome?: string };
type StepRow = { reduction: string; parent: string; created_at: string; reduction_by: string };
export type ReceiptRow = { path: string; seq: number; handle: string; at: string; state: string | null; decided: string | null };
/** null: that source could not be read this time. */
export type Sources = { solved: readonly SolvedRow[] | null; prs: readonly PrRow[] | null; steps: readonly StepRow[] | null; receipts: readonly ReceiptRow[] | null; results?: readonly ResultRow[] };

/** How the page names the list of accepted results, the only one read for a person (lib/follownews.ts "missing"). */
export const ACCEPTED_LIST = "accepted results";
/** The latest shown for each; the rest is counted. */
export const NEWS_SHOWN = 5;
/** A result reaches the public lists some time after it happened (the list of open pull requests is read up to two hours old:
 *  lib/submissions.ts), so what is new is counted from this long before the last visit. */
export const LATE_MS = 2.5 * 3600_000;
/** From when a follow's news are marked new: never before it was followed. */
export const newFrom = (since: string | null, followed: string) => Math.max(Date.parse(followed), since ? Date.parse(since) - LATE_MS : 0);

const upper = (s: string) => s[0].toUpperCase() + s.slice(1);
const problemHref = (id: string, hash = "") => `/p/${encodeURIComponent(id)}${hash}`;
/** The files that can settle a problem: its proof (or disproof), its Lean statement. */
export const pathsOf = (id: string) => [`proofs/${id}.lean`, `statements/${id}.lean`];

/** What is known of each follow, the latest first. title: how a problem is called on the site. */
export function followed(list: readonly Follow[], since: string | null, src: Sources, title: (id: string) => string): Followed[] {
  const problems = new Map<string, Omit<News, "fresh">[]>(), people = new Map<string, Omit<News, "fresh">[]>();
  for (const f of list) (f.kind === "problem" ? problems : people).set(f.target, []);

  const credited = new Set<string>(); // (a file's receipt and its credit are the same event)
  for (const s of src.solved ?? []) {
    const what = s.polarity === "disproof" ? "disproof" : "proof";
    const mine = problems.get(s.problem_id);
    if (mine) {
      const seq = /\/r\/(\d+)(?:#|$)/.exec(s.pr_url)?.[1];
      if (seq) credited.add(seq);
      mine.push({ kind: "accepted", at: s.created_at, text: `${upper(what)} accepted`, by: s.handle, href: problemHref(s.problem_id, "#result") });
    }
    people.get(s.handle.toLowerCase())?.push({ kind: "accepted", at: s.created_at, text: `${upper(what)} accepted: ${title(s.problem_id)}`, by: null, href: problemHref(s.problem_id) });
  }
  const days = new Set<Omit<News, "fresh">>(); // (new until that day has ended before the last visit: never missed, at worst marked twice)
  for (const r of src.results ?? []) {
    const x = { kind: "accepted" as const, at: `${r.day}T00:00:00.000Z`, text: `Result accepted${r.outcome ? ` (${r.outcome})` : ""}`, by: r.by, href: problemHref(r.id) };
    problems.get(r.id)?.push(x);
    days.add(x);
  }
  if (problems.size) {
    const latest = new Map<number, PrRow>(); // (the last row of a pull request wins, as in lib/submissions.ts)
    for (const p of src.prs ?? []) if (problems.has(p.id)) latest.set(p.pr, p);
    for (const p of latest.values()) {
      const what = upper(kindOf(p) ?? "submission"), refused = p.st === "rejected";
      problems.get(p.id)!.push({ kind: refused ? "refused" : "received", at: p.since, text: `${what} ${refused ? "refused" : "received"}`, by: p.by, href: `/track?q=${p.pr}`, sent: refused });
    }
    for (const r of src.receipts ?? []) {
      const m = /^(proofs|statements)\/(.+)\.lean$/.exec(r.path), mine = m && problems.get(m[2]);
      if (!mine || credited.has(String(r.seq))) continue;
      const what = m[1] === "proofs" ? "Proof" : "Statement", refused = r.state === "rejected", merged = r.state === "landed" || r.state === "accepted";
      mine.push({ kind: refused ? "refused" : "received", at: (refused && r.decided) || r.at, text: `${what} ${refused ? "refused" : merged ? "received and merged" : "received"}`, by: r.handle, href: `/track?q=r/${r.seq}` });
    }
    const reductions = new Map<string, { row: StepRow; n: number }>();
    for (const s of src.steps ?? []) {
      if (!problems.has(s.parent)) continue;
      const r = reductions.get(s.reduction);
      if (r) r.n++;
      else reductions.set(s.reduction, { row: s, n: 1 });
    }
    for (const { row, n } of reductions.values())
      problems.get(row.parent)!.push({ kind: "reduction", at: row.created_at, text: `Reduced to ${n} smaller step${n === 1 ? "" : "s"}`, by: row.reduction_by || null, href: problemHref(row.parent, "#reductions") });
  }

  return list.map((f) => {
    const from = newFrom(since, f.at);
    const all = (f.kind === "problem" ? problems : people).get(f.target)!.map((x): News => ({ ...x, fresh: Date.parse(x.at) + (days.has(x) ? 86_400_000 : 0) > from }))
      .sort((a, b) => Date.parse(b.at) - Date.parse(a.at));
    const fresh: Followed["fresh"] = {};
    for (const x of all) if (x.fresh) fresh[x.kind] = (fresh[x.kind] ?? 0) + 1;
    return { ...f, news: all.slice(0, NEWS_SHOWN), more: Math.max(0, all.length - NEWS_SHOWN), fresh, freshTotal: Object.values(fresh).reduce((a, n) => a + n, 0) };
  });
}

/** Those with news first, by their latest news; then the latest followed. */
export const byNews = (a: Followed, b: Followed) => Number(b.freshTotal > 0) - Number(a.freshTotal > 0)
  || (a.freshTotal > 0 ? Date.parse(b.news[0].at) - Date.parse(a.news[0].at) : 0) || Date.parse(b.at) - Date.parse(a.at);
const LABEL: Record<NewsKind, string> = { accepted: "accepted", received: "received", refused: "refused", reduction: "reduction" };
/** "2 accepted, 1 refused" */
export const freshText = (f: Followed["fresh"]) => (Object.keys(LABEL) as NewsKind[]).flatMap((k) => (f[k] ? [`${f[k]!.toLocaleString("en-US")} ${LABEL[k]}${k === "reduction" && f[k]! > 1 ? "s" : ""}`] : [])).join(", ");
