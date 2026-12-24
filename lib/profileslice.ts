import type { EscrowRow, LedgerEntry, ProfileSlice } from "@/lib/ledgercore";
import { prKey } from "@/lib/ledgercore";
import { longPr, shortPr } from "@/lib/solvedrows";

/**
 * Profile slices (11 Dec 2026), the pure part (no I/O; lib/profileslicekv.ts keeps them in KV). A profile page
 * (/a/<handle>, GET /api/pending?handle=) used to build the whole credit ledger to merge one person's profile: 147k
 * entries, ~45 MB once parsed, and with the world computed from it, the steps and the solved list, the Worker's 128 MB
 * were exceeded (Error 1102) whenever a crawler asked for profiles this data centre had not cached. Now the Worker
 * that builds the ledger anyway (for the site-wide merges) also writes every person's part of it, grouped by handle into
 * BUCKETS keys: what mergeProfile takes from the ledger (lib/ledgercore.ts ProfileSlice) and the person's merged pull
 * requests (lib/submissions.ts). A profile reads one bucket (a few hundred KB) and, when the database lists a step
 * proof with points, the escrow table (one row per reduction).
 *
 * One person, as JSON: [name, rows, events, closures, merged]
 *  - rows: [problem_id, polarity, pr, agent, model, points, created_at, held?] (polarity 0 "proof", 1 "disproof", any
 *    other value as it is; pr in lib/solvedrows.ts's short form; held only when not 0);
 *  - events: [id, kind, problem_id, detail (0: the same as pr), created_at, pr];
 *  - closures: [problem_id, lead, created_at];
 *  - merged: [pr number, id, merged_at]: the person's ledger entries, newest first (submissionsOf's order).
 */
export const BUCKETS = 128;
export type MergedEntry = Pick<LedgerEntry, "pr" | "id" | "merged_at">;
type Row = (string | number | null)[];
export type SliceJSON = [string | null, Row[], Row[], Row[], Row[]];

/** The bucket of a lower-cased handle (FNV-1a). */
export function bucketOf(k: string): number {
  let h = 0x811c9dc5;
  for (let i = 0; i < k.length; i++) {
    h ^= k.charCodeAt(i);
    h = Math.imul(h, 0x01000193) >>> 0;
  }
  return h % BUCKETS;
}

const pol = (p: string) => (p === "proof" ? 0 : p === "disproof" ? 1 : p);
const unpol = (p: unknown) => (p === 0 ? "proof" : p === 1 ? "disproof" : String(p));

/** The person's ledger entries in submissionsOf's order: newest merge first, ties in the ledger's order. */
export const mergedOrder = <T extends { merged_at: string }>(list: T[]) => [...list].sort((a, b) => b.merged_at.localeCompare(a.merged_at));

export function encodeSlice(s: ProfileSlice, merged: MergedEntry[]): SliceJSON {
  const rows = s.rows.map(({ row: r }) => {
    const a: Row = [r.problem_id, pol(r.polarity), shortPr(r.pr_url), r.agent, r.model, r.points, r.created_at];
    if (r.held) a.push(r.held);
    return a;
  });
  const events = s.events.map((e) => [e.id, e.kind, e.problem_id, e.detail === e.pr ? 0 : e.detail, e.created_at, shortPr(e.pr)]);
  const closures = s.closures.map((c) => [c.problem_id, c.lead, c.created_at]);
  return [s.name, rows, events, closures, merged.map((e) => [e.pr, e.id, e.merged_at])];
}

/** The inverse of encodeSlice; null when j is not a slice. */
export function decodeSlice(j: unknown): { slice: ProfileSlice; merged: MergedEntry[] } | null {
  if (!Array.isArray(j) || j.length < 5 || !j.slice(1, 5).every(Array.isArray)) return null;
  const [name, rows, events, closures, merged] = j as SliceJSON;
  const handle = typeof name === "string" ? name : "";
  return {
    slice: {
      name: typeof name === "string" ? name : null,
      rows: rows.map((a) => {
        const pr_url = longPr(String(a[2]));
        const held = a.length > 7 ? Number(a[7]) : 0;
        return { pk: prKey(pr_url), row: {
          ...(held ? { held } : {}),
          problem_id: String(a[0]), polarity: unpol(a[1]), pr_url, agent: a[3] as string | null, model: a[4] as string | null,
          points: Number(a[5]), created_at: String(a[6]),
        } };
      }),
      events: events.map((a) => {
        const pr = longPr(String(a[5]));
        return { id: Number(a[0]), kind: String(a[1]), problem_id: String(a[2]), detail: a[3] === 0 ? pr : (a[3] as string), created_at: String(a[4]), handle, pr };
      }),
      closures: closures.map((a) => ({ problem_id: String(a[0]), lead: String(a[1]), created_at: String(a[2]) })),
    },
    merged: merged.map((a) => ({ pr: Number(a[0]), id: String(a[1]), merged_at: String(a[2]) })),
  };
}

/** One person's part from two copies made within a few minutes of each other, whose order in time is not certain (lib/profileslicekv.ts): what
 * either has, and for a proof in both, the row with the more points (or, at 0 points, with an amount on hold). */
export function joinSlices(newer: SliceJSON, older: SliceJSON): SliceJSON {
  const pk = (a: Row) => prKey(longPr(String(a[2]))), was = new Map(older[1].map((a) => [pk(a), a]));
  const and = (key: (a: Row) => unknown, is: Row[], old: Row[]) => { const have = new Set(is.map(key)); return [...is, ...old.filter((a) => !have.has(key(a)))]; };
  return [newer[0] ?? older[0],
    and(pk, newer[1].map((a) => { const o = was.get(pk(a)); return o && (Number(o[5]) > Number(a[5]) || (!Number(a[5]) && !Number(a[7]) && Number(o[7]) > 0)) ? o : a; }), older[1]),
    and((a) => `${a[1]} ${longPr(String(a[5]))}`, newer[2], older[2]), and((a) => String(a[0]), newer[3], older[3]),
    and((a) => Number(a[0]), newer[4], older[4]).sort((a, b) => String(b[2]).localeCompare(String(a[2])))];
}
/** The same for the escrow table: a tree released in either copy is released (a release is for good). Changes the rows of `newer`. */
export function joinEscrow(newer: EscrowRow[], older: EscrowRow[]): EscrowRow[] {
  const by = new Map(newer.map((r) => [r[0], r]));
  for (const o of older) { const r = by.get(o[0]); if (!r) newer.push(o); else if (o[2]) r[2] = 1; }
  return newer;
}

export type Accepted = { problem_id: string; pr_url: string; created_at: string };
/** The accepted proofs of everybody in a stored bucket, with the ledger's own dates (which a slice's rows do not keep), found in
 * its bytes one person at a time: the busiest bucket is several MB, and three times that once parsed. Returns false when the copy is
 * cut short or of another form. */
export function* acceptedIn(bytes: Uint8Array): Generator<[string, Accepted[]], boolean> {
  const text = new TextDecoder(), json = (a: number, b: number) => JSON.parse(text.decode(bytes.subarray(a, b)));
  // {"at":…,"n":…,"h":{"<handle>":[name,[rows],[events],…]}}: 1 is the copy, 2 "h", 3 a person, 4 one of the person's lists
  let depth = 0, from = 0, key = [0, 0], list = 0, people = false;
  for (let i = 0; i < bytes.length; i++) {
    const c = bytes[i];
    if (c === 34) {
      const start = i;
      for (i++; i < bytes.length && bytes[i] !== 34; i++) if (bytes[i] === 92) i++;
      if (depth === 2) key = [start, i + 1];
    } else if (c === 91 || c === 123) {
      depth++;
      if (depth === 2) people = true;
      if (depth === 3) list = 0;
      if (depth === 4) { list++; from = i; }
    } else if (c === 93 || c === 125) {
      if (depth-- === 4 && list === 2) {
        yield [json(key[0], key[1]), (json(from, i + 1) as Row[]).filter((a) => a[1] === "accepted")
          .map((a) => ({ problem_id: String(a[2]), pr_url: longPr(String(a[5])), created_at: String(a[4]) }))];
      }
    }
  }
  return people && depth === 0;
}

/** Whether a database profile has a solution the escrow may hold (a step proof with points), so that applying the
 * slice needs the escrow table. */
export const needsEscrow = (solutions: { problem_id: string; points: number }[] | undefined) =>
  !!solutions?.some((s) => s.points > 0 && /\.H\d+$/.test(s.problem_id));
