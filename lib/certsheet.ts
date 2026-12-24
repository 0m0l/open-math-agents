import "server-only";
import { getProblem, META, settledEntry } from "@/lib/catalog";
import { certificateFor, CertificateUnavailable, isSiteKey, sealOf } from "@/lib/cert";
import { buildSheet, REDUCTION_STATUSES, SOLUTION_STATUSES, sheetFacts, statusLine, type CertSheet, type SheetInput, type SheetStatus } from "@/lib/certsheet-core";
import { getContributionsOrNull, getSolved, getSteps } from "@/lib/db";
import { outcomeOf, type Outcome } from "@/lib/outcome";
import { REPO_URL, SITE } from "@/lib/site";
import { rootProblem } from "@/lib/stepinfo";
import { parseStep } from "@/lib/steps";
import { submitStore } from "@/lib/submitenv";

/** The Lean of the pinned checker: lean-toolchain of formal-conjectures at that commit (it does not change). Another pin
 * in the catalogue: the certificate names the pin alone, never a version that may be wrong. */
const LEAN: Record<string, string> = { "9097e2f90e66d2f6244209cb1c07f7120d17ec53": "4.33.1" };
export const REDUCTION_ID = /^(.+)\.R\d{1,2}$/;
export const today = () => new Date().toISOString().slice(0, 10);

/** gone: files of the result that the site's index of main no longer has (only when it is sure). */
export type SheetRead = { state: "ok"; input: SheetInput; gone: string[] } | { state: "none" } | { state: "unavailable" };
type Issued = NonNullable<Awaited<ReturnType<typeof certificateFor>>>;

const lean = () => ({ version: LEAN[META.upstreamCommit], pin: META.upstreamCommit });
const titleOf = (id: string) => getProblem(id)?.title ?? settledEntry(id)?.title ?? id;
function rootOf(id: string) {
  const root = rootProblem(id);
  return root ? { id: root.id, title: root.title } : undefined;
}
/** What the review says of the statement behind a step or a reduction (outcomeOf: a problem already settled here has no kind). */
function statementOf(target: string): Outcome | undefined {
  const root = rootProblem(target);
  return root ? outcomeOf(root.kind, root.id) : settledEntry(target) ? outcomeOf("open", target) : undefined;
}

/** Where the files are, from the site's own index of main (two rows of D1) and, for a file sent through the site, its
 * receipt, which names the commit that added it. Never GitHub. Any failure: nothing is said about the file. */
async function files(paths: string[], source: string, recorded: string): Promise<{ file?: SheetInput["file"]; gone: string[] }> {
  try {
    const store = submitStore();
    if (!store || !paths.length) return { gone: [] };
    const seq = Number(/\/r\/(\d+)(?:#|$)/.exec(source)?.[1]);
    const [snap, landed] = await Promise.all([store.mainSnapshot(paths, new Date()), seq ? landedBy(store, seq, paths[0]).catch(() => null) : null]);
    const here = paths.find((p) => snap?.files.has(p));
    // (a file merged in the last day may not be in the index yet)
    const old = snap && Date.parse(recorded) < Date.parse(snap.observedAt) - 86_400_000;
    const gone = old ? paths.filter((p) => !snap.files.has(p)) : [];
    if (landed && !gone.length) return { file: { path: paths[0], commit: landed, landed: true }, gone };
    return { ...(here && snap ? { file: { path: here, commit: snap.commit, landed: false } } : {}), gone };
  } catch (e) {
    console.error("certificate files", e);
    return { gone: [] };
  }
}
async function landedBy(store: NonNullable<ReturnType<typeof submitStore>>, seq: number, path: string): Promise<string | null> {
  const [r] = await store.receiptsAfter(seq - 1, 1);
  if (!r || r.seq !== seq || r.path !== path) return null;
  const sub = (await store.submission(r.submission)) as { receipts?: { seq: number; landed?: string }[] } | null;
  const sha = sub?.receipts?.find((x) => x.seq === seq)?.landed ?? "";
  return /^[0-9a-f]{40}$/.test(sha) ? sha : null;
}

/** The sheet's facts of a solution the site already read (lib/cert.ts certificateFor); null for a result that Lean did not check. */
async function ofSolution(s: Issued): Promise<SheetRead> {
  const c = s.signed.certificate, id = c.problem.id, step = parseStep(id);
  const root = step ? rootOf(id) : undefined;
  const status: SheetStatus | null = s.target.outcome ?? (settledEntry(id) ? outcomeOf("open", id) : null);
  if (!status || (step && !root)) return { state: "none" };
  const roles = c.holder.roles;
  const paths = roles.filter((r) => r.role !== "help").slice(0, 40).map((r) => `${r.role === "reduction" ? "reductions" : "proofs"}/${r.item}.lean`)
    // (a problem closed through a reduction the database no longer knows is recorded under the problem's own id)
    .filter((p) => !p.startsWith("reductions/") || REDUCTION_ID.test(p.slice(11, -5)));
  const source = roles[0]?.pr ?? s.source;
  const { file, gone } = await files(paths, source, c.solvedAt);
  return { state: "ok", gone, input: {
    id, handle: c.holder.handle, title: titleOf(id), result: c.result, status, sharePercent: c.holder.sharePercent,
    people: c.contributors.length, roles, recorded: c.solvedAt, source, ...(c.solutionOfRecord ? { later: { by: c.solutionOfRecord.handle, at: c.solutionOfRecord.solvedAt, source: c.solutionOfRecord.pr } } : {}), issued: today(), root, statement: step ? statementOf(id) : undefined, split: s.split, file, lean: lean(),
  } };
}

/** "The records do not credit this person" may be said only when the records were read: a database that does not answer, an
 * empty list or a list that lags behind the credits is "try again", never a no. (Both reads were just made: cached.) */
async function absent(id: string, handle: string, kind: "solution" | "reduction"): Promise<SheetRead> {
  const [shares, solved] = await Promise.all([getContributionsOrNull(id), getSolved()]);
  const lags = kind === "solution" && shares?.some((c) => c.handle.toLowerCase() === handle.toLowerCase());
  return { state: shares === null || !solved.length || lags ? "unavailable" : "none" };
}

async function ofReduction(id: string, handle: string): Promise<SheetRead> {
  const target = REDUCTION_ID.exec(id)![1];
  const steps = (await getSteps(target)).filter((x) => x.reduction === id), first = steps[0];
  if (!first) return absent(target, handle, "reduction");
  if (first.reduction_by.toLowerCase() !== handle.toLowerCase()) return { state: "none" };
  const proved = steps.filter((x) => x.solved && !x.refuted).length;
  const { file, gone } = await files([`reductions/${id}.lean`], first.reduction_pr, first.created_at);
  return { state: "ok", gone, input: {
    id, handle: first.reduction_by, title: parseStep(target) ? target : titleOf(target), result: "reduction",
    status: steps.some((x) => x.refuted) ? "reduction-refuted" : proved === steps.length ? "reduction-proved" : "reduction-open",
    sharePercent: 100, people: 1, roles: [{ role: "reduction", item: id, pr: first.reduction_pr }], recorded: first.created_at, source: first.reduction_pr,
    issued: today(), root: parseStep(target) ? rootOf(target) : undefined, statement: statementOf(target), steps: { total: steps.length, proved }, file, lean: lean(),
  } };
}

/** What the records say of this person and this result. `have`: the solution, when the page has read it already. */
export async function readSheet(id: string, handle: string, have?: Issued): Promise<SheetRead> {
  if (have) return ofSolution(have);
  if (!parseStep(id) && REDUCTION_ID.test(id) && !getProblem(id)) return ofReduction(id, handle);
  try {
    const s = await certificateFor(id, handle);
    return s ? ofSolution(s) : absent(id, handle, "solution");
  } catch (e) {
    if (e instanceof CertificateUnavailable) return { state: "unavailable" };
    throw e;
  }
}

export const makeSheet = async (x: SheetInput): Promise<CertSheet> =>
  buildSheet(x, await sealOf(sheetFacts(x, x.issued)), SITE, REPO_URL, !(await isSiteKey()));

/** What a printed code says against today's records: the same facts; the same but for the status, and what it was then;
 * or neither (the record changed in another way, or the site never made this code). */
export type CodeCheck = { is: "current" } | { is: "changed"; was: string; now: string } | { is: "unknown" };
export async function checkCode(x: SheetInput, code: { seal: string; issued: string }): Promise<CodeCheck> {
  const seal = (status: SheetStatus, statement = x.statement) => sealOf(sheetFacts(x, code.issued, status, statement));
  if ((await seal(x.status)) === code.seal) return { is: "current" };
  const now = statusLine(x.status, x.result, x.statement, !!x.later);
  const behind = x.statement ? [x.statement, ...SOLUTION_STATUSES.filter((s) => s !== x.statement)] : [undefined];
  for (const s of x.result === "reduction" ? REDUCTION_STATUSES : x.status === "step" ? ["step"] as const : SOLUTION_STATUSES) {
    for (const b of behind) if ((await seal(s, b)) === code.seal) return { is: "changed", was: statusLine(s, x.result, b, !!x.later), now };
  }
  return { is: "unknown" };
}
