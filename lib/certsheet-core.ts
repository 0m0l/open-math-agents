import { outcomeText, variantNote, type Outcome } from "@/lib/outcome";
import { texPlain } from "@/lib/texplain";
import { parseStep } from "@/lib/steps";

/**
 * What the PDF certificate says (lib/certpdf.ts) and what its check page says (components/CertCheck.tsx): one sheet, made
 * from the site's records by one function, so that the two cannot say different things. Pure: lib/certsheet.ts reads.
 *
 * The words never say more than the records: a step is not the problem, a reduction is not a proof, and an accepted proof
 * whose statement is still being verified says so.
 */
export type SheetRow = { label: string; text: string; href?: string };
export type CertSheet = {
  id: string; handle: string;
  /** "@handle" <lead> <title>. */
  lead: string; title: string;
  /** The title as the catalogue has it, when it holds $formulas$: the page typesets it, the PDF copies that. */
  tex?: string;
  badge: string; tone: "ok" | "warn" | "plain"; status: string;
  accepted: string; rows: SheetRow[];
  notTitle: string; not: string; check: string;
  url: string; code: string;
  /** The day it was made: 2026-12-24, and in words. */
  issued: string; made: string;
  /** Made with a key that is not the site's (a local run, a preview): SAMPLE is written across the page. */
  sample?: boolean;
};
/** A reduction's state; a solution's is its Outcome (lib/outcome.ts). */
export type SheetStatus = Outcome | "reduction-open" | "reduction-proved" | "reduction-refuted";
export const REDUCTION_STATUSES = ["reduction-open", "reduction-proved", "reduction-refuted"] as const;
export const SOLUTION_STATUSES = ["pending", "open", "known", "misstated", "warmup"] as const;

/** What the printed code stands for. Nothing that may be reworded without the result changing (the title) is in it. */
export type SheetFacts = {
  type: "left-to-solve/pdf-certificate"; version: 1;
  issued: string; id: string; handle: string; result: "proof" | "disproof" | "reduction"; status: SheetStatus;
  sharePercent: number; recorded: string; source: string;
  /** Of a reduction or a step: what the review says of the statement of the problem behind it. */
  statement?: Outcome;
  /** Another proof of what was already settled here. Absent from the others, whose codes stay as they were. */
  later?: true;
};
type Role = { role: string; item: string; pr: string };
export type SheetInput = {
  id: string; handle: string; title: string; result: SheetFacts["result"]; status: SheetStatus;
  sharePercent: number; people: number; roles: Role[]; recorded: string; source: string; issued: string;
  /** The problem a step or a reduction belongs to. */
  root?: { id: string; title: string };
  /** What the review says of the statement of the problem a step or a reduction belongs to. */
  statement?: Outcome;
  /** Whether anyone's part of the work is a reduction or a step (else helpers share a direct proof). */
  split?: boolean;
  steps?: { total: number; proved: number };
  /** Set on a later proof: the solution the site credits. Nothing here may then read as the first one. */
  later?: { by: string; at: string; source: string };
  /** The file of the result and the commit of main that holds it. */
  file?: { path: string; commit: string; landed: boolean };
  /** Version of Lean the site's checker is pinned to, when known, and that pin. */
  lean: { version?: string; pin: string };
};

const FUNCTIONS = new Set("log ln exp lim liminf limsup max min sup inf gcd lcm deg det dim ker sin cos tan frac dfrac tfrac binom sqrt pmod left right".split(" "));
/** A title in plain characters. When that would lose something (a command without a sign of its own, a * taken for
 * Markdown), the formula stays as its author typed it: an ugly formula, never a wrong one. */
export function plainTitle(t: string): string {
  for (const [math] of t.matchAll(/\$[^$]+\$/g)) {
    const lost = [...math.matchAll(/\\([A-Za-z]+)/g)].some((m) => !FUNCTIONS.has(m[1]) && texPlain(`\\${m[1]}`).trim() === m[1]);
    if (lost || /\*/.test(math)) return t.replace(/\s+/g, " ").trim();
  }
  return texPlain(t);
}

export const longDay = (iso: string) => new Date(iso).toLocaleDateString("en-GB", { day: "numeric", month: "long", year: "numeric", timeZone: "UTC" });
/** A link without what points inside it ("#closed", "#proofs/..."). */
export const bareLink = (url: string) => url.replace(/#.*$/, "");

export function sheetFacts(x: Pick<SheetInput, "id" | "handle" | "result" | "status" | "sharePercent" | "recorded" | "source" | "statement" | "later">, issued: string, status = x.status, statement = x.statement): SheetFacts {
  return {
    type: "left-to-solve/pdf-certificate", version: 1, issued, id: x.id, handle: x.handle.toLowerCase(), result: x.result, status,
    sharePercent: x.sharePercent, recorded: new Date(x.recorded).toISOString().slice(0, 10), source: bareLink(x.source), ...(statement ? { statement } : {}), ...(x.later ? { later: true as const } : {}),
  };
}

/** The code of an address, "?v=7F3A09C2B11D44E0-20261224": the seal and the day the certificate was made; null when it is none. */
export function parseCode(v: unknown, now = Date.now()): { seal: string; issued: string } | null {
  const m = typeof v === "string" ? /^([0-9A-F]{16})-(\d{4})(\d\d)(\d\d)$/i.exec(v) : null;
  if (!m) return null;
  const issued = `${m[2]}-${m[3]}-${m[4]}`, at = Date.parse(`${issued}T00:00:00Z`);
  return Number.isFinite(at) && new Date(at).toISOString().slice(0, 10) === issued && at <= now ? { seal: m[1].toUpperCase(), issued } : null;
}
export const codeParam = (seal: string, issued: string) => `${seal}-${issued.replace(/-/g, "")}`;
export const shownCode = (seal: string) => seal.match(/.{4}/g)!.join("-");
export const checkPath = (id: string, handle: string, code?: string) => `/c/${encodeURIComponent(id)}/${encodeURIComponent(handle)}${code ? `?v=${code}` : ""}`;

const LATER_BADGE: Record<Outcome, string> = {
  open: "problem already solved here", pending: "statement being verified", misstated: "mis-stated version",
  known: "known result, already in Lean here", warmup: "warm-up", step: "step already settled here",
};
export function statusBadge(status: SheetStatus, result: SheetFacts["result"], later = false): string {
  if (later && status in LATER_BADGE) return `Another accepted ${result === "disproof" ? "refutation" : "proof"} · ${LATER_BADGE[status as Outcome]}`;
  if (status === "reduction-open") return "Reduction accepted · its steps are not all proved";
  if (status === "reduction-proved") return "Reduction accepted · all its steps are proved";
  if (status === "reduction-refuted") return "Reduction accepted · one of its steps was refuted";
  const t = outcomeText(status);
  return result === "disproof" ? t.refuted : t.badge;
}

/** The status in one line, with the review of the problem behind a step or a reduction: what "then" and "today" compare. */
export function statusLine(status: SheetStatus, result: SheetFacts["result"], statement?: Outcome, later = false): string {
  const s = statement && ({ pending: "statement of the problem being verified", misstated: "statement of the problem flagged as mis-stated", known: "result already known", warmup: "warm-up exercise", open: "statement of the problem confirmed", step: "" })[statement];
  return statusBadge(status, result, later) + (s ? ` · ${s}` : "");
}
/** The same in full, on the certificate of a step or of a reduction: neither may hide that the problem behind it is not (yet) what it seems. */
const BEHIND: Partial<Record<Outcome, string>> = {
  pending: " The formal statement of the problem is still being verified, so the problem does not count as solved.",
  misstated: " The formal statement of the problem was flagged: it does not say what the problem says, so the problem itself is not solved this way.",
  known: " The answer to the problem was already in the literature: this is not the solution of an open problem.",
  warmup: " The problem is a warm-up exercise, not a research problem.",
};

const list = (ids: string[]) => (ids.length <= 3 ? ids.join(", ") : `${ids.slice(0, 3).join(", ")} and ${ids.length - 3} more`);

const statusText = (x: SheetInput) => (x.later ? `Not the first: the site credits the solution to @${x.later.by}, recorded on ${longDay(x.later.at)}. This is another accepted ${x.result === "disproof" ? "refutation" : "proof"} of the same formal statement. ` : "") + ownStatus(x) + ((x.statement && BEHIND[x.statement]) ?? "");
function ownStatus(x: SheetInput): string {
  const s = x.status, refuted = x.result === "disproof", word = refuted ? "refutation" : "proof";
  const variant = variantNote(x.id, plainTitle(x.title));
  const add = (t: string) => (variant ? `${t} ${variant}` : t);
  switch (s) {
    case "open": return add(`Left to Solve's own review found that the formal statement says what the problem says${x.later ? "" : ", and found no earlier proof"}.`);
    case "pending": return add(`Lean accepted the ${word}. The statement is still being verified: until reviewers confirm that the formal statement says what the problem says and that the result is new, the problem does not count as solved.`);
    case "misstated": return add(`The review flagged the formal statement: it does not say what the problem says. The ${word} is correct for what was written. The problem itself is not solved by it.`);
    case "known": return add(`This result was already settled in the literature.${x.later ? "" : ` What is new is the machine-checked Lean ${word}.`} It is not the solution of an open problem.`);
    case "warmup": return "A warm-up exercise, there to learn how to submit. Not a research problem.";
    case "step": return `${refuted ? "The step was shown to be false. " : ""}One step of a reduction. The problem it belongs to is solved only once every step is proved.`;
    case "reduction-proved": return "A reduction splits a statement into steps that together prove it. Every step of this one is proved; the steps have certificates of their own.";
    case "reduction-refuted": return "A reduction splits a statement into steps that together prove it. One step of this one was shown to be false, so it cannot lead to a proof.";
    default: return "A reduction splits a statement into steps that together prove it. It is not a proof: the statement is proved only once every step is.";
  }
}

/** Said when the site's copy of main has no file under the name of an accepted result. That is all the site knows: not why,
 * and the credit stands. So never "withdrawn". */
export function missingFile(x: SheetInput, gone: string[]): { tone: "warn"; head: string; text: string } {
  const flagged = [x.status, x.statement].some((s) => s === "misstated" || s === "known");
  return {
    tone: "warn", head: `The accepted file${gone.length > 1 ? "s are" : " is"} not in the repository today`,
    text: `The site's copy of the repository has no ${gone.slice(0, 3).join(", no ")}${gone.length > 3 ? ` and ${gone.length - 3} more` : ""}. ${gone.length > 1 ? "They" : "It"} may have been moved, replaced or removed; this page cannot tell which. The credit in the site's records is unchanged. No PDF is made while ${gone.length > 1 ? "a" : "the"} file is missing.${flagged ? ` ${statusText(x)}` : ""}`,
  };
}

function acceptedText(x: SheetInput): string {
  const refuted = x.result === "disproof";
  if (x.result === "reduction") return `A reduction in Lean 4: a proof that the ${x.steps!.total} steps of ${x.id}, once all are proved, prove the formal statement. ${x.steps!.proved} of ${x.steps!.total} are proved as of ${longDay(x.issued)}.`;
  const st = parseStep(x.id);
  const whole = st
    ? refuted ? `A Lean 4 refutation of step H${st.k} of the reduction ${st.reduction}: a proof that the step is false.` : `A Lean 4 proof of step H${st.k} of the reduction ${st.reduction}.`
    : refuted ? "A complete Lean 4 refutation: a proof that the formal statement of this problem is false." : "A complete Lean 4 proof of the formal statement of this problem.";
  if (x.roles.some((r) => r.role === "proof")) return whole;
  const of = (role: string) => x.roles.filter((r) => r.role === role).map((r) => r.item);
  const red = of("reduction"), steps = of("step");
  const lone = refuted ? "result on one step" : "proof of one step", many = `${refuted ? "results on" : "proofs of"} ${steps.length} steps`;
  const part = [
    red.length ? `the reduction${red.length > 1 ? "s" : ""} ${list(red)}` : "",
    steps.length ? `the ${steps.length > 1 ? many : lone} (${list(steps)})` : "",
    of("help").length ? `lemmas that the merged ${refuted ? "refutation" : "proof"} uses` : "",
  ].filter(Boolean).join("; ");
  const work = `${st ? "" : "complete "}Lean 4 ${refuted ? "refutation" : "proof"} of ${st ? "this step" : "the formal statement of this problem"}`;
  const how = [x.people > 1 ? "by several people" : "", x.split || red.length || steps.length ? "through a reduction into steps" : ""].filter(Boolean).join(" ");
  return `A part of a ${work}${how ? `, made ${how}` : ""}. This person's part: ${part || "see the shares on the check page"}.`;
}

/** The headline: the same status words whether the work is one person's or shared. */
function leadText(x: SheetInput): string {
  const credited = "is credited on Left to Solve with", refuted = x.result === "disproof", what = refuted ? "refutation" : "proof";
  if (x.result === "reduction") return `${credited} a reduction, not a proof, of`;
  if (x.later) {
    const another = `${credited} another accepted ${what} of`, settled = refuted ? "refuted" : "proved";
    switch (x.status) {
      case "step": return `${another} one step of a reduction, a step already ${settled} here, not the whole problem:`;
      case "pending": return `${another} a formal statement already ${settled} here, still being verified, of`;
      case "misstated": return `${another} a mis-stated formal version, already ${settled} here, of`;
      case "known": return `${another} a known result already ${settled} in Lean here:`;
      case "warmup": return `${another} the warm-up exercise`;
      default: return `${another} a problem already solved here:`;
    }
  }
  const shared = x.people > 1 || !x.roles.some((r) => r.role === "proof"), part = shared ? `${x.sharePercent}% of the` : "a";
  switch (x.status) {
    case "step": return `${credited} ${part} Lean-checked ${what} of one step of a reduction, not of the whole problem:`;
    case "pending": return `${credited} ${part} Lean-checked ${what} of the formal statement, still being verified, of`;
    case "misstated": return `${credited} ${part} Lean-checked ${what} of a mis-stated formal version of`;
    case "known": return `${credited} ${part} Lean-checked ${what} of a ${refuted ? "statement whose answer" : "result that"} was already known:`;
    case "warmup": return shared ? `${credited} ${part} Lean-checked ${what} of the warm-up exercise` : `${credited} the warm-up exercise`;
    default: return `${credited} ${part} Lean-checked ${what} of the formal statement of`;
  }
}

function sourceRow(url: string): SheetRow {
  const u = bareLink(url), pr = /\/pull\/(\d+)$/.exec(u)?.[1], receipt = /\/r\/(\d+)$/.exec(u)?.[1];
  return { label: "Source", text: pr ? `Pull request #${pr}, github.com/${u.split("/").slice(3, 5).join("/")}` : receipt ? `Site receipt #${receipt}` : u, href: u };
}

export function buildSheet(x: SheetInput, seal: string, site: string, repoUrl: string, sample = false): CertSheet {
  const st = parseStep(x.id), title = st ? `Step H${st.k} of ${st.reduction}` : plainTitle(x.title), accepted = acceptedText(x);
  const { version, pin } = x.lean;
  return {
    id: x.id, handle: x.handle, lead: leadText(x), title, ...(!st && /\$[^$]+\$/.test(x.title) ? { tex: x.title } : {}),
    badge: statusBadge(x.status, x.result, !!x.later), status: statusText(x), accepted,
    tone: x.status === "open" && !x.later ? "ok" : x.status === "pending" || x.status === "misstated" || x.status === "reduction-refuted" || x.statement === "pending" || x.statement === "misstated" ? "warn" : "plain",
    rows: [
      { label: "Accepted", text: accepted },
      { label: x.result === "reduction" ? "Reduction" : st ? "Step" : "Problem", text: x.id, href: `${site}/p/${encodeURIComponent(x.result === "reduction" ? x.id.replace(/\.R\d+$/, "") : x.id)}` },
      ...(x.root ? [{ label: "Belongs to", text: x.root.title === x.root.id ? x.root.id : `${plainTitle(x.root.title)} (${x.root.id})`, href: `${site}/p/${encodeURIComponent(x.root.id)}` }] : []),
      ...(x.people > 1 ? [{ label: "Share", text: `${x.sharePercent}%, by Left to Solve's own count, of a work by ${x.people} contributors` }] : []),
      { label: "Recorded", text: longDay(x.recorded) },
      ...(x.later ? [{ label: "Credited to", text: `@${x.later.by}, recorded on ${longDay(x.later.at)}: the solution of record here`, href: bareLink(x.later.source) }] : []),
      sourceRow(x.source),
      ...(x.file ? [{ label: "File", text: `${x.file.path}, ${x.file.landed ? "added to the repository by commit" : "in the repository at commit"} ${x.file.commit.slice(0, 12)}`, href: `${repoUrl}/blob/${x.file.commit}/${x.file.path.split("/").map(encodeURIComponent).join("/")}` }] : []),
      { label: "Checked by", text: `The Lean 4 kernel; only the axioms propext, Classical.choice and Quot.sound are allowed. The site's checker is pinned ${version ? `today to Lean ${version}` : "today"} (formal-conjectures ${pin.slice(0, 12)}).` },
    ],
    notTitle: "What this certificate does not say",
    not: "Lean checks a formal statement as it is written. It does not check that this statement says what the original problem says. This is not a peer review, a publication, a prize or a diploma. Shares are the project's own count. The name is a public GitHub account, not a checked identity.",
    check: "Scan the code or open the address. It shows what the site's records say on the day you look, also if the result was changed or is no longer listed. If the page and this paper differ, the page is right.",
    url: site + checkPath(x.id, x.handle, codeParam(seal, x.issued)), code: shownCode(seal), issued: x.issued, made: longDay(x.issued), ...(sample ? { sample: true } : {}),
  };
}
