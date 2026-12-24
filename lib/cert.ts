import "server-only";
import keyInfo from "@/public/certificate-key.json";
import { getProblem, KIND_LABEL, settledEntry } from "@/lib/catalog";
import { CERTIFICATE_TYPE, isCertificateV1, type CertificateReview } from "@/lib/certificate-format";
import { getContributions, getContributionsOrNull, getProfileRead, getSolvedNear, type Contribution, type Solved } from "@/lib/db";
import { outcomeOf, reviewOf, type Outcome } from "@/lib/outcome";
import { ID_RE } from "@/lib/params";
import { SITE } from "@/lib/site";
import { rootProblem } from "@/lib/stepinfo";
import { parseStep } from "@/lib/steps";

/**
 * Contribution certificates. Each one is a JSON object signed with the site's Ed25519 key: anyone can check it with
 * the public key at /certificate-key.json. The signature covers the values of the certificate object.
 * The facts behind it are public too: the merged pull requests on GitHub and the Lean check.
 */
export type Certificate = {
  type: typeof CERTIFICATE_TYPE;
  version: 1;
  issuer: string;
  keyId: string;
  problem: { id: string; title: string; kind: string; url: string };
  result: "proof" | "disproof";
  firstSolution: boolean;
  /** Only on the certificate of a later accepted proof: said in words, with the solution the site credits. */
  note?: string;
  solutionOfRecord?: { handle: string; solvedAt: string; pr: string };
  solvedAt: string;
  holder: { handle: string; github: string; sharePercent: number; roles: { role: string; item: string; pr: string; agent: string | null; model: string | null }[] };
  contributors: { handle: string; sharePercent: number }[];
  checkedBy: string;
};
export type Signed = { certificate: Certificate; id: string; signature: string; algorithm: "Ed25519"; publicKey: string; verify: string };

/** Canonical JSON: keys sorted at every level, no whitespace. This exact string is what gets signed. */
export function canonical(v: unknown): string {
  if (v === null || typeof v !== "object") return JSON.stringify(v);
  if (Array.isArray(v)) return `[${v.map(canonical).join(",")}]`;
  return `{${Object.keys(v as Record<string, unknown>).sort().map((k) => `${JSON.stringify(k)}:${canonical((v as Record<string, unknown>)[k])}`).join(",")}}`;
}

const b64u = (b: ArrayBuffer | Uint8Array) => btoa(String.fromCharCode(...new Uint8Array(b instanceof Uint8Array ? b : new Uint8Array(b)))).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
const unb64u = (s: string) => Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/") + "===".slice((s.length + 3) % 4)), (c) => c.charCodeAt(0));
const pct = (x: number) => Math.round(x * 10000) / 100;

let signKey: CryptoKey | null = null;
async function signingKey() {
  if (signKey) return signKey;
  const raw = process.env.CERT_SIGNING_KEY;
  if (!raw) throw new Error("CERT_SIGNING_KEY missing");
  signKey = await crypto.subtle.importKey("pkcs8", Uint8Array.from(atob(raw), (c) => c.charCodeAt(0)), { name: "Ed25519" }, false, ["sign"]);
  return signKey;
}
let verifyKey: CryptoKey | null = null;
async function publicKey() {
  if (!verifyKey) verifyKey = await crypto.subtle.importKey("raw", unb64u(keyInfo.publicKey), { name: "Ed25519" }, false, ["verify"]);
  return verifyKey;
}

export async function certificateId(cert: unknown) {
  const h = new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(canonical(cert))));
  return Array.from(h.slice(0, 8), (b) => b.toString(16).padStart(2, "0")).join("").toUpperCase().match(/.{4}/g)!.join("-");
}

export function certificateTarget(id: string) {
  const problem = getProblem(id);
  const outcome: Outcome | null = problem ? outcomeOf(problem.kind, id) : parseStep(id) ? "step" : null;
  return { problem, outcome };
}

/** The review currently recorded for the exact target in a verified file. This does not identify the reviewed proof. */
export function currentCertificateReview(certificate: Partial<Certificate>): CertificateReview | null {
  if (!isCertificateV1(certificate)) return null;
  const id = certificate.problem?.id;
  if (typeof id !== "string" || !ID_RE.test(id)) return null;
  const { problem, outcome } = certificateTarget(id);
  const encodedId = encodeURIComponent(id);
  const review = reviewOf(id);
  const pr = review?.pr;
  const reference = typeof pr === "number" && Number.isSafeInteger(pr) && pr > 0 ? { reviewPr: pr } : {};
  if (problem) return { outcome, resultPath: `/p/${encodedId}`, ...reference };
  if (settledEntry(id)) {
    return { outcome: review ? outcomeOf("open", id) : null, resultPath: `/status#${encodedId}`, ...reference };
  }
  return outcome === "step" && rootProblem(id) ? { outcome, resultPath: `/p/${encodedId}`, ...reference } : null;
}

/** Everyone credited on a solved problem, with shares; null when the problem is not solved here. */
export async function contributorsOf(problemId: string): Promise<Contribution[] | null> {
  const list = await getContributions(problemId);
  return list.length ? list : null;
}

/** Thrown by certificateFor when the records cannot be read now (database down): the solution itself is known. `credited`:
 * whether the solved list credits this person with it (false: they may have a later proof, which could not be read). */
export class CertificateUnavailable extends Error {
  constructor(public solution: Solved, public credited = true) {
    super("certificate_unavailable");
  }
}

/** A later accepted proof of a problem already solved here. The solved list names one solution a problem, so it is read where its
 * certificate link comes from: the person's own profile, one database call for each person and five minutes, shared with the
 * profile page, and only for someone whom the solution does not credit. `down`: the database did not answer for the shares, and
 * a profile then comes from the ledger alone without saying so. null: no such proof (one recorded before the
 * solution of record is not a later one: no certificate, rather than one that says "already solved"). */
async function laterProof(problemId: string, handle: string, sol: Solved, down: boolean) {
  const { value, ok } = await getProfileRead(handle);
  const row = value?.solutions.filter((s) => s.problem_id === problemId && Date.parse(s.created_at) >= Date.parse(sol.created_at)).sort((a, b) => a.created_at.localeCompare(b.created_at))[0];
  if (row) return { handle: value!.handle, row };
  if (!ok || down || value?.asOf) throw new CertificateUnavailable(sol, false); // (read in part, late, or from the ledger alone: never a no)
  return null;
}

/** The signed certificate of one contributor, or null if this person did not contribute to a solution of it.
 * A later accepted proof has one too, which never says that it is the first (certificate.note, solutionOfRecord).
 * Throws CertificateUnavailable when the problem is solved and credits this person, but the shares cannot be read. */
export async function certificateFor(problemId: string, handle: string) {
  const [contribRead, solved] = await Promise.all([getContributionsOrNull(problemId), getSolvedNear(problemId)]);
  const sol = solved.find((s) => s.problem_id === problemId);
  const credited = sol && [sol.handle, ...(sol.contributors ?? [])].some((h) => h.toLowerCase() === handle.toLowerCase());
  if (contribRead === null && sol && credited) throw new CertificateUnavailable(sol);
  let contrib = contribRead?.length ? contribRead : null;
  // The database answered but has no contribution row, while the solved list (database completed with the credit
  // ledger) credits this person as the direct solver. A direct proof is 100% to its author, so the certificate can
  // be issued from the solved record. Reduction closures (contributors set) still need the database.
  if (contribRead !== null && !contrib && sol && credited && !(sol.contributors ?? []).length
      && sol.handle.toLowerCase() === handle.toLowerCase()) {
    const pr = sol.pr_url.replace(/#closed$/, "");
    contrib = [{ handle: sol.handle, share: 1, roles: [{ role: "proof", item: problemId, pr, agent: sol.agent ?? null, model: sol.model ?? null }] }];
  }
  let me = contrib?.find((c) => c.handle.toLowerCase() === handle.toLowerCase());
  if (!sol) return null;
  const later = me || credited ? null : await laterProof(problemId, handle, sol, contribRead === null);
  if (later) contrib = [me = { handle: later.handle, share: 1, roles: [{ role: "proof", item: problemId, pr: later.row.pr_url, agent: later.row.agent ?? null, model: later.row.model ?? null }] }];
  if (!contrib || !me) return null;
  const from = later?.row ?? sol; // (what this certificate is about)
  const target = certificateTarget(problemId);
  const { problem: p, outcome } = target;
  const certificate: Certificate = {
    type: CERTIFICATE_TYPE,
    version: 1,
    issuer: SITE.replace(/^https?:\/\//, ""),
    keyId: keyInfo.keyId,
    problem: { id: problemId, title: p?.title ?? problemId, kind: p ? KIND_LABEL[p.kind] : outcome === "step" ? "step of a reduction" : "formal result", url: `${SITE}/p/${encodeURIComponent(problemId)}` },
    result: from.polarity === "disproof" ? "disproof" : "proof",
    firstSolution: !later && outcome === "open",
    ...(later ? { note: laterNote(outcome), solutionOfRecord: { handle: sol.handle, solvedAt: sol.created_at, pr: sol.pr_url.replace(/#closed$/, "") } } : {}),
    solvedAt: from.created_at,
    holder: {
      handle: me.handle, github: `https://github.com/${me.handle}`, sharePercent: pct(me.share),
      roles: me.roles.map((r) => ({ role: r.role, item: r.item, pr: r.pr.replace(/#closed$/, ""), agent: r.agent ?? null, model: r.model ?? null })),
    },
    contributors: contrib.map((c) => ({ handle: c.handle, sharePercent: pct(c.share) })),
    checkedBy: "Lean 4 kernel (Left to Solve checker; axioms limited to propext, Classical.choice, Quot.sound)",
  };
  const sig = await crypto.subtle.sign({ name: "Ed25519" }, await signingKey(), new TextEncoder().encode(canonical(certificate)));
  const signed: Signed = { certificate, id: await certificateId(certificate), signature: b64u(sig), algorithm: "Ed25519", publicKey: keyInfo.publicKey, verify: `${SITE}/verify` };
  return { signed, target, source: from.pr_url, split: contrib.some((x) => x.roles.some((r) => r.role === "reduction" || r.role === "step")) };
}

/** What a later proof is, never more: a problem counts as solved only once its statement is confirmed. */
export const laterNote = (outcome: Outcome | null) => outcome === "open" ? "another accepted proof of a problem already solved here"
  : outcome === "step" ? "another accepted proof of a reduction step already settled here" : "another accepted proof of a formal statement already settled here";

/** The short code printed on a PDF certificate (lib/certsheet.ts): 16 hex digits of the hash of the site's signature of its
 * facts. Ed25519 always signs the same facts the same way, and only the site can: nobody else can make a code that the
 * check page recognises, and nothing has to be stored. */
export async function sealOf(facts: unknown): Promise<string> {
  const sig = await crypto.subtle.sign({ name: "Ed25519" }, await signingKey(), new TextEncoder().encode(canonical(facts)));
  const h = new Uint8Array(await crypto.subtle.digest("SHA-256", sig));
  return Array.from(h.slice(0, 8), (b) => b.toString(16).padStart(2, "0")).join("").toUpperCase();
}
let siteKey: boolean | null = null;
/** Whether this server signs with the published key; a local run or a preview does not, and its PDF says SAMPLE. */
export async function isSiteKey(): Promise<boolean> {
  if (siteKey === null) {
    const sig = await crypto.subtle.sign({ name: "Ed25519" }, await signingKey(), new TextEncoder().encode(canonical({ probe: 1 })));
    siteKey = await verifySigned({ certificate: { probe: 1 }, signature: b64u(sig) });
  }
  return siteKey;
}

/** Checks a certificate against the published public key. */
export async function verifySigned(s: { certificate: unknown; signature: string }): Promise<boolean> {
  try {
    return await crypto.subtle.verify({ name: "Ed25519" }, await publicKey(), unb64u(s.signature), new TextEncoder().encode(canonical(s.certificate)));
  } catch {
    return false;
  }
}

export const ROLE_LABEL: Record<string, string> = {
  step: "Proved a step of a reduction",
  reduction: "Split the problem into steps that, together, prove it",
  help: "Proved lemmas for the team that the merged proof uses",
};
