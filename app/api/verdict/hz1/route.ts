import { getProblem } from "@/lib/catalog";
import { json, guarded } from "@/lib/desk";
import { verdict2, registerReduction, getStepsStrict, logEvent } from "@/lib/db";
import { reductionHypotheses } from "@/lib/auditstatic";
import { pointsAtMerge } from "@/lib/points";
import { REDUCTION_FILE_RE, STEP_RE, reductionNamespace, reductionModule } from "@/lib/steps";
import { SITE } from "@/lib/site";
import { receiptUrl, sha256hex } from "@/lib/submitcore";
import { submitStore } from "@/lib/submitenv";
import { verifyWorkflowTokenFor } from "@/lib/ghoidc";
import { creditCandidates, verdict3 } from "@/lib/team";
import { stripComments, usedNotes } from "@/lib/snippet";
import { dbDown } from "@/lib/deskoffline";
import { prerequisiteOf } from "@/lib/prereq";
import { isShorter, normLen } from "@/lib/mainindex";
import {
  AUDIT_HOLD_DUE, HZ1_MAX_BATCH, decideHz1, parseHz1Envs, parseHz1Keys, verifyHz1, type Hz1Key, type Hz1Payload,
} from "@/lib/hz1verdict";

/**
 * hz1's signed verdicts (docs/hz1-verdict.md). Off unless OMA_HZ1_VERDICT is "1": then nothing is read and the
 * existing path (the batch job lands, /api/queue records the landing, /api/verdict credits it) is the only one.
 *
 * POST {verdicts: [envelope, ...]}: anyone may relay them (the runner, hz1 itself); only the signature counts. Each
 *   accepted verdict that passes the ledger's rules moves its CLAIMED receipt to 'accepted' (lib/submitstore.ts
 *   hz1Accept), before any GitHub commit. Its credit: held until the land audit passes (OMA_HZ1_CREDIT "held", the
 *   default), or recorded at once ("at_once"). Rejections are not taken here (the job reports them, /api/queue).
 * POST {action: "audit", oidc, results: [{seq, digest, outcome: "passed" | "mismatch"}]}: only from land-audit.yml on
 *   main. passed: the held credit is recorded (once per receipt); mismatch: the credit stays held for good. No path
 *   ever removes points: a credit recorded at once stays recorded whatever the audit says (the mismatch is reported).
 * POST {action: "retry_credits", oidc}: (land-audit.yml) the credits due that the ledger did not record yet (passed,
 *   or at once, and neither 'ok' nor 'refused'), up to 50, tried again.
 */
// the ledger's final answers (as tools/credit.sh treats them): the credit is 'refused', never tried again. Anything else
// (a step whose reduction is not registered yet, a statement not in the catalogue yet...) stays held and is tried again.
const FINAL_LEDGER_ERRORS = new Set(["not_a_proof", "unknown_problem", "bad_reduction"]);
let keysMem: { raw: string; keys: Map<string, Hz1Key> } | null = null;
async function hz1Keys(): Promise<Map<string, Hz1Key>> {
  const raw = process.env.OMA_HZ1_KEYS ?? "";
  if (keysMem?.raw !== raw) keysMem = { raw, keys: await parseHz1Keys(raw) };
  return keysMem.keys;
}
const creditMode = () => (process.env.OMA_HZ1_CREDIT === "at_once" ? "at_once" : "held");
type Store = NonNullable<ReturnType<typeof submitStore>>;

async function post(req: Request) {
  if (process.env.OMA_HZ1_VERDICT !== "1") return json({ error: "hz1_verdicts_off" }, 503);
  const b = await req.json().catch(() => null);
  if (!b || typeof b !== "object") return json({ error: "bad_request" }, 400);
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled" }, 503);
  if (b.action === "audit") return audit(b, store);
  if (b.action === "retry_credits") {
    if (!(await verifyWorkflowTokenFor(b.oidc, "land-audit.yml"))) return json({ error: "unauthorized" }, 401);
    const due = await store.hz1CreditDue(creditMode() === "at_once", 50);
    const results: Record<string, unknown>[] = [];
    for (const seq of due) results.push({ seq, ...(await creditIfDue(store, seq)) });
    return json({ results });
  }
  if (!Array.isArray(b.verdicts) || b.verdicts.length < 1 || b.verdicts.length > HZ1_MAX_BATCH) {
    return json({ error: "bad_request", hint: `send 1-${HZ1_MAX_BATCH} verdicts` }, 400);
  }
  const keys = await hz1Keys(), envs = parseHz1Envs(process.env.OMA_HZ1_ENVS ?? "");
  const results: Record<string, unknown>[] = [];
  for (const v of b.verdicts) results.push(await one(v, store, keys, envs));
  return json({ results });
}

async function one(v: unknown, store: Store, keys: Map<string, Hz1Key>, envs: ReturnType<typeof parseHz1Envs>): Promise<Record<string, unknown>> {
  const now = new Date();
  const ver = await verifyHz1(v, keys, envs, now.getTime());
  if ("error" in ver) return { ok: false, ...ver };
  const p = ver.payload;
  const base = { receipt: p.receipt, path: p.path, digest: ver.digest };
  if (p.verdict !== "accepted") return { ...base, ok: true, recorded: false, note: "rejections are reported by the job through /api/queue" };
  const prereq = prerequisite(p.path);
  // the cheap answers first, from D1 alone (a verdict relayed again, a receipt not claimed): the body is read only for
  // a decision that needs it
  const first = decideHz1(await store.hz1Read(p.receipt, p.path, p.sha256, prereq), p, ver.digest, 0, () => true);
  if (first.kind === "replay") return { ...base, ok: true, replay: true, ...(await creditIfDue(store, p.receipt)) };
  if (first.kind === "refuse" || (first.kind === "wait" && first.error === "not_claimed")) return { ...base, ok: false, error: first.error, ...(first.kind === "wait" ? { retry: true } : {}) };
  const rec = await store.receiptForCredit(p.receipt);
  if (!rec) return { ...base, ok: false, error: "no_such_receipt" };
  if (rec.bodyUnavailable) return { ...base, ok: false, error: "body_unavailable", retry: true };
  // the site's own bytes, hashed again: the verdict counts only for the bytes the site received
  if ((await sha256hex(rec.content)) !== p.sha256) return { ...base, ok: false, error: "receipt_mismatch" };
  const len = normLen(rec.content);
  for (let attempt = 0; attempt < 3; attempt++) {
    const read = await store.hz1Read(p.receipt, p.path, p.sha256, prereq);
    const d = decideHz1(read, p, ver.digest, len, isShorter);
    if (d.kind === "replay") return { ...base, ok: true, replay: true, ...(await creditIfDue(store, p.receipt)) };
    if (d.kind === "wait") return { ...base, ok: false, error: d.error, retry: true };
    if (d.kind === "refuse") return { ...base, ok: false, error: d.error };
    if (d.kind === "reject") {
      await store.hz1Reject(p.receipt, d.reason, now);
      return { ...base, ok: false, error: d.error, rejected: d.reason };
    }
    const held = creditMode() === "held";
    const r = await store.hz1Accept({
      seq: p.receipt, path: p.path, sha256: p.sha256, normLen: len, prereq, kind: d.replacing ? "shorter" : "added",
      kid: ver.kid, digest: ver.digest, main: p.main, env: JSON.stringify(p.env), job: p.job, timings: timings(p),
      expectHead: d.expectHead, credit: held ? "held" : "owed", due: held ? AUDIT_HOLD_DUE : null,
    }, now);
    if (r === "conflict") continue;   // the path moved meanwhile: read and decide again
    return { ...base, ok: true, accepted: true, kind: d.replacing ? "shorter" : "added", ...(await creditIfDue(store, p.receipt)) };
  }
  return { ...base, ok: false, error: "busy_path", retry: true };
}

const timings = (p: Hz1Payload) => JSON.stringify({ started_at: p.started_at, finished_at: p.finished_at, elapsed_ms: p.elapsed_ms,
  ...(p.queue_ms !== undefined ? { queue_ms: p.queue_ms } : {}), issued_at: p.issued_at });

/** lib/prereq.ts prerequisiteOf, except a catalogue problem's statement (the catalogue's own, never a file to wait for). */
function prerequisite(path: string): string | null {
  const pre = prerequisiteOf(path);
  const m = pre?.match(/^statements\/(.+)\.lean$/);
  if (m) { const pr = getProblem(m[1]); if (pr && pr.kind !== "unformalized") return null; }
  return pre;
}

/** The credit, if now is its time: at once (OMA_HZ1_CREDIT "at_once"), or once the land audit passed. */
async function creditIfDue(store: Store, seq: number): Promise<Record<string, unknown>> {
  const x = await store.hz1ForCredit(seq);
  if (!x) return { credit: "unknown" };
  if (x.credit === "ok" || x.credit === "refused") return { credit: x.credit };
  if (x.audit === "mismatch") return { credit: "held", audit: "mismatch" };
  if (x.audit !== "passed" && creditMode() !== "at_once") return { credit: "held", audit: x.audit };
  if (x.bodyUnavailable) return { credit: x.credit, retry: true };
  let body: Record<string, unknown>;
  try {
    body = await ledgerCredit(x);
  } catch (e) {
    console.error("hz1 credit", seq, e);
    return { credit: x.credit, retry: true };
  }
  if (!body.error) { await store.hz1Credited(seq, "ok", new Date()); return { credit: "ok" }; }
  if (FINAL_LEDGER_ERRORS.has(String(body.error))) { await store.hz1Credited(seq, "refused", new Date()); return { credit: "refused", error: body.error }; }
  return { credit: x.credit, error: body.error, retry: true };
}

async function audit(b: Record<string, unknown>, store: Store) {
  if (!(await verifyWorkflowTokenFor(b.oidc, "land-audit.yml"))) return json({ error: "unauthorized" }, 401);
  if (!Array.isArray(b.results) || b.results.length < 1 || b.results.length > HZ1_MAX_BATCH) return json({ error: "bad_request" }, 400);
  const items: { seq: number; digest: string; outcome: "passed" | "mismatch" }[] = [];
  for (const r of b.results as Record<string, unknown>[]) {
    if (!r || !Number.isSafeInteger(r.seq) || (r.seq as number) <= 0 || typeof r.digest !== "string" || !/^[0-9a-f]{64}$/.test(r.digest)
      || (r.outcome !== "passed" && r.outcome !== "mismatch")) return json({ error: "bad_request" }, 400);
    items.push({ seq: r.seq as number, digest: r.digest, outcome: r.outcome });
  }
  const rows = await store.hz1Audit(items, new Date());
  const results: Record<string, unknown>[] = [];
  for (const r of rows) {
    if (!r.found) { results.push({ seq: r.seq, ok: false, error: "no_such_verdict" }); continue; }
    results.push({ seq: r.seq, ok: true, audit: r.audit, ...(r.audit === "passed" ? await creditIfDue(store, r.seq) : { credit: r.credit }) });
  }
  return json({ results });
}

/**
 * The ledger's credit of one accepted receipt, from the site's own bytes (no GitHub read): the same records the
 * verdict route writes for a landed one (app/api/verdict/route.ts), under the receipt's link, scored at acceptance.
 * Each is keyed by that link in the ledger (oma_verdict2 upserts by pr_url), and the receipt's credit becomes 'ok' once
 * recorded, so a receipt is credited once.
 */
async function ledgerCredit(x: NonNullable<Awaited<ReturnType<Store["hz1ForCredit"]>>>): Promise<Record<string, unknown>> {
  const url = receiptUrl(SITE, x.seq, x.path), handle = x.handle.slice(0, 39), src = x.content;
  const at = Date.parse(x.acceptedAt), opened = x.receivedAt;
  const stm = x.path.match(/^statements\/([^/]+)\.lean$/);
  if (stm) {
    const sp = getProblem(stm[1]);
    return sp ? (await logEvent("formalized", sp.id, handle, url)) as Record<string, unknown> : { error: "unknown_problem" };
  }
  const id = x.path.match(/^proofs\/([^/]+)\.lean$/)?.[1] ?? "";
  if (id && x.kind === "shorter") return (await logEvent("shorter", id, handle, url)) as Record<string, unknown>;
  const red = x.path.match(REDUCTION_FILE_RE);
  if (red) {
    const target = red[1], rid = `${target}.R${red[2]}`;
    const parent = getProblem(target);
    const step = parent ? null : (await getStepsStrict(target)).find((s) => s.id === target);
    if (!parent && !step) return { error: "unknown_target" };
    const statements = reductionHypotheses(src, reductionNamespace(rid));
    if (statements.length < 2 || statements.length > 4) return { error: "bad_reduction" };
    const points = parent ? pointsAtMerge(parent, at, opened) : step!.points;
    return (await registerReduction({ id: rid, problem: target, handle, pr: url, module: reductionModule(rid), statements, points })) as Record<string, unknown>;
  }
  if (!id) return { error: "not_a_proof" };
  const polarity = /\btheorem\s+OMA\.disproof\b/.test(stripComments(src).code) ? "disproof" : "proof";
  const p = getProblem(id);
  let points: number;
  if (p && p.kind === "unformalized") return { error: "not_formalized_yet" };
  if (p) points = pointsAtMerge(p, at, opened);
  else if (STEP_RE.test(id)) {
    const s = (await getStepsStrict(id)).find((s) => s.id === id);
    if (!s) return { error: "unknown_step" };
    points = s.points;
  } else return { error: "unknown_problem" };
  const body = `Agent: ${x.agent}\nModel: ${x.model}`;
  const agent = x.agent.slice(0, 80) || null, model = x.model.slice(0, 80) || null;
  let helps: number[] = [];
  try {
    const cands = await creditCandidates(id, opened);
    helps = cands?.length ? usedNotes(src, body, cands) : [];
  } catch (e) {
    if (dbDown(e)) throw e;
  }
  if (helps.length) {
    try {
      return (await verdict3({ problem: id, handle, pr: url, verdict: "accepted", polarity, agent, model, points, helps, before: opened })) as Record<string, unknown>;
    } catch (e) {
      if (dbDown(e)) throw e;
    }
  }
  return (await verdict2({ problem: id, handle, pr: url, verdict: "accepted", polarity, agent, model, points })) as Record<string, unknown>;
}

export const POST = guarded(post);
