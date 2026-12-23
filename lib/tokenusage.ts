import { HANDLE_RE, keyType, parseSshSig, sameBytes, verifySshSig, type KeyLookup } from "@/lib/submitcore";

export type Credit = { handle: string; ref: string; model: string | null };
export type Report = { problem: string; handle: string; model: string; input: number; output: number; at: number };
export type SavedReport = Report & { ref: string };
export const NS = "lefttosolve-tokens";
const valid = (n: unknown) => typeof n === "number" && Number.isSafeInteger(n) && n >= 0 && n <= 1_000_000_000;

// No prompts, API keys, leases, attempt logs or anonymous telemetry enter the public report.
export async function signedReport(body: unknown, keys: KeyLookup, now: number): Promise<Report | { error: string; status: number }> {
  const fail = (error: string, status = 400) => ({ error, status });
  if (!body || typeof body !== "object") return fail("bad_request");
  const { manifest, signature } = body as Record<string, unknown>;
  if (typeof manifest !== "string" || manifest.length > 1200 || typeof signature !== "string") return fail("bad_request");
  let d: Report;
  try { d = JSON.parse(manifest); } catch { return fail("bad_manifest"); }
  if (!d || typeof d !== "object" || Object.keys(d).sort().join() !== "at,handle,input,model,output,problem" ||
      typeof d.handle !== "string" || !HANDLE_RE.test(d.handle) ||
      typeof d.problem !== "string" || !/^(?:(?:physics|biology|cs):)?[a-zA-Z0-9_][a-zA-Z0-9_.'-]{0,299}$/.test(d.problem) || (d.problem.startsWith("cs:") && process.env.NEXT_PUBLIC_CS !== "1") ||
      typeof d.model !== "string" || !/^[a-zA-Z0-9][a-zA-Z0-9_.:/@+-]{0,79}$/.test(d.model) ||
      /^(?:sk-|ghp_|github_pat_|hf_|unknown$)/i.test(d.model) ||
      !valid(d.input) || !valid(d.output) || (d.model === "withdraw") !== (d.input + d.output === 0) ||
      !Number.isSafeInteger(d.at) || Math.abs(d.at - now) > 900000) return fail("bad_manifest");
  let sig;
  try {
    sig = parseSshSig(signature);
    if (sig.namespace !== NS || keyType(sig.publicKey).startsWith("sk-") || sig.sigFormat.startsWith("sk-") ||
        !await verifySshSig(sig, new TextEncoder().encode(manifest), NS)) return fail("bad_signature", 401);
  } catch { return fail("bad_signature", 401); }
  const known = await keys(d.handle, true);
  if (!known) return fail("keys_unavailable", 503);
  if (!known.some(k => sameBytes(k, sig.publicKey))) return fail("key_not_on_github", 401);
  return { ...d, handle: d.handle.toLowerCase() };
}

export function accepts(c: Credit | undefined, r: Report) {
  return !!c && !!c.ref && c.handle.toLowerCase() === r.handle &&
    (!c.model || c.model.trim().toLowerCase() === "unknown" || c.model.trim().toLowerCase() === r.model.toLowerCase());
}
export function matches(c: Credit | undefined, r: SavedReport) {
  return r.model !== "withdraw" && c?.ref === r.ref && accepts(c, r);
}

export type TokenDB = {
  prepare(sql: string): { bind(...args: (string | number)[]): {
    all<T>(): Promise<{ results: T[] }>; run(): Promise<{ meta: { changes: number } }>;
  }; run(): Promise<unknown> };
};
// One current total per author and problem. Keep a tombstone so a replay cannot undo a withdrawal.
export function tokenStore(db: TokenDB) {
  const schema = "CREATE TABLE IF NOT EXISTS public_tokens_v1 (problem TEXT, handle TEXT, ref TEXT NOT NULL, model TEXT NOT NULL, input INTEGER NOT NULL, output INTEGER NOT NULL, at INTEGER NOT NULL, PRIMARY KEY(problem,handle)) WITHOUT ROWID";
  let ready = false;
  async function init() {
    if (!ready) { await db.prepare(schema).run(); ready = true; }
  }
  return {
    async put(r: Report, ref: string) {
      await init();
      const stmt = r.model === "withdraw"
        ? db.prepare("UPDATE public_tokens_v1 SET model='withdraw',input=0,output=0,at=? WHERE problem=? AND handle=? AND at<?").bind(r.at, r.problem, r.handle, r.at)
        : db.prepare("INSERT INTO public_tokens_v1(problem,handle,ref,model,input,output,at) VALUES (?,?,?,?,?,?,?) ON CONFLICT(problem,handle) DO UPDATE SET ref=excluded.ref, model=excluded.model,input=excluded.input,output=excluded.output,at=excluded.at WHERE excluded.at>public_tokens_v1.at")
            .bind(r.problem, r.handle, ref, r.model, r.input, r.output, r.at);
      return (await stmt.run()).meta.changes === 1;
    },
    async one(problem: string, credit: Credit) {
      await init();
      const { results } = await db.prepare("SELECT * FROM public_tokens_v1 WHERE problem=? AND handle=?")
        .bind(problem, credit.handle.toLowerCase()).all<SavedReport>();
      return results[0] && matches(credit, results[0]) ? results[0] : null;
    },
    async *pages() {
      await init();
      let problem = "", handle = "";
      for (;;) {
        const { results }: { results: SavedReport[] } = await db.prepare("SELECT * FROM public_tokens_v1 WHERE (problem,handle)>(?,?) AND model!='withdraw' ORDER BY problem,handle LIMIT 1000")
          .bind(problem, handle).all<SavedReport>();
        yield results;
        if (results.length < 1000) break;
        ({problem, handle} = results[results.length - 1]);
      }
    },
  };
}

export function summarize(reports: SavedReport[]) {
  const groups = new Map<string, number[]>();
  const seen = new Set<string>();
  for (const r of reports) {
    if (seen.has(r.problem) || r.model === "withdraw") continue;
    seen.add(r.problem);
    const key = r.model.toLowerCase();
    const group = groups.get(key) ?? [];
    group.push(r.input + r.output);
    groups.set(key, group);
  }
  return Array.from(groups, ([model, values]) => {
    values.sort((a, b) => a - b);
    const count = values.length;
    const median = (values[Math.floor((count - 1) / 2)] + values[Math.floor(count / 2)]) / 2;
    return { model, count, median, mean: Math.round(values.reduce((a, b) => a + b, 0) / count),
      min: values[0], max: values[count - 1] };
  }).sort((a, b) => b.count - a.count || a.model.localeCompare(b.model));
}
