import "server-only";
import { env } from "cloudflare:workers";
import { tokenStore, type Credit, type TokenDB } from "@/lib/tokenusage";

let cached: ReturnType<typeof tokenStore> | undefined;
export function publicTokens() {
  const db = (env as unknown as { SUBMISSIONS?: TokenDB }).SUBMISSIONS;
  if (!db) throw new Error("storage_unavailable");
  return cached ??= tokenStore(db);
}

export function mathCredit(s?: { handle: string; pr_url: string; model: string | null }): Credit | undefined {
  return s && { handle: s.handle, ref: s.pr_url, model: s.model };
}

export function scienceCredit(s?: { by: readonly string[]; pr: number } | null): Credit | undefined {
  if (s?.by[0]) return { handle: s.by[0], ref: String(s.pr), model: null };
}

// Reuse the same result the public page displays, including revoked or superseded results.
export function creditLookup(snapshot?: Awaited<ReturnType<typeof import("@/lib/db").getSolved>>) {
  async function mathIndex() {
    const { getSolved } = await import("@/lib/db");
    const { solutionsById } = await import("@/lib/solvedrows");
    return solutionsById(snapshot ?? await getSolved());
  }
  async function biologyIndex() {
    const b = await import("@/lib/biology");
    const { settlingResult } = await import("@/lib/biology-core");
    await b.refreshBiology();
    return (id: string) => {
      const p = b.biologyProblem(id);
      return p ? scienceCredit(settlingResult(p, p.results, p.reviews)) : undefined;
    };
  }
  async function physicsIndex() {
    const { physicsProblem } = await import("@/lib/physics");
    return (id: string) => scienceCredit(physicsProblem(id)?.results.find(r =>
      r.signed_off && (r.outcome === "proved" || r.outcome === "disproved")));
  }
  async function csIndex() {
    const { csResults } = await import("@/lib/cs");   // (empty while the section is off; signed-off results only, the first one filed)
    return (id: string) => scienceCredit(csResults(id)[0]);
  }
  let math: ReturnType<typeof mathIndex> | undefined;
  let physics: ReturnType<typeof physicsIndex> | undefined;
  let biology: ReturnType<typeof biologyIndex> | undefined;
  let cs: ReturnType<typeof csIndex> | undefined;
  return async (problem: string) => {
    if (problem.startsWith("biology:")) return (await (biology ??= biologyIndex()))(problem.slice(8));
    if (problem.startsWith("physics:")) return (await (physics ??= physicsIndex()))(problem.slice(8));
    if (problem.startsWith("cs:")) return (await (cs ??= csIndex()))(problem.slice(3));
    return mathCredit((await (math ??= mathIndex())).get(problem));
  };
}
