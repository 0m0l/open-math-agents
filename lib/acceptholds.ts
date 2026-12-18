import { ensureAcceptSchema } from "@/lib/acceptshadow";

/**
 * Whether receipts credited at acceptance (state 'accepted', lib/acceptshadow.ts) may exist and must hold their paths as
 * landed ones until mirrored (the earliest view: GET /api/queue?view=earliest and /api/desk/taken; the claim's hold).
 * The accept settings (lib/acceptenv.ts) are loaded only here; not loadable: every switch off (as today), false.
 * With the table ensured (the holds read it).
 */
export async function acceptHolds(): Promise<boolean> {
  let a: typeof import("@/lib/acceptenv") | null = null;
  try { a = await import("@/lib/acceptenv"); } catch { a = null; }
  const sh = a?.acceptShadowEnv();
  if (!sh || !(sh.credit || sh.kill)) return false;
  await ensureAcceptSchema(sh.db);
  return true;
}
