import { acceptUnmirroredExist, ensureAcceptSchema } from "@/lib/acceptshadow";

/**
 * Whether receipts credited at acceptance (state 'accepted', lib/acceptshadow.ts) may exist and must hold their paths as
 * landed ones until mirrored (the earliest view: GET /api/queue?view=earliest and /api/desk/taken; the claim's hold):
 * OMA_ACCEPT_CREDIT or OMA_ACCEPT_KILL on, or any such receipt whose mirror is not done (review P1-3: the holds once
 * went through acceptShadowEnv, null with SHADOW and CREDIT off, so the documented rollback, CREDIT 0, KILL 1, SHADOW
 * 0, dropped them all). Whatever OMA_ACCEPT_SHADOW says. The settings (lib/acceptenv.ts) are loaded only here; not
 * loadable or no binding: false (as today). With the table ensured (the holds read it).
 */
export async function acceptHolds(): Promise<boolean> {
  let a: typeof import("@/lib/acceptenv") | null = null;
  try { a = await import("@/lib/acceptenv"); } catch { a = null; }
  const h = a?.acceptHoldsEnv() ?? null;
  if (!h) return false;
  if (!(h.credit || h.kill || (await acceptUnmirroredExist(h.db)))) return false;
  await ensureAcceptSchema(h.db);
  return true;
}
