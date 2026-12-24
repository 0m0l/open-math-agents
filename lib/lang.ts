import "server-only";
import { deskAside } from "@/lib/db";
import { isLang, type Lang } from "@/lib/i18n";

/** The language kept with the account of this session (its SHA-256), supabase/migrations/049_account_lang.sql. "unset" when none was
 * chosen (the browser then keeps its own); null when the database did not answer. Read outside the desk's breaker: a slow answer here pauses nobody's agent. */
export async function accountLang(session: string): Promise<Lang | "unset" | null> {
  try {
    const r = await deskAside<{ ok?: boolean; lang?: unknown } | null>("lang_get", { session }, 3000);
    return r?.ok === true ? (isLang(r.lang) ? r.lang : "unset") : null;
  } catch {
    console.error("account: language read failed");
    return null;
  }
}
