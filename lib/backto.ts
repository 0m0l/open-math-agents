/**
 * Back to the page where somebody pressed "Follow" without being logged in. The page is kept in this tab only (sessionStorage), for the
 * 15 minutes a login may take, and used once: the login itself knows nothing of it, and no address carries it, so no link
 * can send anybody anywhere. Every other login ends on the person's own page, as before.
 */
const KEY = "lts-back", KEEP_MS = 15 * 60_000;
/** Where a login ends (lib/accounthome.ts). With something in the address, that page has something to say: it stays. */
const ENDS = ["/account", "/account/work", "/account/settings"];

export const samePage = (v: unknown): v is string => typeof v === "string" && /^\/(?![/\\])[^\s\\]*$/.test(v) && !/^\/(?:login|account|api)(?:[/?#]|$)/.test(v);

export function rememberPage(): void {
  try { sessionStorage.setItem(KEY, JSON.stringify({ to: location.pathname + location.search + location.hash, at: Date.now() })); } catch { /* the login then ends on the person's page */ }
}

let leaving = false;
/** Whether goBack is leaving this page: nothing should reload it meanwhile. */
export const isLeaving = () => leaving;
/** On the pages a login ends on, once it is known that somebody is there. first: what this browser must have before it leaves. */
export function goBack(first: () => Promise<void> = async () => undefined): void {
  try {
    if (!ENDS.includes(location.pathname) || location.search) return;
    const kept = JSON.parse(sessionStorage.getItem(KEY) ?? "null") as { to?: unknown; at?: unknown } | null;
    if (!kept) return;
    sessionStorage.removeItem(KEY);
    if (!samePage(kept.to) || !(Date.now() - Number(kept.at) < KEEP_MS)) return;
    const to = kept.to;
    leaving = true;
    void first().catch(() => undefined).then(() => location.replace(to));
  } catch { /* stay here */ }
}
