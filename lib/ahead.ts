/** Fetches a page a little before the click (NEXT_PUBLIC_AHEAD=1 at build, off by default): the click then finds the answer in the
 * browser, or on its way. The request is the one the click would send, so the Worker answers it from its page cache (worker/entry.ts
 * rscRoute), and the click does not send it again (vinext keeps it 30 seconds).
 *
 * - The menu's pages (MENU below): when the pointer has rested on the link for REST ms, or a finger for TOUCH ms without scrolling.
 *   One copy of each is stored in every data centre, so a link that is not clicked in the end costs a cache read, not a render.
 * - A problem or a profile: only when the mouse button goes down. There are tens of thousands of them, mostly not stored, and
 *   pointing at a list must not have them rendered.
 * Never a page of one person (/account, /login, /submit, /c), a search, or a page that must be fresh to the minute
 * (/live/status, /live/queue, /track). */
export const AHEAD = process.env.NEXT_PUBLIC_AHEAD === "1";
export const REST = 80, TOUCH = 40;
const MENU = /^\/(solved|board|contributors|graveyard|prizes|programs|research|calendar|live(\/(labs|tokens|countries))?|status|join|faq|about|impact|map|papers(\/how)?|letters|news|sponsors|support|biology|cs|chemistry)$/;
const ONE = /^\/(p|a)\/[^/]+$/;

type Spot = { origin: string; pathname: string };
/** How to fetch this link ahead: "menu" (on hover), "one" (on the mouse button), or null (never). */
export function aheadKind(a: { href: string; target?: string; download?: string }, here: Spot): "menu" | "one" | null {
  if (!a.href || a.download || (a.target && a.target !== "_self")) return null;
  let u: URL;
  try { u = new URL(a.href); } catch { return null; }
  if (u.origin !== here.origin || u.search || u.hash || u.pathname === here.pathname) return null;
  return MENU.test(u.pathname) ? "menu" : ONE.test(u.pathname) ? "one" : null;
}

/** Listens on the document; returns what stops it. */
export function startAhead(fetchPage: (path: string) => void): () => void {
  if ((navigator as { connection?: { saveData?: boolean } }).connection?.saveData) return () => {};
  let timer = 0, on: Element | null = null;
  const link = (e: Event) => (e.target as Element | null)?.closest?.("a[href]") as HTMLAnchorElement | null;
  const drop = () => { clearTimeout(timer); on = null; };
  const wait = (a: HTMLAnchorElement, ms: number) => {
    drop();
    if (aheadKind(a, location) !== "menu") return;
    on = a;
    timer = window.setTimeout(() => fetchPage(new URL(a.href).pathname), ms);
  };
  const over = (e: PointerEvent) => {
    if (e.pointerType !== "mouse") return;
    const a = link(e);
    if (a !== on) { if (a) wait(a, REST); else drop(); }
  };
  const down = (e: PointerEvent) => {
    const a = link(e);
    if (!a) return;
    if (e.pointerType !== "mouse") wait(a, TOUCH);
    else if (e.button === 0 && !e.metaKey && !e.ctrlKey && !e.shiftKey && !e.altKey && aheadKind(a, location)) {
      drop();
      fetchPage(new URL(a.href).pathname);
    }
  };
  document.addEventListener("pointerover", over, { passive: true });
  document.addEventListener("pointerdown", down, { passive: true });
  document.addEventListener("pointercancel", drop, { passive: true });
  return () => {
    drop();
    document.removeEventListener("pointerover", over);
    document.removeEventListener("pointerdown", down);
    document.removeEventListener("pointercancel", drop);
  };
}
