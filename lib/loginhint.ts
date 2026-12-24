/**
 * The header is part of pages shared by everyone (the page cache), so the server cannot write "My page" in it for one person, and the
 * session cookie cannot be read by a script (HttpOnly). This second cookie holds "1" and nothing else: the browser itself then shows
 * "My page" instead of "Log in". Set by components/SignedIn.tsx, cleared by it and by /api/auth/logout. It opens nothing: whoever
 * sets it by hand sees a link to a page that asks them to log in.
 */
export const HINT_COOKIE = "lts_in";
/** Runs before the links are drawn, so nobody sees "Log in" turn into "My page". */
export const HINT_SCRIPT = `try{if(/(?:^|; )${HINT_COOKIE}=1(?:;|$)/.test(document.cookie))document.documentElement.setAttribute("data-in","")}catch(e){}`;
/** For as long as a login lasts (lib/authcore.ts SESSION_TTL_S, not imported: this file goes to the browser). */
export const HINT_TTL_S = 7 * 86_400;
export const hintCookie = (on: boolean) => `${HINT_COOKIE}=${on ? 1 : ""}; Path=/; Max-Age=${on ? HINT_TTL_S : 0}; Secure; SameSite=Lax`;
