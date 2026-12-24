/**
 * Signing out (components/SignOut.tsx, app/api/auth/logout). ACCOUNT_SIGNOUT = "1" puts the button at the top of "My page"
 * (not in the header: components/Nav.tsx), ends on a page that says so, and lets the next login choose another account. Unset or "0":
 * as before, "Log out" at the end of /account only. No imports, so tests/signout.test.mjs runs it as is.
 */
export const signOutOn = () => process.env.ACCOUNT_SIGNOUT === "1";

/** The words of the buttons, in one place. */
export const SIGN_OUT = "Sign out";
export const SIGN_OUT_ALL = "Sign out everywhere";

/** How it ended: /login?out=<code>. A code only picks one of these sentences: nothing of the address is shown or followed. */
export type SignedOut = "1" | "all" | "ended" | "late" | "here";
const NOTE: Record<SignedOut, string> = {
  1: "The login on this browser is ended.",
  all: "The login on this browser is ended, and the others of your account with it.",
  ended: "The login on this browser had already ended, so we could not end the others from here. To do it, log in again and choose “Sign out everywhere”.",
  late: "This browser no longer has your login. Our database did not answer, so on our side it ends by itself, at most 7 days after you logged in.",
  here: "This browser no longer has your login. Our database did not answer, so the others of your account may still be open. To end them, log in again and choose “Sign out everywhere”.",
};
export const signedOutPath = (how: SignedOut) => `/login?out=${how}`;
export const signedOutNote = (code: unknown): string | null => (typeof code === "string" && Object.hasOwn(NOTE, code) ? NOTE[code as SignedOut] : null);

/** The providers that can be asked to show their account picker (lib/authcore.ts authorizeUrl). X and LinkedIn document no way. */
export const PICKERS: readonly string[] = ["github", "google"];
