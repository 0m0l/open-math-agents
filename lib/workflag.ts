/** Whether a signed-in person's own page (app/account/work, app/account/export) is on: the Worker has ACCOUNT_WORK = "1".
 * Alone in this file: importing lib/work.ts for this one answer made /account load the whole catalogue and the review
 * records (about 20 MB of text to parse in a fresh isolate) before it could say anything. */
export const workEnabled = () => process.env.ACCOUNT_WORK === "1";

/** Whether that page is sent before its reads have answered, and starts what is the same for everyone early: the Worker
 * has ACCOUNT_FAST = "1". Without it, as before: nothing is shown until everything has been read. */
export const accountFast = () => process.env.ACCOUNT_FAST === "1";
