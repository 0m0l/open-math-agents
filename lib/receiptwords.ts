import { N, tx } from "@/lib/i18n";

const STATES: Record<string, string> = { received: N("received⟨receipt⟩"), queued: N("queued⟨receipt⟩"), landed: N("landed⟨receipt⟩"), rejected: N("rejected⟨receipt⟩"), quarantined: N("quarantined⟨receipt⟩") };
/** The state of a site receipt (lib/submitstore.ts), as the props of its element. One that is not here stays in English. */
export const receiptState = (s: string) => tx(STATES[s] ?? s);

/** What lib/track.ts status() and lib/queueplace.ts kindOf() answer, for the {word} of /track. */
export const TRACK_WORDS = [N("Recorded"), N("Waiting for a check"), N("Checking"), N("Awaiting verdict"), N("Manual review"), N("Rejected"), N("Checker fault"), N("Check complete"), N("Merged"),
  N("Merged · ledger entry published"), N("Conflicting listings"), N("Listed open"), N("Unknown"), N("Status unavailable"), N("Type unknown"), N("proof"), N("disproof"), N("statement"), N("reduction"), N("step"), N("batch")];
