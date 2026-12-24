import { VOTE_FIELDS } from "@/lib/votefields";

/**
 * Which three fields the home page shows (components/VoteHome.tsx, VoteHomeCards.tsx). Pure and client-safe, but it brings the whole list
 * (about 5 KB compressed): a browser loads it only when the block is near.
 *
 * Every field gets the same chance. The page itself is one page for everybody: its three are those of the hour, and each field has 3
 * hours out of 100. A browser then draws its own: a starting place and a step, both by chance, and goes three fields further at each
 * visit. A step without a common divisor with the length of the list meets every field once before it meets one again.
 */
export type Card = { id: string; name: string; ask: string };
export const THREE = 3;
/** Where the browser keeps its place: "next.step.length". Three numbers, never sent. */
export const PLACE_KEY = "lts-vote-next";

const card = ({ id, name, ask }: Card): Card => ({ id, name, ask });
const cards = (at: number, step: number) => Array.from({ length: THREE }, (_, i) => card(VOTE_FIELDS[(at + i * step) % VOTE_FIELDS.length]));
const prime = (a: number, n: number): boolean => (n === 0 ? a === 1 : prime(n, a % n));
const stepsOf = (n: number) => Array.from({ length: n }, (_, k) => k).filter((k) => k > 0 && prime(k, n));

/** The three of an hour (hours since 1970). */
export function threeOfHour(hour: number): Card[] {
  const n = VOTE_FIELDS.length, steps = stepsOf(n), step = steps[Math.floor(steps.length * 0.37)];
  return cards((hour * THREE * step) % n, step);
}

/** The next three of a browser, and what it has to keep. kept: from the last time, or null; anything else than a place starts again. */
export function nextThree(kept: string | null, random: () => number = Math.random): { three: Card[]; keep: string } {
  const n = VOTE_FIELDS.length, m = /^(\d{1,4})\.(\d{1,4})\.(\d{1,4})$/.exec(kept ?? ""), steps = stepsOf(n);
  const known = m !== null && Number(m[3]) === n && Number(m[1]) < n && steps.includes(Number(m[2]));
  const at = known ? Number(m[1]) : Math.floor(random() * n), step = known ? Number(m[2]) : steps[Math.floor(random() * steps.length)];
  return { three: cards(at, step), keep: `${(at + THREE * step) % n}.${step}.${n}` };
}

/** The same three again, by their names (after a login), or null when one is no longer in the list. */
export function theseThree(ids: readonly string[]): Card[] | null {
  const three = ids.flatMap((id) => VOTE_FIELDS.filter((f) => f.id === id).map(card));
  return three.length === THREE && new Set(ids).size === THREE ? three : null;
}
