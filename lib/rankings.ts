import "server-only";
import { env as cfEnv } from "cloudflare:workers";
import { getLabsCopy, getLiveCopy, getSolved, liveCopyOn } from "@/lib/db";
import { getProblem } from "@/lib/catalog";
import { outcomeOf } from "@/lib/outcome";
import { cachedJSON, inBackground, sharedCopy } from "@/lib/edgecache";
import { countryRankingOf, personCounts, type LabRanking, type CountryRanking } from "@/lib/rankcore";
import { toLabRanking, type LabsReport } from "@/lib/labstats";
import { countryStore, type CountryKV } from "@/lib/ghcountry";
import { COUNTRY_NAMES } from "@/lib/country";
import { workerSecret } from "@/lib/supporters";
import { countryDeclarations } from "@/lib/countryenv";
import optoutList from "@/content/country_optout.json";

/**
 * The labs and countries rankings (/live, /live/labs, /labs, /live/countries). Labs: one small report for the whole network, made by the
 * minute job from the solved list it has in hand, about every 10 minutes (lib/db.ts renewLedgerMerges); a page only reads the last one.
 * Countries: computed from the merged solved list the site already keeps (lib/db.ts getSolved), one per data centre per 10 minutes, served
 * stale while the next one runs in the background, so a render never waits for it; with LIVE_COPY from each person's counts in the minute
 * job's small copy instead (lib/livecopy.ts), whatever its age, and no render reads the solved list.
 */
const outcome = (id: string) => outcomeOf(getProblem(id)?.kind, id);

/** The figures of /live/labs (lib/labstats.ts): the last copy the minute job made, whatever its age (`at` tells). Throws when there is none
 * yet: no visitor ever makes it, because that can mean building the whole ledger (error 1102). */
export async function getLabsReport(): Promise<LabsReport> {
  const r = await getLabsCopy();
  if (!r) throw new Error("no labs report yet");
  return r;
}
/** The same figures in the shape of the tables of /live and /labs. Before the first copy (minutes after a deploy): the last table the data
 * centre kept from before (rank-labs:v1, 35 minutes), never a new count. */
export async function getLabRanking(): Promise<LabRanking> {
  const r = await getLabsCopy();
  if (r) return toLabRanking(r);
  const old = await sharedCopy<LabRanking>("rank-labs:v1", 2100);
  if (!old) throw new Error("no labs report yet");
  return "text" in old ? (JSON.parse(old.text) as { value: LabRanking }).value : old.value;
}

export const OPTOUT = new Set((optoutList as string[]).map((h) => String(h).toLowerCase()));
const store = countryStore({
  kv: () => { try { return (cfEnv as unknown as { DESK_KV?: CountryKV }).DESK_KV ?? null; } catch { return null; } },
  // Optional: a GitHub token with no scopes (5,000 lookups an hour instead of 60 per address, shared on Workers).
  token: () => workerSecret("GH_PROFILE_TOKEN"),
  optout: OPTOUT,
});

async function countedPeople() {
  if (!liveCopyOn()) { const at = Date.now(); return { at, people: personCounts(await getSolved(), outcome, at) }; }
  const c = await getLiveCopy();
  if (!c) throw new Error("no live copy yet");
  return c;
}
export const getCountryRanking = (): Promise<CountryRanking> =>
  cachedJSON(liveCopyOn() ? "rank-countries:v2" : "rank-countries:v1", 600, async () => {
    const [{ at, people }, doc, declared] = await Promise.all([countedPeople(), store.read(), countryDeclarations.all()]);
    // Looks up a few profiles after the response (never while a page waits), at most once per 10 minutes worldwide;
    // contributors who declared their country (lib/countrydecl.ts) need no lookup.
    inBackground(store.refresh(people.map((p) => p[0]).filter((h) => !declared.has(h))), "country refresh");
    const fromProfile = store.lookup(doc);
    // A declared country first, else the one read from the profile's location.
    return countryRankingOf(people, (h) => declared.get(h.toLowerCase()) ?? fromProfile(h), COUNTRY_NAMES, OPTOUT, at, declared.size);
  }, { staleFor: 3600 });
