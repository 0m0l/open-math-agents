import "server-only";
import { env as cfEnv } from "cloudflare:workers";
import { getSolved, getSolvedWhole } from "@/lib/db";
import { getProblem } from "@/lib/catalog";
import { outcomeOf } from "@/lib/outcome";
import { cachedJSON, inBackground } from "@/lib/edgecache";
import { countryRanking, type LabRanking, type CountryRanking } from "@/lib/rankcore";
import { labStats, toLabRanking, type LabsReport } from "@/lib/labstats";
import { countryStore, type CountryKV } from "@/lib/ghcountry";
import { COUNTRY_NAMES } from "@/lib/country";
import { workerSecret } from "@/lib/supporters";
import { countryDeclarations } from "@/lib/countryenv";
import optoutList from "@/content/country_optout.json";

/**
 * The labs and countries rankings (/live, /live/labs, /labs, /live/countries). Both are computed from the merged solved
 * list the site already keeps (lib/db.ts getSolved: no extra ledger merge) and kept by lib/edgecache.ts cachedJSON: labs, one
 * copy of about 30 KB for the whole network, made again at most every 10 minutes; countries, one per data centre per 10
 * minutes. Served stale while the next one runs in the background, so a render never waits for it.
 */
const outcome = (id: string) => outcomeOf(getProblem(id)?.kind, id);

/** The figures of /live/labs (lib/labstats.ts). Throws when the solved list cannot be read in full: a count of a part of it
 * would show a fall that did not happen. */
export const getLabsReport = (): Promise<LabsReport> =>
  cachedJSON("labs-report:v1", 600, async () => {
    const solved = await getSolvedWhole();
    if (!solved) throw new Error("solved list not read in full");
    const info = (await import("@/lib/weekranksmake")).infoReader(), field = (id: string) => info(id).field;
    return labStats(solved, outcome, Date.now(), field);
  }, { global: true, staleFor: 1200 });
/** The same figures in the shape of the tables of /live and /labs. */
export const getLabRanking = async (): Promise<LabRanking> => toLabRanking(await getLabsReport());

export const OPTOUT = new Set((optoutList as string[]).map((h) => String(h).toLowerCase()));
const store = countryStore({
  kv: () => { try { return (cfEnv as unknown as { DESK_KV?: CountryKV }).DESK_KV ?? null; } catch { return null; } },
  // Optional: a GitHub token with no scopes (5,000 lookups an hour instead of 60 per address, shared on Workers).
  token: () => workerSecret("GH_PROFILE_TOKEN"),
  optout: OPTOUT,
});

export const getCountryRanking = (): Promise<CountryRanking> =>
  cachedJSON("rank-countries:v1", 600, async () => {
    const [solved, doc, declared] = await Promise.all([getSolved(), store.read(), countryDeclarations.all()]);
    // Looks up a few profiles after the response (never while a page waits), at most once per 10 minutes worldwide;
    // contributors who declared their country (lib/countrydecl.ts) need no lookup.
    inBackground(store.refresh(solved.map((s) => s.handle).filter((h) => !declared.has(h.toLowerCase()))), "country refresh");
    const fromProfile = store.lookup(doc);
    // A declared country first, else the one read from the profile's location.
    return countryRanking(solved, outcome, (h) => declared.get(h.toLowerCase()) ?? fromProfile(h), COUNTRY_NAMES, OPTOUT, Date.now(), declared.size);
  }, { staleFor: 3600 });
