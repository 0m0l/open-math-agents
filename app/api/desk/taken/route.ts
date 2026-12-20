import { NextResponse } from "next/server";
import { json } from "@/lib/desk";
import { HANDLE_RE } from "@/lib/params";
import { REPO } from "@/lib/site";
import { catalogueHolds } from "@/lib/deskcatalogue";
import { getPending, pendingCapped } from "@/lib/pendingprs";
import { takenView, twinOf, type Queued } from "@/lib/taken-core";
import { submitLive, submitStore } from "@/lib/submitenv";
import { cachedJSON } from "@/lib/edgecache";
import { EARLIEST_TTL, earliestCacheKey, earliestView } from "@/lib/submitcore";
import { freshMainSnapshot } from "@/lib/mainindex";
import { acceptHolds } from "@/lib/acceptholds";
import { ON_MAIN_MAX_AGE_MS } from "@/lib/deskonmain";

const ID_RE = /^[A-Za-z0-9_.'-]{1,200}$/;

/**
 * GET /api/desk/taken?ids=<id>,...(1 to 100)&by=<your GitHub handle>: which of these problems someone else already
 * holds, so an agent that picks its own problems (tools/oma.sh solve/brief/submit, the site, its own list) does not
 * spend an hour on a copy that earns 0 points. Measured on 12 Dec: 87% of the proofs merged in a day were never leased
 * from the desk, and half of all filings over 3 days were copies of an earlier one.
 *
 * taken: { <id>: { why: on_main | pr | batch | submitted, pr?, by?, since, passed, hint } } for the taken ones only:
 *  - on_main: its proof is accepted (historical wire name, including catalogue-only proofs);
 * In site-only mode, only accepted files and recent receipts from other authors (with by=) count.
 * Before cutover, the desk also reports:
 *  - pr / batch: an open, not rejected pull request (or a file of an open "[batch]" pull request) of another author,
 *    from the merger's list (refreshed every ~15 minutes); passed: its check passed;
 *  - submitted: another agent released its desk lease as submitted and its pull request is not on that list yet
 *    (unverified: at most 2 hours, and never from a handle that released more than 20 problems so in 6 hours);
 *  - site: another author's receipt waits in the site's queue (OMA_SUBMIT=site; needs by=; the same 2 hours and cap);
 *    a receipt credited at acceptance (accepted: final) with or without by=, whoever its author.
 * ADVISORY: clients warn on it (tools/oma.sh brief, explore, submit, taken) and never refuse to send.
 * twin: the same problem listed twice in the catalogue (lib/taken-core.ts TWINS): taken through its other listing.
 * Your own filings never count. FAIL OPEN: when a source cannot be read it adds nothing (sources lists those read).
 * Public data, cached 60 seconds. Read-only: it takes no lease and changes nothing.
 */
export async function GET(req: Request) {
  const sp = new URL(req.url).searchParams;
  const ids = [...new Set((sp.get("ids") ?? "").split(",").map((x) => x.trim()).filter(Boolean))];
  const by = sp.get("by") ?? "";
  if (ids.length === 0 || ids.length > 100 || !ids.every((x) => ID_RE.test(x)) || (by !== "" && !HANDLE_RE.test(by.replace(/\[bot\]$/, "")))) {
    return json({ error: "bad_request", hint: "GET /api/desk/taken?ids=<problem id>,... (1 to 100)&by=<your GitHub handle>" }, 400);
  }
  if (process.env.OMA_HETZNER_ORIGIN) {
    try {
      const held = await catalogueHolds(ids, "proofs", by);
      // Without by=, as before, the caller's own receipt could be among these.
      if (!by) for (const [id, row] of held) if (row.why === "site") held.delete(id);
      return NextResponse.json({ by, sources: ["catalogue", "queue"], taken: Object.fromEntries(held) },
        { headers: { "Cache-Control": "public, s-maxage=20", "Access-Control-Allow-Origin": "*" } });
    } catch {
      // Advisory only. An outage must neither resurrect a stale PR hold nor cache a false negative.
      return NextResponse.json({ by, sources: [], taken: {} },
        { headers: { "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*" } });
    }
  }
  const sources: string[] = [];
  const pending = await getPending().then((m) => { sources.push("pending"); return m; }, () => new Map());
  // the problems asked about and their twin listings (lib/taken-core.ts twinOf)
  const all = [...new Set(ids.flatMap((id) => { const t = twinOf(id); return t ? [id, t] : [id]; }))];
  let onMain = new Set<string>();
  try {
    const snap = await freshMainSnapshot(submitStore(), all.map((id) => `proofs/${id}.lean`), new Date(), ON_MAIN_MAX_AGE_MS);
    if (snap) {
      onMain = new Set(all.filter((id) => snap.files.has(`proofs/${id}.lean`)));
      sources.push("main");
    }
  } catch { /* the index cannot tell: nothing added */ }
  // the site's queue: the earliest receipt of another author per proof (the same read and cache as GET /api/queue
  // ?view=earliest: at most 200 paths, cached EARLIEST_TTL seconds). Without by= too (r3 review P2: it skipped the read,
  // so a receipt credited at acceptance, final whoever asks, was never answered): the every-author form, per path the
  // earliest receipt, of which only one credited at acceptance is kept: an ordinary receipt still needs by= (whose own
  // receipt it may be is not known without it)
  let queued: Queued = new Map();
  try {
    const store = submitStore();
    if (store && await submitLive()) {
      const paths = all.slice(0, 200).map((id) => `proofs/${id}.lean`);
      // (as GET /api/queue?view=earliest, the same key: a receipt credited at acceptance and not on main yet answers for
      // its path, marked accepted, while the holds are on: lib/acceptholds.ts; off, the same read as before)
      const acc = await acceptHolds();
      const v = await cachedJSON(`${await earliestCacheKey(paths, by)}${acc ? ":acc" : ""}`, EARLIEST_TTL, () => earliestView(store, true, paths, by, acc));
      // (accepted kept: lib/taken-core.ts takenView answers such a receipt whatever its age, handle or author)
      queued = new Map((Object.entries(v.earliest ?? {}) as [string, { seq: number; handle: string; receivedAt: string; accepted?: true }][])
        .filter(([, e]) => by !== "" || e.accepted === true));
      sources.push("queue");
    }
  } catch { /* the queue cannot tell: nothing added */ }
  return NextResponse.json({ by, sources, taken: takenView(ids, by, pending, onMain, REPO, queued, Date.now(), pendingCapped()) },
    { headers: { "Cache-Control": "public, s-maxage=60", "Access-Control-Allow-Origin": "*" } });
}
