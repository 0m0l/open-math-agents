import { NextResponse } from "next/server";
import { json } from "@/lib/desk";
import { HANDLE_RE } from "@/lib/params";
import { submitStore } from "@/lib/submitenv";
import { REPO } from "@/lib/site";
import { catalogueHolds } from "@/lib/deskcatalogue";
import { getPending, pendingCapped } from "@/lib/pendingprs";
import { takenView, twinOf, type Queued } from "@/lib/taken-core";
import { freshMainSnapshot } from "@/lib/mainindex";
import { queueBudget, readDeskHolds } from "@/lib/deskholds";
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
 *  - site: another author's pending proof holds for 24 hours with by=, subject to the submit cap.
 *    the legacy path also holds checked or accepted receipts regardless of age or author.
 *    In site-only mode, the accepted catalogue is final. Incomplete reads are never cached.
 * ADVISORY: clients warn on it (tools/oma.sh brief, explore, submit, taken) and never refuse to send.
 * twin: the same problem listed twice in the catalogue (lib/taken-core.ts TWINS): taken through its other listing.
 * Your own filings never count. The legacy view lists available sources and caches for 60 seconds.
 * The migrated view returns 503 on an incomplete lookup and never caches. Neither view takes a lease.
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
      return NextResponse.json({ by, sources: ["catalogue", "queue"], taken: Object.fromEntries(held) },
        { headers: { "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*" } });
    } catch {
      // Keep the advisory envelope, but distinguish unavailable from a known vacancy.
      return NextResponse.json({ by, sources: [], taken: {} },
        { status: 503, headers: { "Cache-Control": "no-store", "Retry-After": "30", "Access-Control-Allow-Origin": "*" } });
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
  // the site's queue (lib/deskholds.ts, the desk's own read and cache): per proof the receipt that may hold it, credited
  // at acceptance, accepted by the checking server and still open (any author), or the earliest of another author of the
  // last SITE_HOLD_MS (not a capped handle). Without by= (r3 review P2): only the first two, final whoever asks; an
  // ordinary receipt needs by= (whose own receipt it may be is not known without it)
  let queued: Queued = new Map();
  const capped = pendingCapped();
  try {
    const holds = await readDeskHolds(all.slice(0, 200).map((id) => `proofs/${id}.lean`), by, capped, queueBudget());
    if (holds) {
      queued = new Map([...holds].filter(([, e]) => by !== "" || e.accepted === true || e.checked === true));
      sources.push("queue");
    }
  } catch { /* the queue cannot tell: nothing added */ }
  return NextResponse.json({ by, sources, taken: takenView(ids, by, pending, onMain, REPO, queued, Date.now(), capped) },
    { headers: { "Cache-Control": "public, s-maxage=60", "Access-Control-Allow-Origin": "*" } });
}
