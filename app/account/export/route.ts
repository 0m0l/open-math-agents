import { authEnabled, authSettings, notFound, sessionFromCookies } from "@/lib/auth";
import { claimedHandle } from "@/lib/authcore";
import { followEnabled, followList } from "@/lib/follow";
import { confirmName, readWork, workEnabled } from "@/lib/work";
import { statementUnderReview } from "@/lib/outcome";
import { exportCsv, exportOf } from "@/lib/workcore";

export const dynamic = "force-dynamic";

const PRIVATE = { "Cache-Control": "private, no-store", "X-Content-Type-Options": "nosniff", "X-Robots-Tag": "noindex", Vary: "Cookie" };
const refuse = (error: string, status: number) => new Response(JSON.stringify({ error }), { status, headers: { ...PRIVATE, "Content-Type": "application/json; charset=utf-8" } });

/** The signed-in person's own data as a file (?format=csv for a table). Same reads as the page; no parameter names a person. */
export async function GET(req: Request) {
  if (!workEnabled() || !authEnabled()) return notFound();
  const { me, unread } = await sessionFromCookies(req.headers.get("cookie"));
  if (!me) return unread ? refuse("unavailable", 503) : refuse("not_signed_in", 401);
  const handle = claimedHandle(me.account.identities);
  if (!handle) return refuse("github_not_linked", 409);
  const named = await confirmName(me.account.identities, handle, authSettings());
  if (named !== "yes") return refuse(named === "changed" ? "github_name_changed" : "github_not_answering", 403);
  const csv = new URL(req.url).searchParams.get("format") === "csv";
  const [work, follows] = await Promise.all([readWork(handle, me.account.account), followEnabled() && !csv ? followList(me.idHash) : null]);
  const data = exportOf(work, statementUnderReview);
  // What this account follows (JSON only: the table is of results). null: it could not be read, said in "missing" too.
  const following = followEnabled() && !csv ? { following: follows?.items.map((f) => ({ kind: f.kind, id: f.shown, since: f.at })) ?? null } : {};
  if (following.following === null) data.missing.push("following");
  const name = `left-to-solve-${handle}-${data.generated.slice(0, 10)}.${csv ? "csv" : "json"}`;
  return new Response(csv ? "\uFEFF" + exportCsv(data) : JSON.stringify({ ...data, ...following }, null, 2) + "\n", {
    headers: { ...PRIVATE, "Content-Type": csv ? "text/csv; charset=utf-8" : "application/json; charset=utf-8", "Content-Disposition": `attachment; filename="${name}"` },
  });
}
