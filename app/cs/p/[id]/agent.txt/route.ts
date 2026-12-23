import { CS_ENABLED } from "@/lib/flags";
import { csExtras, csProblem } from "@/lib/cs";
import { csBrief } from "@/lib/cs-core";
import { REPO_URL, SITE, decodeParam } from "@/lib/site";

const TEXT = { "Content-Type": "text/plain; charset=utf-8" };

/** The self-contained brief of a computer-science problem. 404 while the section is off (route handlers do not go
 * through app/cs/layout.tsx). */
export async function GET(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  if (!CS_ENABLED) return new Response("Not found\n", { status: 404, headers: TEXT });
  const id = decodeParam((await ctx.params).id);
  const p = csProblem(id);
  if (!p) return new Response(`No computer-science problem ${id.slice(0, 100)}. The list: ${SITE}/api/cs\n`, { status: 404, headers: TEXT });
  return new Response(csBrief(p, SITE, REPO_URL, csExtras(p)), { headers: { ...TEXT, "Cache-Control": "public, max-age=300, s-maxage=300" } });
}
