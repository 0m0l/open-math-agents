import { focusEnabled, focusedJoinText } from "@/lib/join";
export const revalidate = 3600;
/** cs.txt: the short copy-prompt's file (lib/site.ts CS_PROMPT): which problems and which command, then all of join.txt. */
export function GET() {
  if (!focusEnabled("cs")) return new Response("Not found\n", { status: 404, headers: { "Content-Type": "text/plain; charset=utf-8" } });
  return new Response(focusedJoinText("cs"), { headers: { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": "public, s-maxage=600" } });
}
