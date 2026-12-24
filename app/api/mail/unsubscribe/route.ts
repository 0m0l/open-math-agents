import { authSettings, notFound, seeOther } from "@/lib/auth";
import { mailLinksOpen, unsubscribe } from "@/lib/accountmail";
import { readCapped } from "@/lib/deskthrottle";

/**
 * POST /api/mail/unsubscribe: turns the "proof accepted" emails off, for whoever holds the link of one of them.
 *   ?t=<token>, from a mail program's own unsubscribe button (RFC 8058: no cookie, no Origin of this site): 200 or an error
 *   form field t, from the button of /account/email?stop=<token>: back to that page
 * A GET changes nothing (programs that check links open them): it leads to that page.
 */
export async function POST(req: Request): Promise<Response> {
  if (!mailLinksOpen()) return notFound();
  const token = new URL(req.url).searchParams.get("t");
  if (token !== null) {
    const r = await unsubscribe(token), status = r === "ok" ? 200 : r === "invalid" ? 404 : 503;
    return new Response(r === "ok" ? "Unsubscribed.\n" : r === "invalid" ? "Unknown link.\n" : "Try again later.\n",
      { status, headers: { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": "no-store" } });
  }
  const form = new URLSearchParams(await readCapped(req, 2048).catch(() => ""));
  const r = await unsubscribe(form.get("t"));
  return seeOther(authSettings(), `/account/email?done=${r === "ok" ? "stopped" : r}`);
}
export async function GET(req: Request): Promise<Response> {
  if (!mailLinksOpen()) return notFound();
  return seeOther(authSettings(), `/account/email?stop=${encodeURIComponent(new URL(req.url).searchParams.get("t") ?? "")}`);
}
