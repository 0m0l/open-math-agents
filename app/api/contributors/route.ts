import { HANDLE_RE } from "@/lib/params";
import { getLeaderboardRead, getProfileRead } from "@/lib/db";
import { hasActivity, profileRedirect } from "@/lib/handle";

export async function GET(request: Request) {
  const handle = new URL(request.url).searchParams.get("handle");
  if (!handle || !HANDLE_RE.test(handle)) return Response.json({ error: "bad_request" }, { status: 400 });

  try {
    const { value: profile, ok } = await getProfileRead(handle);
    if (hasActivity(profile)) return Response.json({ handle });
    // An incomplete read cannot rule out activity under this exact spelling.
    if (!profile || !ok) return Response.json({ error: "unavailable" }, { status: 503 });
    const { value: board, ok: complete } = await getLeaderboardRead();
    if (!complete) return Response.json({ error: "unavailable" }, { status: 503 });
    return Response.json({ handle: profileRedirect(handle, profile, board.map((r) => r.handle)) });
  } catch {
    return Response.json({ error: "unavailable" }, { status: 503 });
  }
}
