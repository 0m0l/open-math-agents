import { accountFromCookies, authSettings, claimedHandle, keyViewer, notFound } from "@/lib/auth";
import { keyService } from "@/lib/hetzner";
import { sameOrigin } from "@/lib/authcore";
import { readLimited } from "@/lib/submitcore";

const KEY_ID = /^[a-f0-9]{32}$/;
const reply = (data: unknown, status = 200) =>
  Response.json(data, { status, headers: { "Cache-Control": "private, no-store", "X-Content-Type-Options": "nosniff" } });

/** The browser may choose an action and a key ID. The live session supplies both account identifiers. */
export async function POST(req: Request): Promise<Response> {
  const service = keyService(), cfg = authSettings();
  if (!service || !cfg.providers.length) return notFound();
  const origin = req.headers.get("origin"), site = req.headers.get("sec-fetch-site");
  if (!sameOrigin(req.url, origin, site) || (site && site !== "same-origin")) return reply({ error: "forbidden" }, 403);
  if (req.headers.get("content-type")?.split(";")[0].trim().toLowerCase() !== "application/json") {
    return reply({ error: "bad_request" }, 415);
  }
  const me = await accountFromCookies(req.headers.get("cookie"), cfg);
  if (!me) return reply({ error: "not_signed_in" }, 401);
  const handle = claimedHandle(me.account.identities), userId = me.account.githubId;
  if (!handle || !userId) return reply({ error: "needs_github" }, 403);

  const text = await readLimited(req, 256);
  if (text === null) return reply({ error: "too_large" }, 413);
  let action: unknown, id: unknown, viewer: unknown;
  try { ({ action, id, viewer } = JSON.parse(text)); } catch { return reply({ error: "bad_request" }, 400); }
  // The account page may still show a previous login after a switch in another tab.
  // Existing callers without a viewer continue to use only the authenticated cookie.
  if (viewer !== undefined && viewer !== await keyViewer(me)) return reply({ error: "account_changed" }, 409);
  if (action === "revoke" ? typeof id !== "string" || !KEY_ID.test(id)
    : (action !== "create" && action !== "list") || id !== undefined) return reply({ error: "bad_request" }, 400);

  const unavailable = () => reply({ error: "unavailable" }, 503);
  try {
    const res = await service("keys", { action, id, handle, userId });
    // Do not forward upstream errors, internal metadata or a secret on any response except creation.
    if (res.status === 409) return reply({ error: "identity_conflict" }, 409);
    if (res.status === 429) return reply({ error: "key_limit" }, 429);
    if (res.status === 404 && action === "revoke") return reply({ error: "not_found" }, 404);
    if (!res.ok) return unavailable();
    const result = await res.json() as {
      keys: { id: string; createdAt: string; type: string; fingerprint?: string }[];
      token?: string;
    };
    const keys = result.keys.map(({ id, createdAt, type, fingerprint }) => {
      if (typeof id !== "string" || !KEY_ID.test(id) || typeof createdAt !== "string" ||
          new Date(createdAt).toISOString() !== createdAt) throw new Error("invalid key record");
      if (type === "site") return { id, createdAt, type };
      if (type === "ssh" && typeof fingerprint === "string" && /^SHA256:[A-Za-z0-9+/]{43}$/.test(fingerprint)) {
        return { id, createdAt, type, fingerprint };
      }
      throw new Error("invalid key type or fingerprint");
    });
    if (action !== "create") return reply({ keys });
    if (typeof result.token !== "string" || !/^lts_[a-f0-9]{64}$/.test(result.token)) return unavailable();
    return reply({ keys, token: result.token });
  } catch { return unavailable(); }
}
