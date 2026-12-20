/** The public site is a compatibility ingress. Workers talk directly to the
 * coordinator. No GitHub, session cookie, or historical writer on this path. */
type Binding = {
  OMA_HETZNER_ORIGIN?: string;
  OMA_HANDOFF_ORIGIN?: string;
  OMA_HANDOFF_KEY?: string;
  SUBMISSIONS?: { prepare(sql: string): { first(): Promise<unknown> } };
};

export function httpsOrigin(value?: string) {
  if (!value || !value.startsWith("https://") || new URL(value).origin !== value) throw Error("invalid submission origin");
  return value;
}

const forwarded = /^\/(?:api\/(?:submit|receipts|queue|imports\/[1-9]\d*|submissions\/[a-f0-9]{24}|catalogue|files\/[a-f0-9]{64})|r\/[1-9]\d*)\/?$/;

export async function submissionIngress(req: Request, binding: Binding, legacy: () => Promise<Response>): Promise<Response> {
  const url = new URL(req.url);
  if (!forwarded.test(url.pathname) || !(binding.OMA_HETZNER_ORIGIN || binding.OMA_HANDOFF_ORIGIN)) return legacy();
  const path = url.pathname.replace(/\/$/, "");
  const write = req.method === "POST" && path === "/api/submit";
  let payload = req;
  const headers = new Headers();
  const destination = httpsOrigin(binding.OMA_HETZNER_ORIGIN ?? binding.OMA_HANDOFF_ORIGIN);
  if (destination === url.origin) throw Error("recursive submission origin");
  if (!binding.OMA_HETZNER_ORIGIN) {
    // Migrate only if the legacy head exactly equals the independently checked copy.
    // Read the primary on every request during this short handoff window.
    const fenced = async () => {
      if (!binding.SUBMISSIONS) throw Error("missing legacy store");
      const row = await binding.SUBMISSIONS.prepare("SELECT v FROM sub_meta WHERE k='hz_fence'").first() as { v: string } | null;
      if (!row) return false;
      const secret = binding.OMA_HANDOFF_KEY;
      if (!secret || !/^[a-f0-9]{64}$/.test(secret)) throw Error("missing handoff key");
      headers.set("X-OMA-Handoff", secret);
      headers.set("X-OMA-Checkpoint", row.v);
      return true;
    };
    if (!await fenced()) {
      if (!write) return legacy();
      payload = req.clone();
      const response = await legacy().catch(() => new Response(null, { status: 503 }));
      // A submit straddling the cutover can hit the transactional reservation fence.
      if (response.ok || !await fenced()) return response;
    }
  }
  if (!write && req.method !== "GET") return Response.json({ error: "legacy_queue_disabled" }, { status: 410 });
  if (write) headers.set("Content-Type","application/json");
  if (path === "/api/submit") {
    const auth = payload.headers.get("authorization");
    if (auth?.startsWith("Bearer lts_")) headers.set("Authorization", auth);
  }
  return fetch(destination + path + url.search, {
    method: req.method, headers, body: write ? payload.body : undefined, redirect: "error", signal: AbortSignal.timeout(35_000),
  });
}

type CatalogueStatus = {
  accepted: string[];
  earliest: Record<string, { seq: number; handle: string; receivedAt: string }>;
};

export async function catalogueStatus(paths: string[], by = ""): Promise<CatalogueStatus> {
  const res = await fetch(httpsOrigin(process.env.OMA_HETZNER_ORIGIN) + "/api/catalogue/status", {
    method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ paths, by }),
    signal: AbortSignal.timeout(3500), redirect: "error", cache: "no-store",
  });
  if (!res.ok) throw Error("submission status unavailable");
  return await res.json() as CatalogueStatus;
}

export async function catalogueFile(path: string) {
  const origin = httpsOrigin(process.env.OMA_HETZNER_ORIGIN);
  const get = (suffix: string) => fetch(origin + suffix, { cache: "no-store", redirect: "error", signal: AbortSignal.timeout(4000) });
  const result = await get("/api/catalogue?path=" + encodeURIComponent(path));
  if (result.status === 404) return null;
  if (!result.ok) throw Error("catalogue unavailable");
  const row = await result.json() as { path: string; sha256: string };
  if (row.path !== path || !/^[0-9a-f]{64}$/.test(row.sha256)) throw Error("invalid catalogue entry");
  const source = await get("/api/files/" + row.sha256);
  if (!source.ok) throw Error("accepted file unavailable");
  const bytes = await source.arrayBuffer();
  const actual = Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)),
    b => b.toString(16).padStart(2, "0")).join("");
  if (actual !== row.sha256) throw Error("accepted file checksum");
  return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
}
