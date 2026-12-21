/** The public site is a compatibility ingress. Workers talk directly to the
 * coordinator. No GitHub, session cookie, or historical writer on this path. */
type Binding = {
  OMA_HETZNER_ORIGIN?: string;
  OMA_HANDOFF_ORIGIN?: string;
  OMA_HANDOFF_KEY?: string;
  SUBMISSIONS?: { prepare(sql: string): { first(): Promise<unknown> } };
};

// A plain fetch cannot authenticate the website to the coordinator. Resolve
// the certificate binding only on a routed request. Never follow a redirect.
export async function coordinatorFetch(url: string, init: RequestInit) {
  const { env } = await import("cloudflare:workers");
  const { OMA_COORDINATOR_TLS: client } = env as unknown as {
    OMA_COORDINATOR_TLS?: { fetch: typeof fetch };
  };
  if (!client) throw Error("missing coordinator client certificate");
  return client.fetch(url, { ...init, redirect: init.redirect === "manual" ? "manual" : "error" });
}

export function httpsOrigin(value?: string) {
  if (!value || !value.startsWith("https://") || new URL(value).origin !== value) throw Error("invalid submission origin");
  return value;
}

/** Keep the enrollment secret on the server and restrict it to the two key operations. */
export function keyService() {
  const key = process.env.OMA_ENROLLMENT_KEY;
  if (!key || !/^[0-9a-f]{64}$/.test(key)) return null;
  let origin: string;
  try { origin = httpsOrigin(process.env.OMA_HETZNER_ORIGIN); } catch { return null; }
  return (endpoint: "keys" | "verify-key", body: object) => coordinatorFetch(origin + "/internal/" + endpoint, {
    method: "POST", cache: "no-store", redirect: "error", signal: AbortSignal.timeout(endpoint === "keys" ? 8000 : 5000),
    headers: { Authorization: `Bearer ${key}`, "Content-Type": "application/json" }, body: JSON.stringify(body),
  });
}

const forwarded = /^\/(?:api\/(?:submit|receipts|queue|imports\/[1-9]\d*|submissions\/[a-f0-9]{24}|catalogue|files\/[a-f0-9]{64})|r\/[1-9]\d*)\/?$/;

export async function submissionIngress(req: Request, binding: Binding, legacy: () => Promise<Response>): Promise<Response> {
  const url = new URL(req.url);
  if (!(binding.OMA_HETZNER_ORIGIN || binding.OMA_HANDOFF_ORIGIN)) return legacy();
  const path = url.pathname.replace(/\/$/, "");
  const oldCredit = req.method === "POST" && (path === "/api/ledger" || path === "/api/verdict/batch" ||
    (path === "/api/verdict" && !req.headers.has("x-lts-credit")));
  if (!oldCredit && !forwarded.test(url.pathname)) return legacy();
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
  if (oldCredit) return Response.json({ error: "legacy_credit_retired" }, { status: 410 });
  if (!write && req.method !== "GET") return Response.json({ error: "legacy_queue_disabled" }, { status: 410 });
  if (write) headers.set("Content-Type","application/json");
  if (path === "/api/submit") {
    const auth = payload.headers.get("authorization");
    if (auth?.startsWith("Bearer lts_")) headers.set("Authorization", auth);
  }
  // The one redirect contract is a published path resolving to immutable
  // bytes. Never follow it upstream with the handoff headers.
  const source = path === "/api/catalogue" && url.searchParams.has("path") && url.searchParams.get("source") === "1";
  const response = await coordinatorFetch(destination + path + url.search, {
    method: req.method, headers, body: write ? payload.body : undefined,
    redirect: source ? "manual" : "error", signal: AbortSignal.timeout(35_000),
  });
  if (response.status < 300 || response.status >= 400) return response;
  await response.body?.cancel();
  const location = response.headers.get("location");
  if (!source || response.status !== 302 || !location || !/^\/api\/files\/[a-f0-9]{64}$/.test(location)) {
    return Response.json({ error: "invalid_catalogue_redirect" }, { status: 502, headers: { "cache-control": "no-store" } });
  }
  return new Response(null, { status: 302, headers: { location, "cache-control": "no-store" } });
}

type DeskFiling = { seq: number; handle: string; receivedAt: string };
type CatalogueStatus = {
  deskReady?: boolean;
  accepted: string[];
  earliest?: Record<string, DeskFiling>;
  window?: Record<string, DeskFiling[]>;
};

export async function catalogueStatus(paths: string[], by = "", deskProofs = false, timeout = 3500): Promise<CatalogueStatus> {
  const res = await coordinatorFetch(httpsOrigin(process.env.OMA_HETZNER_ORIGIN) + "/api/catalogue/status", {
    method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ paths, by, ...(deskProofs ? { deskProofs } : {}) }),
    signal: AbortSignal.timeout(timeout), redirect: "error", cache: "no-store",
  });
  if (!res.ok) throw Error("submission status unavailable");
  return await res.json() as CatalogueStatus;
}

export async function catalogueSource(path: string) {
  const origin = httpsOrigin(process.env.OMA_HETZNER_ORIGIN);
  const get = (suffix: string) => coordinatorFetch(origin + suffix, { cache: "no-store", redirect: "error", signal: AbortSignal.timeout(4000) });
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
  return { content: new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes), sha256: row.sha256 };
}

export type TrackedFiling = {
  id?: string;
  receipts: {
    seq: number; handle: string; path: string; receivedAt: string; filedAt?: string;
    state?: string; landed?: string; reason?: string; sha256?: string; file?: string;
  }[];
};

/** Resolve a tracker query with one bounded read. A missing PR mapping
 * permits a legacy lookup. An outage must never show stale PR status. */
export async function trackFiling(origin: string, key: { seq?: number; pr?: number; receipt?: string }): Promise<TrackedFiling | null> {
  const { seq, pr, receipt } = key;
  const path = seq ? `/r/${seq}` : pr ? `/api/imports/${pr}` : `/api/submissions/${receipt}`;
  if (!forwarded.test(path)) throw Error("invalid tracking key");
  const response = await coordinatorFetch(httpsOrigin(origin) + path, {
    cache: "no-store", redirect: "error", signal: AbortSignal.timeout(3500),
  });
  if (response.status === 404) return null;
  if (!response.ok) throw Error("tracker unavailable");
  if (seq) {
    const row = await response.json() as TrackedFiling["receipts"][number] & { submission: string; origin?: { filedAt: string } };
    const id = /^\/api\/submissions\/([0-9a-f]{24})$/.exec(row.submission)?.[1];
    if (!id || row.seq !== seq) throw Error("invalid receipt");
    // Only the receipt endpoint confirms publication. Older acceptances can be private.
    const file = row.state === "accepted" && row.sha256 && /^[a-f0-9]{64}$/.test(row.sha256) &&
      row.file === `/api/files/${row.sha256}` ? row.file : undefined;
    return { id, receipts: [{ ...row, filedAt: row.origin?.filedAt, file }] };
  }
  const result = await response.json() as TrackedFiling & { pr?: number };
  if (!Array.isArray(result.receipts) || (pr ? result.pr !== pr : result.id !== receipt)) throw Error("invalid filing");
  return result;
}
