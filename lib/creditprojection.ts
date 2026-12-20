/** One authenticated transfer from the local acceptance ledger to the existing profile ledger.
 * This key is dedicated to credit. A pool bearer token cannot send credits. */
import { createHmac, timingSafeEqual } from "node:crypto";
import type { CreditReceipt } from "@/lib/submitcore";

export function projectionMac(key: string, timestamp: string, body: string) {
  if (!/^[0-9a-f]{64}$/.test(key)) throw Error("invalid OMA_PROJECTION_KEY");
  return createHmac("sha256", Buffer.from(key, "hex"))
    .update(`lts-credit-v1\n${timestamp}\n`).update(body).digest("hex");
}

export type Projection = Omit<CreditReceipt, "landedSha"> & {
  userId: number;
  status: "added" | "modified";
  filedAt: string;
  statementSha: string | null;
  landedAt: string;
};
type Read = { ok: true; row: Projection } | { ok: false; status: number; error: string };
const iso = (x: unknown) => typeof x === "string" && Number.isFinite(Date.parse(x)) && new Date(x).toISOString() === x;
const label = (x: unknown) => typeof x === "string" && /^[\x20-\x7e]{0,100}$/.test(x);
const hash = (x: unknown) => typeof x === "string" && /^[0-9a-f]{64}$/.test(x);

export async function readProjection(req: Request): Promise<Read> {
  const key = process.env.OMA_PROJECTION_KEY ?? "";
  const auth = /^(\d{13})\.([0-9a-f]{64})$/.exec(req.headers.get("x-lts-credit") ?? "");
  const denied = { ok: false, status: 401, error: "unauthorized" } as const;
  if (!/^[0-9a-f]{64}$/.test(key) || !auth || Math.abs(Date.now() - Number(auth[1])) > 300_000) return denied;
  const { readLimited, LIMITS, PATH_RE, HANDLE_RE, gitBlobId, sha256hex, receiptLine } = await import("@/lib/submitcore");
  const body = await readLimited(req, LIMITS.fileBytes * 6 + 4096); // JSON escapes can take six bytes
  if (body === null) return { ok: false, status: 413, error: "too_large" };
  if (!timingSafeEqual(Buffer.from(projectionMac(key, auth[1], body), "hex"), Buffer.from(auth[2], "hex"))) return denied;
  const bad = { ok: false, status: 400, error: "invalid_projection" } as const;
  let row: Projection & { sigDigest: string; prevHash: string };
  try { row = JSON.parse(body); } catch { return bad; }
  if (!row || row.state !== "accepted" || !Number.isSafeInteger(row.seq) || row.seq < 1 ||
      !Number.isSafeInteger(row.userId) || row.userId < 1 || typeof row.path !== "string" || !PATH_RE.test(row.path) ||
      typeof row.handle !== "string" || !HANDLE_RE.test(row.handle) || !label(row.agent) || !label(row.model) ||
      !iso(row.receivedAt) || !iso(row.filedAt) || !iso(row.landedAt) || row.filedAt > row.landedAt ||
      !(row.status === "added" || (row.status === "modified" && row.path.startsWith("proofs/"))) ||
      !(row.statementSha === null || hash(row.statementSha)) || typeof row.content !== "string" ||
      !hash(row.prevHash) || !hash(row.sigDigest) || typeof row.submission !== "string" || !/^[0-9a-f]{24}$/.test(row.submission)) return bad;
  const bytes = new TextEncoder().encode(row.content);
  if (bytes.length > LIMITS.fileBytes || await sha256hex(bytes) !== row.sha256 ||
      await gitBlobId(bytes) !== row.gitBlob || await sha256hex(receiptLine(row)) !== row.entryHash) return bad;
  return { ok: true, row };
}
