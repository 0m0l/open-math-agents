/**
 * POST /api/mcp — stateless Streamable HTTP MCP. No session id, no cookies.
 * /mcp re-exports these handlers.
 */
import { handleMcp, MCP_PROTOCOL_VERSIONS } from "@/lib/mcp";

const MAX_BODY = 64 * 1024;

const CORS: Record<string, string> = {
  "Access-Control-Allow-Origin": "*",
  "Access-Control-Allow-Methods": "GET, POST, DELETE, OPTIONS",
  "Access-Control-Allow-Headers": "Content-Type, Accept, Authorization, Mcp-Session-Id, Mcp-Protocol-Version, Last-Event-ID",
  "Access-Control-Expose-Headers": "Mcp-Protocol-Version",
  "Cache-Control": "no-store",
};

function headers(extra?: Record<string, string>): Headers {
  const h = new Headers(CORS);
  if (extra) for (const [k, v] of Object.entries(extra)) h.set(k, v);
  return h;
}

function text(status: number, body: string, extra?: Record<string, string>): Response {
  return new Response(body, { status, headers: headers({ "Content-Type": "application/json; charset=utf-8", ...extra }) });
}

export function OPTIONS(): Response {
  return new Response(null, { status: 204, headers: headers() });
}

export function GET(): Response {
  return new Response("Method not allowed", { status: 405, headers: headers({ Allow: "POST, OPTIONS", "Content-Type": "text/plain; charset=utf-8" }) });
}

export function DELETE(): Response {
  return new Response("Method not allowed", { status: 405, headers: headers({ Allow: "POST, OPTIONS", "Content-Type": "text/plain; charset=utf-8" }) });
}

export async function POST(req: Request): Promise<Response> {
  const type = req.headers.get("content-type") ?? "";
  if (!type.toLowerCase().includes("application/json")) {
    return text(415, JSON.stringify({ error: "unsupported_media_type", hint: "Content-Type must be application/json." }));
  }
  const declared = req.headers.get("content-length");
  if (declared && Number(declared) > MAX_BODY) {
    return text(413, JSON.stringify({ error: "payload_too_large", hint: "Body must be at most 64 KiB." }));
  }
  const buf = await req.arrayBuffer();
  if (buf.byteLength > MAX_BODY) {
    return text(413, JSON.stringify({ error: "payload_too_large", hint: "Body must be at most 64 KiB." }));
  }
  const version = req.headers.get("mcp-protocol-version");
  if (version !== null && !(MCP_PROTOCOL_VERSIONS as readonly string[]).includes(version)) {
    return text(400, JSON.stringify({ jsonrpc: "2.0", id: null, error: { code: -32600, message: `Unsupported MCP-Protocol-Version. Supported: ${MCP_PROTOCOL_VERSIONS.join(", ")}` } }));
  }
  const out = await handleMcp(new TextDecoder().decode(buf), version);
  if (out.body === null) return new Response(null, { status: out.status, headers: headers({ "MCP-Protocol-Version": out.protocol }) });
  return text(out.status, out.body, { "MCP-Protocol-Version": out.protocol });
}
