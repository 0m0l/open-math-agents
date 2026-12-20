import { keyService } from "@/lib/hetzner";
import { parseSshSig, type KeyLookup } from "@/lib/submitcore";
import { githubKeys } from "@/lib/submitenv";

/** signedReport and checkDeclaration invoke the lookup only after validating
 * the manifest, namespace and signature. Ask about that one key, never the
 * account's key list. No cached approvals survive a revocation. */
export function reportKeys(body: unknown): KeyLookup {
  if (!process.env.OMA_HETZNER_ORIGIN) return githubKeys;
  return async handle => {
    const service = keyService();
    if (!service) return null;
    try {
      const signature = (body as { signature: string }).signature;
      const { publicKey } = parseSshSig(signature);
      const response = await service("verify-key", { handle, publicKey: Buffer.from(publicKey).toString("base64") });
      if (response.status !== 200) return null;
      const result = await response.json() as { registered?: unknown };
      if (typeof result.registered !== "boolean" || Object.keys(result).length !== 1) return null;
      return result.registered ? [publicKey] : [];
    } catch { return null; }
  };
}
