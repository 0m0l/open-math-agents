// Route the client certificate binding through each test's local transport.
import { registerHooks } from "node:module";
registerHooks({
  resolve(id, ctx, next) {
    if (id !== "cloudflare:workers") return next(id, ctx);
    const stub = "export const env = { OMA_COORDINATOR_TLS: { fetch: (...args) => globalThis.fetch(...args) } }";
    return next("data:text/javascript," + encodeURIComponent(stub), ctx);
  },
});
