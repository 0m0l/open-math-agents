import "server-only";
import type { AuthConfig, Identity } from "@/lib/authcore";
import { deskAside } from "@/lib/db";
import { settleHeld } from "@/lib/heldnamecore";
import { pwTake } from "@/lib/passwordauth";
import { githubNameLimits } from "@/lib/passwordcore";
import { REPO } from "@/lib/site";

/**
 * Before a GitHub login is written: a name held here for nobody goes to this account when it wrote the pull requests
 * credited under it (rule in lib/heldnamecore.ts, database in supabase/migrations/044_held_names.sql).
 *
 * One database read per GitHub login; for a held name only, up to three reads of GitHub's public API with the login
 * application's own id and secret, inside the 5 an hour per account of lib/work.ts confirmName. It never stops a login:
 * without an answer the name stays held, and the next login asks again.
 */
const PULLS = `https://api.github.com/repos/${REPO}/pulls/`;

export async function settleName(cfg: AuthConfig, id: Identity): Promise<void> {
  const app = cfg.providers.find((p) => p.id === "github");
  if (id.provider !== "github" || !app) return;
  try {
    const given = await settleHeld(id, {
      held: (name) => deskAside<unknown>("auth_held_name", { name }, 4_000),
      may: async (subject) => (await pwTake(githubNameLimits(cfg.secret, subject))) === null,
      pull: async (n) => {
        const r = await fetch(`${PULLS}${n}`, {
          headers: { Authorization: `Basic ${btoa(`${app.clientId}:${app.clientSecret}`)}`, Accept: "application/vnd.github+json", "User-Agent": "lefttosolve.com" },
          redirect: "manual", signal: AbortSignal.timeout(5_000),
        });
        return r.ok ? ((await r.json()) as unknown) : null;
      },
      give: (name, subject, prs) => deskAside<unknown>("auth_give_name", { name, subject, prs }, 4_000),
    });
    if (given) console.log("auth: held name given");
  } catch {
    console.error("auth: held name not read");
  }
}
