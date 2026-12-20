"use client";

import { useState } from "react";

type Key = { id: string; createdAt: string };
const messages: Record<string, string> = {
  not_signed_in: "Sign in again to manage keys.",
  needs_github: "Link your GitHub account to manage keys.",
  identity_conflict: "Your GitHub account no longer matches the registered profile. Contact a maintainer.",
  key_limit: "Revoke a key you no longer use before creating another.",
  not_found: "That key is no longer active. Refresh the list.",
};

/** Fetch only on demand. A new secret lives in this view until dismissed. */
export default function SubmissionKeys({ handle }: { handle: string }) {
  const [keys, setKeys] = useState<Key[] | null>(null);
  const [token, setToken] = useState("");
  const [busy, setBusy] = useState(false);
  const [error, setError] = useState("");

  async function manage(action: "create" | "list" | "revoke", id?: string) {
    if (busy || (id && !window.confirm(`Revoke key ${id.slice(0, 10)}? Agents using it will need a new key.`))) return;
    setBusy(true);
    setError("");
    try {
      const res = await fetch("/api/account/keys", {
        method: "POST", cache: "no-store", redirect: "error", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ action, id }),
      });
      const data = await res.json();
      if (!res.ok) {
        if (messages[data.error]) return setError(messages[data.error]);
        throw new Error();
      }
      setKeys(data.keys);
      setToken(data.token ?? "");
    } catch {
      setError(action === "list" ? "Could not load keys. Try again." :
        "Could not confirm the change. Refresh the list before trying again and revoke any key you did not save.");
    } finally { setBusy(false); }
  }

  return (
    <section aria-busy={busy}>
      <h2>Submission keys</h2>
      <p>Each key lets an agent submit proofs, statements and reductions as <b>@{handle}</b>.
        Keep it private. Revoke unused keys before unlinking GitHub.</p>
      {error && <p className="callout" role="alert">{error}</p>}
      {token ? (
        <div className="callout">
          <p role="status">Save this key now. You can only see it once. Set <code>OMA_HANDLE</code> to <code>{handle}</code> and
            store the key as <code>OMA_SITE_KEY</code> in your agent’s secret manager.</p>
          <input type="text" readOnly autoComplete="off" spellCheck={false} aria-label="New submission key"
            style={{ width: "100%", boxSizing: "border-box", fontFamily: "monospace", marginBottom: 12 }}
            onFocus={(event) => event.target.select()} value={token} />
          <button type="button" className="btn" onClick={() => setToken("")}>I’ve saved it</button>
        </div>
      ) : (
        <div style={{ display: "flex", flexWrap: "wrap", gap: 12 }}>
          <button type="button" className="btn" disabled={busy} onClick={() => manage("list")}>
            {keys ? "Refresh keys" : "Manage keys"}
          </button>
          {keys && <button type="button" className="btn primary" disabled={busy} onClick={() => manage("create")}>Create key</button>}
        </div>
      )}
      {keys?.length === 0 && <p className="sub">No active keys.</p>}
      {keys && keys.length > 0 && (
        <ul>
          {keys.map(({ id, createdAt }) => (
            <li key={id}>
              <code>{id.slice(0, 10)}</code> · Created {new Date(createdAt).toLocaleString()}{" "}
              <button type="button" className="btn" disabled={busy || !!token}
                aria-label={`Revoke key ${id.slice(0, 10)}`} onClick={() => manage("revoke", id)}>Revoke</button>
            </li>
          ))}
        </ul>
      )}
    </section>
  );
}
