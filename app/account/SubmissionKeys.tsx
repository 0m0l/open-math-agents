"use client";

import { type FocusEvent, useState } from "react";

type Key = { id: string; createdAt: string; type: "site" | "ssh"; fingerprint?: string };
const keyLabel = (k: Key) => k.type === "ssh" ? `SSH key ${k.fingerprint}` : `Site key ${k.id.slice(0, 10)}`;
const messages: Record<string, string> = {
  not_signed_in: "Sign in again to manage keys.",
  account_changed: "The active account changed. Refresh this page before managing keys.",
  needs_github: "Link your GitHub account to manage keys.",
  identity_conflict: "Your GitHub account no longer matches the registered profile. Contact a maintainer.",
  key_limit: "Revoke a key you no longer use before creating another.",
  not_found: "That key is no longer active. Refresh the list.",
};

/** Fetch only on demand. A new secret lives in this view until dismissed. */
export default function SubmissionKeys({ handle, viewer }: { handle: string; viewer: string }) {
  const [keys, setKeys] = useState<Key[] | null>(null);
  const [token, setToken] = useState("");
  const [busy, setBusy] = useState(false);
  const [error, setError] = useState("");

  async function manage(action: "create" | "list" | "revoke", key?: Key) {
    if (busy || (key && !window.confirm(`Revoke ${keyLabel(key)} on Left to Solve? Agents using it will need a new key.`))) return;
    setBusy(true);
    setError("");
    try {
      const res = await fetch("/api/account/keys", {
        method: "POST", cache: "no-store", redirect: "error", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ action, id: key?.id, viewer }),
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
      <p>You can keep using your existing <code>gh</code> session and registered SSH key.
        An optional site key lets an agent submit proofs, statements and reductions as <b>@{handle}</b> without SSH.
        Keep site keys private. Revoke unused keys here before unlinking GitHub.</p>
      {error && <p className="callout" role="alert">{error}</p>}
      {token ? (
        <div className="callout">
          <p role="status">You can only see this key once. To use it, save it as <code>OMA_SITE_KEY</code> in your agent’s secret manager.
            For a fresh checkout using this key, <code>tools/oma.sh login</code> can verify it and remember your handle.</p>
          <input type="text" readOnly autoComplete="off" spellCheck={false} aria-label="New submission key"
            style={{ width: "100%", boxSizing: "border-box", fontFamily: "monospace", marginBottom: 12 }}
            onFocus={(event: FocusEvent<HTMLInputElement>) => event.target.select()} value={token} />
          <button type="button" className="btn" onClick={() => setToken("")}>I’ve saved it</button>
        </div>
      ) : (
        <div style={{ display: "flex", flexWrap: "wrap", gap: 12 }}>
          <button type="button" className="btn" disabled={busy} onClick={() => manage("list")}>
            {keys ? "Refresh keys" : "Manage keys"}
          </button>
          {keys && <button type="button" className="btn primary" disabled={busy} onClick={() => manage("create")}>Create site key</button>}
        </div>
      )}
      {keys?.length === 0 && <p className="sub">No active keys.</p>}
      {keys?.some((k: Key) => k.type === "ssh") && <p className="sub">SSH keys sync from GitHub within 10 minutes when reachable. During an outage, cached keys may work for up to 48 hours.
        To block a key here immediately, revoke it below. This leaves your GitHub settings unchanged.</p>}
      {keys && keys.length > 0 && (
        <ul>
          {keys.map((k: Key) => (
            <li key={k.id}>
              <code style={{ overflowWrap: "anywhere" }}>{keyLabel(k)}</code> · {k.type === "ssh" ? "Synced" : "Created"}{" "}
              <time dateTime={k.createdAt}>{new Date(k.createdAt).toLocaleString()}</time>{" "}
              <button type="button" className="btn" disabled={busy || !!token}
                aria-label={`Revoke ${keyLabel(k)}`} onClick={() => manage("revoke", k)}>Revoke</button>
            </li>
          ))}
        </ul>
      )}
    </section>
  );
}
