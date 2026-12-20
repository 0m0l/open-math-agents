import { submitStore } from "@/lib/submitenv";

export default async function RecentReceipts({ handle }: { handle: string }) {
  // After cutover ProfileHistory includes these in its single, searchable feed.
  if (process.env.OMA_HETZNER_ORIGIN) return null;
  const rows = await submitStore()?.recentReceipts(handle).catch(() => undefined);
  return <section className="panel" style={{ overflowWrap: "anywhere" }}>
      <h3>Recent site receipts</h3>
      {!rows ? <p>Site receipts unavailable. Try again later.</p> : !rows.length ? <p>No recent receipts found.</p> :
        <ol>{rows.map(r => <li key={r.seq}><a href={`/track?q=r/${r.seq}`}>Receipt {r.seq}</a> · {r.path} · {r.state === "claimed" ? "queued" : r.state ?? "received"}</li>)}</ol>}
  </section>;
}
