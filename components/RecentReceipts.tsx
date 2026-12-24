import { submitStore } from "@/lib/submitenv";
import { tx } from "@/lib/i18n";
import { receiptState } from "@/lib/receiptwords";

export default async function RecentReceipts({ handle }: { handle: string }) {
  const rows = await submitStore()?.recentReceipts(handle).catch(() => undefined);
  return <section className="panel" style={{ overflowWrap: "anywhere" }}>
      <h3 {...tx("Recent site receipts")} />
      {!rows ? <p {...tx("Site receipts unavailable. Try again later.")} /> : !rows.length ? <p {...tx("No recent receipts found.")} /> :
        <ol>{rows.map(r => <li key={r.seq}><a href={`/track?q=r/${r.seq}`} {...tx("Receipt {seq}", { seq: String(r.seq) })} /> · {r.path} · <span {...receiptState(r.state === "claimed" ? "queued" : r.state ?? "received")} /></li>)}</ol>}
  </section>;
}
