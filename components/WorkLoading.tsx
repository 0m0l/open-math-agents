import { N, tx } from "@/lib/i18n";

/** Sent at once under the person's name, before anything has been read: room for the figures. It gives no number. */
export default function WorkLoading() {
  return (
    <div className="work-loading" aria-busy="true">
      <p className="sub" role="status" {...tx("Reading your pull requests, files and points…")} />
      <div className="kpis" aria-hidden="true">
        {[N("points"), N("place by points"), N("credited proofs"), N("pull requests waiting"), N("site files waiting"), N("rejected, still open")].map((l) => (
          <div className="kpi" key={l}><div className="n" style={{ opacity: 0.35 }}>…</div><div className="l" {...tx(l)} /></div>
        ))}
      </div>
    </div>
  );
}
