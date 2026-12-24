/** Sent at once under the person's name, before anything has been read: room for the figures. It gives no number. */
export default function WorkLoading() {
  return (
    <div className="work-loading" aria-busy="true">
      <p className="sub" role="status">Reading your pull requests, files and points…</p>
      <div className="kpis" aria-hidden="true">
        {["points", "place by points", "credited proofs", "pull requests waiting", "site files waiting", "rejected, still open"].map((l) => (
          <div className="kpi" key={l}><div className="n" style={{ opacity: 0.35 }}>…</div><div className="l">{l}</div></div>
        ))}
      </div>
    </div>
  );
}
