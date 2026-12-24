import Link from "@/components/Link";
import type { Doc } from "@/lib/md";
import { own, tx } from "@/lib/i18n";

export default function DocList({ docs, base, empty }: { docs: Doc[]; base: string; empty: string }) {
  if (docs.length === 0) return <div className="callout" {...tx(empty)} />;
  return (
    <div className="results">
      {docs.map((d) => (
        <Link key={d.slug} href={`${base}/${d.slug}`} className="row" style={{ gridTemplateColumns: "1fr auto" }}>
          <div {...own()}><h3>{d.title}</h3><p>{d.summary}</p></div>
          <div className="side"><span className="diff">{d.date}</span></div>
        </Link>
      ))}
    </div>
  );
}
