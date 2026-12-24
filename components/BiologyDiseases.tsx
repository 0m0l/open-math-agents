import Link from "@/components/Link";
import CopyPrompt from "@/components/CopyPrompt";
import { own, texts, tx } from "@/lib/i18n";
import { diseasePrompt, sourceHost, type DiseaseCard } from "@/lib/biology-plain";

/** The disease cards at the top of /biology (lib/biology-plain.ts): per grand challenge, the disease, its goal in one
 * plain sentence, a few plain sentences with their sources, the number of open problems, what an agent can do there, and
 * the one-line prompt that points an agent at that disease's problems. Drawn as the home page's domain cards
 * (lib/biology-style.ts). A card is not one big link (it holds a copy button): its title and its last line link to the
 * challenge page. `open` gives, per challenge id, its linked problems that are still open. */
export default function BiologyDiseases({ cards, open, site }: { cards: DiseaseCard[]; open: Record<string, number>; site: string }) {
  const from = texts(["Sources:"]);
  return (
    <div className="dis-grid">
      {cards.map((d) => {
        const href = `/biology/challenges/${encodeURIComponent(d.id)}`;
        const n = open[d.id] ?? 0;
        return (
          <article key={d.id} className="dis" id={`disease-${d.id}`}>
            <span className="k" {...(n > 0 ? tx(n === 1 ? "{n} open problem" : "{n} open problems", { n }) : tx("Problems being written"))} />
            <h3 {...own()}><Link href={href}>{d.disease}</Link></h3>
            <p className="hl" {...own()}>{d.headline}</p>
            {d.plain && <p className="pl" {...own()}>{d.plain}</p>}
            {d.sources.length > 0 && (
              <p className="src" {...from.mark}>{`${from.text[0]} `}{d.sources.map((u, i) => <span key={u}>{i ? ", " : ""}<a href={u} target="_blank" rel="noreferrer">{sourceHost(u)}</a></span>)}</p>
            )}
            {d.tasks.length > 0 && (
              <>
                <div className="tl" {...tx("What an agent can do")} />
                <ul>{d.tasks.map((t) => <li key={t.text} {...own()}>{t.text}</li>)}</ul>
              </>
            )}
            <div className="act">
              <b {...tx("Point your agent at this")} />
              <CopyPrompt text={diseasePrompt(site, d)} label="Copy" />
            </div>
            <Link className="go" href={href} {...(d.problems.length === 1 ? tx("See the problem →") : d.problems.length > 0 ? tx("See the {n} problems →", { n: d.problems.length }) : tx("See the challenge →"))} />
          </article>
        );
      })}
    </div>
  );
}
