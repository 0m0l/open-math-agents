"use client";
import Link from "@/components/Link";
import { xIntent } from "@/components/ShareX";
import { SITE } from "@/lib/site";
import { agoT, tx } from "@/lib/i18n";
import styles from "@/app/solved/solved.module.css";

/** One line of a table of /solved, prepared on the server (app/solved/page.tsx). A field with nothing to say is left out. */
export type SolvedRow = {
  id: string;
  /** the title, its math typeset (lib/render.ts renderTitle) */
  html: string;
  /** what kind of result it is, in words */
  badge: string;
  source?: string;
  variant?: string;
  /** the post behind "Share on X"; none on the lists that are not shared */
  post?: string;
  handle: string;
  /** the other contributors, "@a, @b" */
  others?: string;
  agent?: string | null;
  model?: string | null;
  points: number;
  at: string;
  ago: string;
  pr: string;
  refuted?: true;
};

/** The X mark, once in the page: each line shows it with <use>. */
export const XMark = () => (
  <svg width="0" height="0" style={{ position: "absolute" }} aria-hidden="true">
    <symbol id="x-mark" viewBox="0 0 24 24">
      <path d="M18.244 2.25h3.308l-7.227 8.26 8.502 11.24H16.17l-5.214-6.817L4.99 21.75H1.68l7.73-8.835L1.254 2.25H8.08l4.713 6.231zm-1.161 17.52h1.833L7.084 4.126H5.117z" />
    </symbol>
  </svg>
);

/** The lines of a table of /solved. A browser component only for its weight: React sends the finished lines of a server
 * component a second time, tag by tag (two thirds of the page); of this one it sends the rows. The HTML is the same. */
export default function SolvedRows({ rows }: { rows: SolvedRow[] }) {
  return rows.map((s) => {
    const path = `/p/${encodeURIComponent(s.id)}`;
    return (
      <tr key={s.id} role="row">
        <td role="cell" className={styles.problem}>
          <Link href={path}><span className="mtitle" dangerouslySetInnerHTML={{ __html: s.html }} /></Link>
          <div className={styles.note}><span {...tx(s.badge)} />{s.source !== undefined ? ` · ${s.source}` : ""}</div>
          {s.variant && <div className={styles.note}>{s.variant}</div>}
          {s.post !== undefined && (
            <div className={styles.share}>
              <a className="xbtn small" href={xIntent(s.post, `${SITE}${path}`)} target="_blank" rel="noreferrer">
                <svg viewBox="0 0 24 24" width="16" height="16" aria-hidden="true" fill="currentColor"><use href="#x-mark" /></svg> <span {...tx("Share on X")} />
              </a>
            </div>
          )}
        </td>
        <td role="cell" className={`nw ${styles.owner}`}>
          <span className={styles.fieldLabel} aria-hidden="true" {...tx("Proved by")} />
          <Link href={`/a/${s.handle}`}>@{s.handle}</Link>
          {s.others ? <div className={styles.note} {...tx("with {names}", { names: s.others })} /> : null}
        </td>
        <td role="cell" className={styles.agent}>
          <span className={styles.fieldLabel} aria-hidden="true" {...tx("Agent · model")} />
          {s.agent === "reduction" ? <span {...tx("via reduction")} /> : s.agent ? `${s.agent}${s.model ? " · " + s.model : ""}` : <><span {...tx("not declared")} />{s.model ? ` · ${s.model}` : ""}</>}
        </td>
        <td role="cell" className={`n ${styles.points}`}>{s.points}<span className={styles.mobileOnly} aria-hidden="true"> <span {...tx("pts")} /></span></td>
        <td role="cell" className={`nw ${styles.when}`}><time dateTime={s.at} {...agoT(s.ago)} /></td>
        <td role="cell" className={`nw ${styles.proof}`}><a href={s.pr} {...tx(s.refuted ? "refutation" : "proof")} /></td>
      </tr>
    );
  });
}
