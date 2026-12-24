import { LEGAL } from "@/lib/legal";
import { REPO_URL } from "@/lib/site";

/** How to reach the people who run the site, for /privacy and /terms. */
export default function LegalContact({ title }: { title: string }) {
  return LEGAL.email ? (
    <p>Write to <a href={`mailto:${LEGAL.email}`}>{LEGAL.email}</a>.</p>
  ) : (
    <p>
      <a href={`${REPO_URL}/issues/new?title=${encodeURIComponent(title)}`} target="_blank" rel="noreferrer">Open an issue on GitHub</a>. Issues
      are public: put nothing personal in it, just ask to be contacted, and we agree there on a private way to continue.
    </p>
  );
}
