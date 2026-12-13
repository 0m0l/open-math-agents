import { REPO_URL } from "@/lib/site";

/** GitHub links of the physics section. Client-safe (no server-only imports). */

export const PHYSICS_DIR = "content/physics/problems";

/** Open contributions (results) waiting for a check. */
export const openResultsUrl = `${REPO_URL}/pulls?q=${encodeURIComponent('is:pr is:open in:title "Physics result:"')}`;

/** A pre-filled report to the maintainers about a listed physics problem (an issue labelled physics-review; the
 * maintainers read it and decide, as for a mathematics problem). */
export function physicsReportUrl(id: string): string {
  const body = [
    "### Physics problem id", "", id, "",
    "### Finding", "",
    "<!-- keep ONE line: -->",
    "The problem was already settled elsewhere",
    "The statement is not precise, or does not say what the references say",
    "The verification contract promises more than its check can establish", "",
    "### Evidence", "", "<!-- links, quotes, a counterexample: be precise -->", "",
  ].join("\n");
  const q = new URLSearchParams({ title: `Physics review: ${id} — <one-line finding>`, body, labels: "physics-review" });
  return `${REPO_URL}/issues/new?${q.toString()}`;
}

export const physicsReportsUrl = (id: string) =>
  `${REPO_URL}/issues?q=${encodeURIComponent(`is:issue is:open in:title "Physics review: ${id}"`)}`;

/** The source file of an accepted problem. */
export const physicsSourceUrl = (id: string) => `${REPO_URL}/blob/main/${PHYSICS_DIR}/${id}.json`;
