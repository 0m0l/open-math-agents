import "server-only";
import { biologyProblem } from "@/lib/biology";
import { chemProblem, chemResults } from "@/lib/chemistry";
import { csProblem, csResults } from "@/lib/cs";
import { BIOLOGY_ENABLED, CHEMISTRY_ENABLED, CS_ENABLED, PHYSICS_ENABLED } from "@/lib/flags";
import { physicsProblem } from "@/lib/physics";

type Result = { by: string[]; pr: number; date: string; outcome?: string };
export type DomainProblem = { title: string; results: readonly Result[] };

/** A problem of the physics, biology, computer science or chemistry pages, with its accepted results: the ones settled without Lean
 * are in no list of the mathematics catalogue. Read from the files built into the site: no request. */
export function domainProblem(id: string): DomainProblem | null {
  const p = (PHYSICS_ENABLED && physicsProblem(id)) || (BIOLOGY_ENABLED && biologyProblem(id));
  if (p) return p;
  const cs = CS_ENABLED && csProblem(id);
  if (cs) return { title: cs.title, results: csResults(id) };
  const chem = CHEMISTRY_ENABLED && chemProblem(id);
  return chem ? { title: chem.title, results: chemResults(id) } : null;
}
