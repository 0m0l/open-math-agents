import "server-only";
import { buildCatalogue, type PhysicsProblem, type PhysicsResult, type PhysicsReview } from "@/lib/physics-core";
import resultsFile from "@/content/physics/results.json";
import reviewsFile from "@/content/physics/reviews.json";

// Bundled at build time (a Worker has no file system): one file per problem, content/physics/problems/<id>.json, added
// by the maintainers (tools/physics_curate.py), like the mathematics catalogue.
const FILES = import.meta.glob("/content/physics/problems/*.json", { import: "default", eager: true }) as Record<string, unknown>;
// The accepted formal statements of Lean-contract problems (physics/statements/<id>.lean on main), for the desk's skeletons.
const STATEMENTS = import.meta.glob("/physics/statements/*.lean", { query: "?raw", import: "default", eager: true }) as Record<string, string>;

const CATALOGUE: PhysicsProblem[] = buildCatalogue(
  FILES,
  (resultsFile as unknown as { results: PhysicsResult[] }).results,
  (reviewsFile as unknown as { reviews: PhysicsReview[] }).reviews,
);
const BY_ID = new Map(CATALOGUE.map((p) => [p.id, p]));

export function physicsProblems(): PhysicsProblem[] {
  return CATALOGUE;
}

export function physicsProblem(id: string): PhysicsProblem | null {
  return BY_ID.get(id) ?? null;
}

/** The accepted formal statement of a Lean-contract problem, or null while there is none on main. */
export function physicsStatement(id: string): string | null {
  return STATEMENTS[`/physics/statements/${id}.lean`] ?? null;
}
