import "server-only";
import { buildCatalogue, type PhysicsProblem, type PhysicsResult, type PhysicsReview } from "@/lib/physics-core";
import { getFull, getProblem } from "@/lib/catalog";
import resultsFile from "@/content/physics/results.json";
import reviewsFile from "@/content/physics/reviews.json";

// Bundled at build time (a Worker has no file system): one file per problem, content/physics/problems/<id>.json, added
// by the maintainers (tools/physics_curate.py), like the mathematics catalogue.
const FILES = import.meta.glob("/content/physics/problems/*.json", { import: "default", eager: true }) as Record<string, unknown>;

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

/** The accepted formal statement of a Lean-contract problem, or null while there is none on main. A Lean-contract
 * problem is a mathematics catalogue problem (scripts/build_data.mjs leanPhysics): its statement is statements/<id>.lean,
 * read like any statement (lib/catalog.ts). */
export async function physicsStatement(id: string): Promise<string | null> {
  const p = getProblem(id);
  if (!p || p.kind === "unformalized" || physicsProblem(id)?.verify !== "lean") return null;
  return (await getFull(id))?.lean || null;
}
