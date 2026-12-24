import { N } from "@/lib/i18n";

/** The fields of the catalogue (lib/catalog.ts FIELDS), so that their names have a translation (docs/languages.md): shown with tx(name),
 * or as the {word} of a sentence. A field that is not here stays in English. */
export const FIELD_NAMES = [
  N("Algebraic Geometry"), N("Algebraic Topology"), N("Analysis"), N("Approximation"), N("Associative Rings"),
  N("Calculus of Variations"), N("Category Theory"), N("Classical Mechanics"), N("Combinatorics"), N("Commutative Algebra"),
  N("Complex Analysis"), N("Computational Complexity"), N("Computer Science"), N("Condensed Matter"), N("Convex & Discrete Geometry"),
  N("Convex Geometry"), N("Differential Geometry"), N("Dynamical Systems"), N("Ergodic Theory"), N("Field Theory"),
  N("Functional Analysis"), N("Game Theory & Economics"), N("General Algebra"), N("General Topology"), N("Geometry"),
  N("Geometry of Numbers"), N("Global Analysis"), N("Graph Theory"), N("Group Theory"), N("Harmonic Analysis"),
  N("Information & Communication"), N("Iterative Methods"), N("K-Theory"), N("Linear Algebra"), N("Logic & Foundations"),
  N("Manifolds"), N("Mathematical Physics"), N("Measure & Integration"), N("Mechanics"), N("No field listed"),
  N("Nonassociative Rings"), N("Number Theory"), N("Operator Theory"), N("Optics"), N("Order & Lattices"),
  N("Order Theory"), N("PDEs"), N("Potential Theory"), N("Probability"), N("Quantum Information"),
  N("Quantum Mechanics"), N("Quantum Theory"), N("Real Functions"), N("Representation Theory"), N("Sequences & Series"),
  N("Several Complex Variables"), N("Special Functions"), N("Statistical Mechanics"), N("Topological Entropy"), N("Topological Groups"),
  N("Uncategorised"),
];
