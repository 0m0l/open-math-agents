import Mathlib

/-!
# A primal-dual (double) circle packing (coin graph) question

Source: https://mathoverflow.net/questions/110141
Credit: @pankajarm

What is stated: Q1 of the question, as the asker clarifies it in the comments: when the outside face
has more than three vertices, can the sizes of all the circles of the outside face be chosen freely
(and the inner circles then be computed)? The answer is no, by the example given in the comments: the
wheel `wheel` (a square 1-2-3-4 with a centre vertex 0 joined to all four corners, a 3-connected planar
graph whose outside face is the square). `main` has two parts. (1) The wheel does have a circle packing
in which the four circles of the outside face all have radius 1. (2) The wheel has no circle packing
at all in which the circles of the corners 1, 2, 3 have radius 1 and the circle of corner 4 has radius
1/100, whatever the centres and whatever the radius of the centre circle.

Reading choices: a circle packing of a graph `G` (`IsCirclePacking G c ρ`) is a family of round discs
in the Euclidean plane, the disc of `v` having centre `c v` and radius `ρ v > 0`, such that distinct
discs have disjoint interiors (`ρ u + ρ v ≤ dist (c u) (c v)`) and two distinct discs are tangent
exactly when their vertices are adjacent (`G.Adj u v ↔ dist (c u) (c v) = ρ u + ρ v`). A primal-dual
(double) circle packing consists of a circle packing of the graph together with a family of dual
circles, so the absence of any circle packing with the prescribed outer radii rules out a primal-dual
one as well; part (2) is stated for the primal packing only, which is the stronger negative claim.
Part (2) does not assume anything on the cyclic order or the position of the discs.

Asks left out: Q2 (when the outside face is a triangle the three outer circles can be prescribed) and
the algorithmic side of the question (how to compute the inner circles).
-/

namespace OMA.S_mo_110141

/-- `c`, `ρ` are the centres and radii of a circle packing of `G` in the Euclidean plane: positive
radii, pairwise disjoint open discs, and tangency exactly along the edges of `G`. -/
def IsCirclePacking {V : Type} (G : SimpleGraph V) (c : V → EuclideanSpace ℝ (Fin 2)) (ρ : V → ℝ) :
    Prop :=
  (∀ v, 0 < ρ v) ∧
  (∀ u v, u ≠ v → ρ u + ρ v ≤ dist (c u) (c v)) ∧
  (∀ u v, G.Adj u v ↔ (u ≠ v ∧ dist (c u) (c v) = ρ u + ρ v))

/-- The wheel with four spokes: vertex `0` is the centre, joined to the corners `1, 2, 3, 4`, and the
corners form the 4-cycle `1 - 2 - 3 - 4 - 1`. -/
def wheel : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun u v : Fin 5 =>
    u = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 1))

theorem main :
    (∃ (c : Fin 5 → EuclideanSpace ℝ (Fin 2)) (ρ : Fin 5 → ℝ),
      IsCirclePacking wheel c ρ ∧ ρ 1 = 1 ∧ ρ 2 = 1 ∧ ρ 3 = 1 ∧ ρ 4 = 1) ∧
    ¬ ∃ (c : Fin 5 → EuclideanSpace ℝ (Fin 2)) (ρ : Fin 5 → ℝ),
      IsCirclePacking wheel c ρ ∧ ρ 1 = 1 ∧ ρ 2 = 1 ∧ ρ 3 = 1 ∧ ρ 4 = 1 / 100 := by sorry

end OMA.S_mo_110141
