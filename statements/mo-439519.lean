import Mathlib

/-!
# Bounding the Betti numbers of Čech complexes in Euclidean space

Source: https://mathoverflow.net/questions/439519
Asked by Matthew Kahle.
Credit: @evnsnclr

For each dimension d ≥ 2 and each degree 0 ≤ j ≤ d - 1, must a constant
depending only on j and d bound the j-th Betti number of every union of n
closed unit balls in Euclidean d-space by that constant times n?

The opening sentences specify a set of n points and closed balls of radius 1.
An embedding of Fin n labels the distinct centers. A simplex consists of
centers with a common point at Euclidean distance at most 1 from each.
This uses the Čech complex, as expressly allowed by the Nerve Theorem sentence.
The question gives no coefficient convention. Here the Betti number is the
ordinary rational homology dimension, equal to the rank of integral homology.
In particular, the observation about j = 0 refers to ordinary degree-zero
homology. The signed boundary matrices use increasing vertex order.

The inequality for the maximum M is expressed by requiring the same bound on
every configuration, with c chosen before n and the configuration.

Not stated here: the broader question of determining the exact asymptotic
order of M, since main states the explicit proposed linear bound.

Exact rational checks of the simplex incidence matrices gave (b₀, b₁) equal
to (1, 0) for two tangent balls and (2, 0) for two disjoint balls. An unfilled
triangle and a filled triangle gave (1, 1) and (1, 0), respectively, as expected.
For m = 2, 3, 4, two short arcs of radius √2 in orthogonal planes in ℝ⁴, with
m centers on each arc, gave b₁ = 3, 8, 15, agreeing with m² - 1. Each arc
spans a simplex. The cross pairs are tangent, and their midpoints lie outside
every third ball, so the cross edges participate in no triangles. The same
configuration with arbitrarily large m gives a counterexample in degree one.

Edelsbrunner and Pach refuted the proposed bound with quadratic growth in
dimension three. https://doi.org/10.4230/LIPIcs.SoCG.2024.53
-/

namespace OMA.S_mo_439519

/-- Simplices of dimension k in the nerve of the closed unit balls. -/
def CechSimplex {n d : ℕ} (centers : Fin n ↪ EuclideanSpace ℝ (Fin d)) (k : ℕ) :=
  {s : Finset (Fin n) //
    s.card = k + 1 ∧ ∃ y : EuclideanSpace ℝ (Fin d), ∀ i ∈ s, dist y (centers i) ≤ 1}

instance {n d k : ℕ} (centers : Fin n ↪ EuclideanSpace ℝ (Fin d)) :
    Finite (CechSimplex centers k) :=
  inferInstanceAs (Finite (Subtype _))

/-- The ordinary simplicial boundary in degree k + 1. -/
noncomputable def cechBoundary {n d : ℕ}
    (centers : Fin n ↪ EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Matrix (CechSimplex centers k) (CechSimplex centers (k + 1)) ℚ :=
  Matrix.of fun face simplex =>
    ∑ i ∈ simplex.val,
      if simplex.val.erase i = face.val then
        (-1 : ℚ) ^ (simplex.val.filter (· < i)).card
      else 0

noncomputable def cechBoundaryRank {n d : ℕ}
    (centers : Fin n ↪ EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℕ :=
  letI := Fintype.ofFinite (CechSimplex centers (k + 1))
  (cechBoundary centers k).rank

/-- The dimension of cycles minus the dimension of boundaries over ℚ. -/
noncomputable def cechBetti {n d : ℕ}
    (centers : Fin n ↪ EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℕ :=
  let outgoingRank := match j with
    | 0 => 0
    | k + 1 => cechBoundaryRank centers k
  Nat.card (CechSimplex centers j) - outgoingRank - cechBoundaryRank centers j

theorem main :
    ∀ d j : ℕ, 2 ≤ d → j < d →
      ∃ c : ℝ, ∀ (n : ℕ) (centers : Fin n ↪ EuclideanSpace ℝ (Fin d)),
        (cechBetti centers j : ℝ) ≤ c * n := by
  sorry

end OMA.S_mo_439519
