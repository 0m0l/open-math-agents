import Mathlib

namespace OMA.S_mo_55153

/-- The smooth complex affine algebraic variety `V = {(x, y) ∈ ℂ² | x (x y - 1) = 0}`,
the disjoint union of `{x = 0}` and `{x y = 1}` in `ℂ × ℂ`. -/
def V : Set (ℂ × ℂ) :=
  {p | p.1 * (p.1 * p.2 - 1) = 0}

/-- The `ε`-tubular neighborhood `T_ε(V) = ⋃_{x ∈ V} B(x, ε)` in `ℂ × ℂ`. -/
def tubularNeighborhood (ε : ℝ) : Set (ℂ × ℂ) :=
  ⋃ x ∈ V, Metric.ball x ε

/-- The smooth complex affine algebraic variety `V = {(x, y) ∈ ℂ² | x (x y - 1) = 0}`
does not admit an `ε`-tubular neighborhood with a continuous retraction (in particular,
no smooth closest-point projection) onto `V` for any `ε > 0`. -/
theorem main :
    ¬ ∃ (ε : ℝ) (_ : 0 < ε) (π : tubularNeighborhood ε → V),
      Continuous π ∧
      ∀ (x : V) (hx : (x : ℂ × ℂ) ∈ tubularNeighborhood ε), π ⟨x, hx⟩ = x := by
  sorry

end OMA.S_mo_55153
