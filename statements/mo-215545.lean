import Mathlib

/-!
Source: https://mathoverflow.net/questions/215545
Credit: @Kay0k1

Flat torus lift model only. Among finite polygonal lifts with prescribed starting point and displacement, discrete energy is uniquely minimized by equal steps. Applies coordinatewise to integer winding vectors; no curved manifold claim.
-/

namespace OMA.S_mo_215545

theorem main :
  ∀ (n : ℕ) (x : Fin n → ℝ) (a : ℝ), (∑ i, x i) = n*a →
    (∑ i, x i ^ 2) ≥ n*a^2 ∧ ((∑ i, x i ^ 2) = n*a^2 ↔ ∀ i, x i = a) := by
  sorry

end OMA.S_mo_215545
