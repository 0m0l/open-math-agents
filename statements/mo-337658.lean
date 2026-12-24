import Mathlib

/-! Source: https://mathoverflow.net/questions/337658, the finite-dimensional
spectral-type decomposition with a linear transformation of the vector. -/

namespace OMA.S_mo_337658

open Matrix

/-- Collecting the equal coefficients of the symmetric tensor gives one
coefficient for each square-free monomial of degree k. -/
def squareFreeForm {n : ℕ} (k : ℕ) (c : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, c s * ∏ i ∈ s, x i

theorem main : ∀ (n k : ℕ) (c : Finset (Fin n) → ℝ),
    ∃ (m : ℕ) (w : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ),
      ∀ x, squareFreeForm k c x = ∑ j, w j * ((L *ᵥ x) j) ^ m := by sorry

end OMA.S_mo_337658
