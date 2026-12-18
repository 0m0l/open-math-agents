import Mathlib

/-!
# If matrices describe simplices, what do matrix operations describe?

Source: https://mathoverflow.net/questions/182256
Credit: @marcusbuffett
-/

namespace OMA.S_mo_182256

open scoped BigOperators

open Matrix Set

def rowSimplex {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ (insert 0 (range M.row))

theorem main : ∀ (d : ℕ) (M N : Matrix (Fin d) (Fin d) ℝ),
    rowSimplex (M * N) = N.vecMulLinear '' rowSimplex M ∧
    (∀ u v : Fin d → ℝ, (Mᵀ.vecMulLinear u) ⬝ᵥ v = u ⬝ᵥ (M.vecMulLinear v)) ∧
    (M.det ≠ 0 →
      M⁻¹.vecMulLinear '' rowSimplex M = rowSimplex (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (∀ i, M.vecMulLinear (M⁻¹.row i) = (1 : Matrix (Fin d) (Fin d) ℝ).row i)) := by
  sorry

end OMA.S_mo_182256
