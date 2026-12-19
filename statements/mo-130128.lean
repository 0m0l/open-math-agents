import Mathlib

/-!
# The tall shared-factor covariance decomposition for three blocks

Source: https://mathoverflow.net/questions/130128
Credit: @marcusbuffett

The question asks whether the two-block factorization with tall common blocks
generalizes. For three scalar blocks, the shared factor M has at most one
column. The separate noise factors contribute only a diagonal matrix.
-/

namespace OMA.S_mo_130128

open scoped Matrix

theorem main :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.PosDef ∧ (∀ i, A i i = 1) ∧
      ¬ ∃ (r : ℕ) (_ : r ≤ 1) (M : Matrix (Fin 3) (Fin r) ℝ) (d : Fin 3 → ℝ),
        A = M * Mᵀ + Matrix.diagonal (fun i => d i ^ 2) := by sorry

end OMA.S_mo_130128
