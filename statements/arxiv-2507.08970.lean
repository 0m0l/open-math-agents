import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace OMA.S_arxiv_2507_08970

/-- Yang, Lemma 4.2(a) in genus one. Integral symplectic similitudes in genus one
are the integer matrices of positive determinant, and the symplectic group is SL₂. -/
theorem main : ∀ (l : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ),
    0 < l → M.det = l →
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
      ∃ a b d : ℤ, 0 < a ∧ a * d = l ∧ U * M = !![a, b; 0, d] := by sorry

end OMA.S_arxiv_2507_08970
