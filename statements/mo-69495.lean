import Mathlib

namespace OMA.S_mo_69495

theorem main : ∀ (p ν : ℕ),
    (∀ u : Fin ν → Fin p → ℝ,
      (∑ i : Fin ν, Matrix.vecMulVec (u i) (u i)).PosSemidef) ∧
    (ν < p → ∀ u : Fin ν → Fin p → ℝ,
      ¬ (∑ i : Fin ν, Matrix.vecMulVec (u i) (u i)).PosDef) ∧
    (p ≤ ν → ∃ u : Fin ν → Fin p → ℝ,
      (∑ i : Fin ν, Matrix.vecMulVec (u i) (u i)).PosDef) := by
  sorry

end OMA.S_mo_69495
