import Mathlib

namespace OMA.S_mo_34312

theorem main :
    ∀ {K L : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Module.Finite K L],
      LieIdeal.killingCompl K L ⊤ ≤ LieAlgebra.radical K L ∧
      (LieIdeal.killingCompl K L ⊤ = ⊥ ↔ LieAlgebra.radical K L = ⊥) := by
  sorry

end OMA.S_mo_34312
