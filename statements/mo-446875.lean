import Mathlib

namespace OMA.S_mo_446875

theorem main :
    ∀ f : ℤ →+ ZMod 9 × ZMod 27,
      Nat.card ((ZMod 9 × ZMod 27) ⧸ f.range) * addOrderOf (f 1) = 243 ∧
      addOrderOf (f 1) ∣ 27 := by
  sorry

end OMA.S_mo_446875
