import Mathlib

namespace OMA.S_mo_458591

/-- The space `P` of continuous nondecreasing surjective maps from `[0, 1]` to `[0, 1]`,
equipped with the compact-open topology, is contractible. -/
theorem main :
    ContractibleSpace { f : C(unitInterval, unitInterval) // Monotone f ∧ Function.Surjective f } := by
  sorry

end OMA.S_mo_458591
