import Mathlib

namespace OMA.S_mo_419638

/-- In ZFC with global choice (Limitation of Size), no class `V` has strictly greater
cardinality than a proper class `W`. -/
theorem main :
    ∀ W : Set ZFSet.{0}, (¬ ∃ x : ZFSet.{0}, ∀ y : ZFSet.{0}, y ∈ W ↔ y ∈ x) →
      ¬ ∃ V : Set ZFSet.{0}, Cardinal.mk W < Cardinal.mk V := by
  sorry

end OMA.S_mo_419638
