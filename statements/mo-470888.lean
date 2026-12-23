import Mathlib

namespace OMA.S_mo_470888

theorem main :
    (∀ (G : Type) [Group G] (H : Subgroup G),
      FaithfulSMul G (G ⧸ H) ↔ ∀ N : Subgroup G, N.Normal → N ≤ H → N = ⊥) ∧
    (∃ (G : Type) (_ : Group G) (H : Subgroup G),
      H ≠ ⊥ ∧ H ≠ ⊤ ∧ ¬ FaithfulSMul G (G ⧸ H)) := by
  sorry

end OMA.S_mo_470888
