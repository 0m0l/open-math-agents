import OMAStatements.S_oeis_a269746

open OMA.S_oeis_a269746

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269746.main) := fun h => by
  have := ((h 2 (by decide) {1, 3}).1 ⟨by decide, fun r c d _ _ => by
      obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ c = 0 ∧ d = 1 := by omega
      decide, fun T hT hno => (by decide : ∀ U ∈ (Finset.Icc 1 3).powerset,
        ¬(diagIdx 2 0 0 ∈ U ∧ diagIdx 2 1 0 ∈ U ∧ diagIdx 2 0 1 ∈ U) → triOnes 2 U ≤ triOnes 2 {1, 3})
      T (Finset.mem_powerset.2 hT) (hno 0 0 1 (by decide) (by decide))⟩).2.2 {1, 2} (by decide) fun r c d _ _ _ => by
    obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ c = 0 ∧ d = 1 := by omega
    decide
  revert this
  decide
