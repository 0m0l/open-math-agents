import OMAReductions.R_oeis_a370305_R1

-- Step oeis-a370305.R1.H3: hypothesis H3 of reduction oeis-a370305.R1
-- Credit: @<handle>
-- H3 := ∀ k : ℕ, (floorPart k ↔ inSequence k ∧ midpoint k < Real.exp k) ∧     (ceilPart k ↔ inSequence k ∧ Real.exp k < midpoint k) ∧     (inSequence k → midpoint k ≠ Real.exp k)

theorem OMA.solution : OMA.R_oeis_a370305_R1.H3 := by
  exact OMA.R_oeis_a370305_R1.H3_holds
