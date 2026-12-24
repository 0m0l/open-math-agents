import OMAStatements.S_mo_462625

open OMA.S_mo_462625

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462625.main) := by
  intro h
  exact h (W := Unit)
    { localSetup := fun _ => True
      residueChar := fun _ => 0
      maximalPrimeToPQuotientIsPrimeToPZhat := fun _ => False }
    () trivial
