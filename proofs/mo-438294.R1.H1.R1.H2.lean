import OMAReductions.R_mo_438294_R1_H1_R1

/-!
Proof of `mo-438294.R1.H1.R1.H2`:
Vacuously true since no odd natural number `d` satisfies `d % 4 = 2`.
-/

theorem OMA.solution : OMA.R_mo_438294_R1_H1_R1.H2 := by
  intro d hodd _ _ hmod4
  obtain ⟨k, rfl⟩ := hodd
  omega
