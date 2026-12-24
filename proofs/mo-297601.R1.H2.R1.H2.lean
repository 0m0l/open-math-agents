import OMAReductions.R_mo_297601_R1_H2_R1

/-!
Proof of `mo-297601.R1.H2.R1.H2`:
Vacuously true since no odd natural number `n` satisfies `n % 4 = 2`.
-/

theorem OMA.solution : OMA.R_mo_297601_R1_H2_R1.H2 := by
  intro n hodd _ hmod4
  obtain ⟨k, rfl⟩ := hodd
  omega
