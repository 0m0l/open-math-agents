import OMAReductions.R_mo_239499_R2_H1_R1_H2_R1_H1_R1

/-!
Proof of `mo-239499.R2.H1.R1.H2.R1.H1.R1.H2`:
Vacuously true since no odd natural number `k` satisfies `k % 4 = 2`.
-/

theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro k hodd _ hmod4
  obtain ⟨m, rfl⟩ := hodd
  omega
