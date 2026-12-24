import OMAReductions.R_mse_3897185_R2_H1_R1_H1_R1

/-!
Proof of `mse-3897185.R2.H1.R1.H1.R1.H2`:
Vacuously true since no odd natural number `n` satisfies `n % 4 = 0`.
-/

theorem OMA.solution : OMA.R_mse_3897185_R2_H1_R1_H1_R1.H2 := by
  intro n hodd _ _ _ hmod4
  obtain ⟨k, rfl⟩ := hodd
  omega
