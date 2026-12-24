import OMAReductions.R_mo_388795_R2_H1_R1_H2_R1

/-!
Proof of `mo-388795.R2.H1.R1.H2.R1.H2`:
Vacuously true since no odd natural number `a` satisfies `a % 1020 = 366`.
-/

theorem OMA.solution : OMA.R_mo_388795_R2_H1_R1_H2_R1.H2 := by
  intro a hodd hmod
  obtain ⟨k, rfl⟩ := hodd
  omega
