import OMAReductions.R_mo_139058_R2_H2_R1

/-!
Proof of `mo-139058.R2.H2.R1.H2`:
Vacuously true since no odd natural number `d` is divisible by `6`.
-/

theorem OMA.solution : OMA.R_mo_139058_R2_H2_R1.H2 := by
  intro d hodd _ h6
  obtain ⟨k, rfl⟩ := h6
  obtain ⟨m, hm⟩ := hodd
  omega
