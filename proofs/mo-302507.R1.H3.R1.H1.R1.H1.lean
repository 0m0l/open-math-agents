import OMAReductions.R_mo_302507_R1_H3_R1_H1_R1

/-!
Proof of `mo-302507.R1.H3.R1.H1.R1.H1`:
Vacuously true since no even natural number `m` satisfies `m % 8 = 7`.
-/

theorem OMA.solution : OMA.R_mo_302507_R1_H3_R1_H1_R1.H1 := by
  intro m heven _ _ hmod8
  obtain ⟨k, rfl⟩ := heven
  omega
