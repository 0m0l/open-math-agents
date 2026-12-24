import OMAStatements.S_mo_69381

open OMA.S_mo_69381

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69381.main) := by
  intro h
  obtain ⟨C, hC⟩ :=
    h (k := 0) (H := fun _ => ℝ) ⟨fun _ _ => (1 : ℝ)⟩ (s := 0) (by norm_num) (by norm_num)
  have h0 := hC 0
  norm_num at h0
