import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R2.H1 := by
  rintro ⟨m, hm, hfreq⟩
  refine ⟨((m : ℝ))⁻¹, inv_pos.mpr (by exact_mod_cast hm), hfreq.mono fun k hk => ?_⟩
  rw [inv_mul_le_iff₀ (by exact_mod_cast hm)]
  exact_mod_cast hk
