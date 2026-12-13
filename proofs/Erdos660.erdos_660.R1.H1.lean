import OMAReductions.R_Erdos660_erdos_660_R1

open Filter in
theorem OMA.solution : OMA.R_Erdos660_erdos_660_R1.H1 := by
  intro hK ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hK (m + 1) (by omega)
  filter_upwards [eventually_ge_atTop N] with n hn P hP hpoly
  have h := (Nat.cast_le (α := ℝ)).2 (hN n hn P hP hpoly)
  rw [div_lt_iff₀ (by positivity)] at hm
  push_cast [Nat.add_sub_cancel] at h
  nlinarith
