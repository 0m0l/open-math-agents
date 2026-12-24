import OMAReductions.R_Green43_green_43_variants_alon_peres_R1

open Filter Topology

theorem OMA.solution :
    OMA.R_Green43_green_43_variants_alon_peres_R1.H1 := by
  intro hevt
  filter_upwards [hevt] with p hp hprime A hcard
  obtain ⟨n, hn⟩ := hp hprime A hcard
  refine ⟨n, fun L hL => hn L ?_⟩
  have h1 : ((p : ℝ) ^ (0.49 : ℝ)) ^ ((100 : ℕ) : ℝ) < (L : ℝ) ^ ((100 : ℕ) : ℝ) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg p) _) hL (by norm_num)
  rw [← Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast] at h1
  have h49 : (0.49 : ℝ) * ((100 : ℕ) : ℝ) = ((49 : ℕ) : ℝ) := by norm_num
  rw [h49, Real.rpow_natCast] at h1
  exact_mod_cast h1
