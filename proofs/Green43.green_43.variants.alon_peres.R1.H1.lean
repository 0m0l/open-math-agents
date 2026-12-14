import OMAReductions.R_Green43_green_43_variants_alon_peres_R1

open Filter

theorem OMA.solution : OMA.R_Green43_green_43_variants_alon_peres_R1.H1 := by
  intro h
  filter_upwards [h] with p hp hprime A hAcard
  obtain ⟨n, hn⟩ := hp hprime A hAcard
  refine ⟨n, fun L hL => hn L ?_⟩
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hpow_lt : ((p : ℝ) ^ (0.49 : ℝ)) ^ (100 : ℕ) < (L : ℝ) ^ (100 : ℕ) :=
    pow_lt_pow_left₀ hL (Real.rpow_nonneg hp_nn _) (by decide)
  have h100 : ((p : ℝ) ^ (0.49 : ℝ)) ^ (100 : ℕ) = (p : ℝ) ^ (49 : ℕ) := by
    rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul hp_nn]
    have : (0.49 : ℝ) * (100 : ℕ) = (49 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]
  rw [h100] at hpow_lt
  exact_mod_cast hpow_lt
