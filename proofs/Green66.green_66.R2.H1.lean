import OMAReductions.R_Green66_green_66_R2

open Filter

theorem OMA.solution :
    OMA.R_Green66_green_66_R2.H1 := by
  rintro ⟨M₀, hM₀⟩
  rw [eventually_atTop]
  refine ⟨(max M₀ 1 : ℕ), fun X hX => ?_⟩
  have hX_nn : 0 ≤ X := le_trans (Nat.cast_nonneg _) hX
  set M : ℕ := ⌊X⌋₊
  have hM_ge : M₀ ≤ M := le_trans (le_max_left _ _) (Nat.le_floor hX)
  obtain ⟨n, hnM, hsum, hbound⟩ := hM₀ M hM_ge
  refine ⟨n, hsum, ?_, le_trans (by exact_mod_cast hnM) (Nat.floor_le hX_nn)⟩
  have hM_le_X : (M : ℝ) ≤ X := Nat.floor_le hX_nn
  have hX_lt : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
  have h1 : (10 * ((M + 1 - n : ℕ) : ℝ)) ^ ((4 : ℕ) : ℝ) ≤ (M : ℝ) := by
    rw [Real.rpow_natCast, mul_pow]
    exact_mod_cast hbound
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_mul (by positivity)] at hpow
  norm_num at hpow
  have hMX : (M : ℝ) ^ (1 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_X (by norm_num)
  have hsub : ((M + 1 - n : ℕ) : ℝ) = (M : ℝ) + 1 - (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hsub] at hpow
  linarith
