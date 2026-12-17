import OMAStatements.S_arxiv_2103_02115

open OMA.S_arxiv_2103_02115 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk ht
  unfold traceFactor
  simp only []
  set s := Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) with hsdef
  have hint : (1 : ℝ) ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2 := by
    have : t ^ 2 + 1 ≤ 4 * (n : ℤ) := by omega
    have : ((t ^ 2 + 1 : ℤ) : ℝ) ≤ ((4 * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hint
  have hs_sq : s ^ 2 = 4 * (n : ℝ) - (t : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
  have hn : (0 : ℝ) < n := by nlinarith [sq_nonneg (t : ℝ)]
  set u := quadraticRoot t n 1
  set v := quadraticRoot t n (-1)
  have hnorm : ∀ w : ℂ, w.re = (t : ℝ) / 2 → w.im ^ 2 = s ^ 2 / 4 → ‖w‖ = Real.sqrt n := by
    intro w hre him
    have h2 : ‖w‖ ^ 2 = n := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, ← pow_two w.im, him, hs_sq]; ring
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  have hu : ‖u‖ = Real.sqrt n := hnorm u (by simp [u, quadraticRoot])
    (by simp [u, quadraticRoot]; ring)
  have hv : ‖v‖ = Real.sqrt n := hnorm v (by simp [v, quadraticRoot])
    (by simp [v, quadraticRoot]; ring)
  have huv : ‖u - v‖ = s := by
    have : u - v = ⟨0, s⟩ := by
      apply Complex.ext <;> simp [u, v, quadraticRoot] <;> ring
    rw [this]
    have : (⟨0, s⟩ : ℂ) = (s : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hnum : ‖u ^ (k - 1) - v ^ (k - 1)‖ ≤ 2 * Real.sqrt n ^ (k - 1) := by
    calc _ ≤ ‖u ^ (k - 1)‖ + ‖v ^ (k - 1)‖ := norm_sub_le _ _
      _ = 2 * Real.sqrt n ^ (k - 1) := by rw [norm_pow, norm_pow, hu, hv]; ring
  have hle : ‖(u ^ (k - 1) - v ^ (k - 1)) / (u - v)‖ ≤ 2 * Real.sqrt n ^ (k - 1) := by
    rw [norm_div, huv]
    calc _ ≤ ‖u ^ (k - 1) - v ^ (k - 1)‖ / 1 := by
          apply div_le_div_of_nonneg_left (norm_nonneg _) one_pos hs1
      _ ≤ _ := by rw [div_one]; exact hnum
  have hpow : Real.sqrt n ^ (k - 1) = (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hlt : (n : ℝ) ^ (((k : ℝ) - 1) / 2) < (4 * (n : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
    rw [Real.mul_rpow (by norm_num) hn.le]
    have hk' : (0 : ℝ) < ((k : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h4 : 1 < (4 : ℝ) ^ (((k : ℝ) - 1) / 2) := Real.one_lt_rpow (by norm_num) hk'
    have hp : 0 < (n : ℝ) ^ (((k : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hn _
    nlinarith
  calc _ ≤ 2 * Real.sqrt n ^ (k - 1) := hle
    _ < _ := by rw [hpow]; linarith
