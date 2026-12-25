import OMAStatements.S_mo_287909

open OMA.S_mo_287909
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_287909.main := by
  have hlarge (t : ℝ) (ht : 2 < t) : 1 < hypDil t := by
    unfold hypDil
    linarith [Real.sqrt_nonneg (t ^ 2 - 4)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hdisc : 0 ≤ t ^ 2 - 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (show 0 ≤ t + 2 by linarith)]
    have hs := Real.sq_sqrt hdisc
    let a := hypDil t
    let b := (t - Real.sqrt (t ^ 2 - 4)) / 2
    change 1 < a ∧ 0 < b ∧ b < 1 ∧ a * b = 1 ∧ a + b = t ∧
      a ^ 2 - t * a + 1 = 0 ∧ b ^ 2 - t * b + 1 = 0 ∧ 0 < Real.log a
    have ha : 1 < a := hlarge t ht
    have ha0 : 0 < a := by linarith
    have hab : a * b = 1 := by
      dsimp [a, b, hypDil]
      linear_combination -hs / 4
    have hb : 0 < b := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos ha0.le hn
      linarith
    have hb1 : b < 1 := by
      nlinarith [mul_pos (sub_pos.mpr ha) hb]
    have hsum : a + b = t := by
      dsimp [a, b, hypDil]
      ring
    refine ⟨ha, hb, hb1, hab, hsum, ?_, ?_, Real.log_pos ha⟩
    · rw [← hsum]
      linear_combination -hab
    · rw [← hsum]
      linear_combination -hab
  · intro t c₁ c₂ ht hc₁
    let a := hypDil t
    have ha : 1 < a := hlarge t ht
    have ha0 : 0 < a := by linarith
    have hi0 : 0 < a⁻¹ := inv_pos.mpr ha0
    have hi1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
    have hp : Tendsto (fun k : ℕ => a⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hi0.le hi1
    let f (k : ℕ) := c₁ + c₂ * (a⁻¹ ^ k * a⁻¹ ^ k)
    have hf : Tendsto f atTop (𝓝 c₁) := by
      simpa [f] using
        (tendsto_const_nhds (x := c₁)).add ((tendsto_const_nhds (x := c₂)).mul (hp.mul hp))
    have hlog : Tendsto (fun k : ℕ => Real.log (f k)) atTop (𝓝 (Real.log c₁)) :=
      (Real.continuousAt_log hc₁.ne').tendsto.comp hf
    have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun k : ℕ => Real.log a + Real.log (f k) * (k : ℝ)⁻¹)
        atTop (𝓝 (Real.log a)) := by
      simpa using (tendsto_const_nhds (x := Real.log a)).add (hlog.mul hinv)
    apply hlim.congr'
    filter_upwards [hf.eventually (lt_mem_nhds hc₁), eventually_ge_atTop (1 : ℕ)] with k hk hk1
    have hk0 : (k : ℝ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 by omega)
    have hcancel : a ^ k * a⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ha0.ne', one_pow]
    have hfactor : c₁ * a ^ k + c₂ * a⁻¹ ^ k = a ^ k * f k := by
      dsimp only [f]
      linear_combination -(c₂ * a⁻¹ ^ k) * hcancel
    change Real.log a + Real.log (f k) * (k : ℝ)⁻¹ =
      Real.log (c₁ * a ^ k + c₂ * a⁻¹ ^ k) / (k : ℝ)
    rw [hfactor, Real.log_mul (pow_ne_zero k ha0.ne') (ne_of_gt hk), Real.log_pow]
    field_simp <;> ring
  · have hd : catMap.det = 1 := by
      rw [Matrix.det_fin_two]
      decide
    have ht : catMap.trace = 3 := by
      rw [Matrix.trace, Fin.sum_univ_two]
      decide
    have he : hypDil (catMap.trace : ℝ) = ((1 + Real.sqrt 5) / 2) ^ 2 := by
      rw [ht]
      change ((3 : ℝ) + Real.sqrt ((3 : ℝ) ^ 2 - 4)) / 2 = _
      have h : (3 : ℝ) ^ 2 - 4 = 5 := by norm_num
      rw [h]
      linear_combination -(Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)) / 4
    refine ⟨hd, ht, he, ?_⟩
    rw [he, Real.log_pow]
    norm_num
  · intro g n
    constructor
    · omega
    · intro h
      have hr : 2 - 2 * (g : ℝ) - n < 0 := by exact_mod_cast h
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hr
  · intro t k ht hk
    have hlog := Real.log_pos (hlarge t ht)
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [Real.log_pow]
    exact ⟨rfl, le_mul_of_one_le_left hlog.le hk'⟩
