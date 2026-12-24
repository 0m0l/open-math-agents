import OMAStatements.S_arxiv_1810_09760

open Real in
theorem integ_sinh_aux (k a : ℝ) (hk : 0 < k) :
    (∫ t in (0 : ℝ)..a, Real.sinh (k * t) / k) = (Real.cosh (k * a) - 1) / k ^ 2 := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) a,
      HasDerivAt (fun t => Real.cosh (k * t) / k ^ 2) (Real.sinh (k * x) / k) x := by
    intro x _
    have h1 : HasDerivAt (fun t => k * t) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h2 := (h1.cosh).div_const (k ^ 2)
    have e : Real.sinh (k * x) / k = Real.sinh (k * x) * k / k ^ 2 := by
      field_simp
    rw [e]; exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp only [mul_zero, Real.cosh_zero]
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09760.main := by
  intro n D r hn hD hr
  have hn1 : (0:ℝ) < (n:ℝ) - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set K := OMA.S_arxiv_1810_09760.Kp n D r with hK
  have hKpos : 0 < K := by
    rw [hK, OMA.S_arxiv_1810_09760.Kp]; positivity
  set k := Real.sqrt K with hkdef
  have hk : 0 < k := Real.sqrt_pos.mpr hKpos
  set y := k * r / 2 with hy
  have hypos : 0 < y := by positivity
  have hC : OMA.S_arxiv_1810_09760.Cnr n D r = Real.exp y + 2 + Real.exp (-y) := by
    rw [OMA.S_arxiv_1810_09760.Cnr, ← hK, ← hkdef, integ_sinh_aux k r hk,
      integ_sinh_aux k (r/2) hk]
    have e1 : k * r = 2 * y := by rw [hy]; ring
    have e2 : k * (r / 2) = y := by rw [hy]; ring
    rw [e1, e2, Real.cosh_eq, Real.cosh_eq]
    have hu : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hypos
    have h2y : Real.exp (2 * y) = Real.exp y ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hm2y : Real.exp (-(2 * y)) = (Real.exp y ^ 2)⁻¹ := by
      rw [← h2y, Real.exp_neg]
    rw [h2y, hm2y, Real.exp_neg]
    have hupos : 0 < Real.exp y := Real.exp_pos y
    have hden : (Real.exp y + (Real.exp y)⁻¹) / 2 - 1 ≠ 0 := by
      have : (Real.exp y + (Real.exp y)⁻¹) / 2 - 1 = (Real.exp y - 1) ^ 2 / (2 * Real.exp y) := by
        field_simp; ring
      rw [this]; apply ne_of_gt; apply div_pos; nlinarith; positivity
    have hk2 : k ^ 2 ≠ 0 := by positivity
    rw [div_div_div_cancel_right₀ hk2]
    rw [div_eq_iff hden]
    field_simp
    ring
  refine ⟨hC, ?_⟩
  rw [hC]
  have hyeq : y = Real.sqrt (D / (4 * ((n:ℝ) - 1))) := by
    rw [hy, hkdef, hK, OMA.S_arxiv_1810_09760.Kp]
    rw [show D / (4 * ((n:ℝ) - 1)) = (D / (((n:ℝ) - 1) * r ^ 2)) * (r / 2) ^ 2 by
      field_simp; ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  have : Real.exp (-y) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  rw [← hyeq]
  linarith
