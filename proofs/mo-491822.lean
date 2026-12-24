import OMAStatements.S_mo_491822

theorem OMA.solution : type_of% @OMA.S_mo_491822.main := by
  intro B _ _ _ M q hq _ _ τ hpos him Φ hext hcent hΦ
  let z := τ ⟨q, hq⟩
  have hz : z ≠ 0 := by
    intro h
    exact hpos.ne' (congrArg Complex.re h)
  have hr : 0 ≤ z⁻¹.re := by
    rw [Complex.inv_re]
    exact div_nonneg hpos.le (Complex.normSq_nonneg z)
  have hi : z⁻¹.im = 0 := by
    rw [Complex.inv_im, show z.im = 0 from him, neg_zero, zero_div]
  refine ⟨z⁻¹ • Φ, ?_, ?_, ?_, ?_⟩
  · change z⁻¹ * Φ q = 1
    have hq' : Φ q = z := hext ⟨q, hq⟩
    rw [hq', inv_mul_cancel₀ hz]
  · intro a _ _
    exact congrArg (fun w => z⁻¹ * w) (hext a)
  · intro a ha _ _ T _ _
    exact congrArg (fun w => z⁻¹ * w) (hcent a ha T)
  · intro T
    obtain ⟨ht, ht'⟩ := hΦ T
    simp only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      hi, ht', zero_mul, mul_zero, sub_zero, add_zero]
    exact ⟨mul_nonneg hr ht, trivial⟩
