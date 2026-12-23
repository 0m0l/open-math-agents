import OMAStatements.S_mo_242401

open OMA.S_mo_242401

namespace OMA.P_mo_242401

noncomputable def roots (t : ℝ) (i : Fin 2) : ℂ :=
  if i = 0 then 0 else (t : ℂ) * Complex.I

lemma roots_re (t : ℝ) (i : Fin 2) : (roots t i).re = 0 := by
  unfold roots
  split <;> simp [Complex.mul_re]

lemma factor_ge_one (z : ℂ) (hz : z.re = 0)
    (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    1 ≤ max ‖((A.1 0 0 : ℤ) : ℂ) - z * ((A.1 1 0 : ℤ) : ℂ)‖
      ‖((A.1 0 1 : ℤ) : ℂ) - z * ((A.1 1 1 : ℤ) : ℂ)‖ := by
  have hrow : A.1 0 0 ≠ 0 ∨ A.1 0 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply Matrix.GeneralLinearGroup.det_ne_zero A
    rw [Matrix.det_fin_two, h.1, h.2]
    ring
  have hbound (a b : ℤ) (ha : a ≠ 0) :
      1 ≤ ‖(a : ℂ) - z * (b : ℂ)‖ := by
    have habs : (1 : ℝ) ≤ |(a : ℝ)| := by
      exact_mod_cast Int.one_le_abs ha
    have hre : ((a : ℂ) - z * (b : ℂ)).re = (a : ℝ) := by
      simp [Complex.sub_re, Complex.mul_re, hz]
    exact habs.trans (hre ▸ Complex.abs_re_le_norm ((a : ℂ) - z * (b : ℂ)))
  rcases hrow with h | h
  · exact (hbound _ _ h).trans (le_max_left _ _)
  · exact (hbound _ _ h).trans (le_max_right _ _)

lemma inf_ge_one (t : ℝ) : 1 ≤ infMahlerMeasure 1 (roots t) := by
  unfold infMahlerMeasure
  apply le_csInf
  · exact ⟨_, 1, rfl⟩
  · rintro m ⟨A, rfl⟩
    unfold mahlerMeasureTransform
    rw [norm_one, one_mul, Fin.prod_univ_two]
    exact one_le_mul_of_one_le_of_one_le
      (factor_ge_one _ (roots_re t 0) A)
      (factor_ge_one _ (roots_re t 1) A)

lemma disc_eq (t : ℝ) :
    binaryFormDisc 1 (roots t) = (-(t : ℂ) * Complex.I) ^ 2 := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  unfold binaryFormDisc
  rw [Fin.prod_univ_two, h0, h1]
  simp [roots, neg_mul]

end OMA.P_mo_242401

open OMA.P_mo_242401

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242401.main) := by
  intro h
  obtain ⟨c₀, c₁, hc₀, hc₁, hb⟩ := h 2 (by decide)
  let t : ℝ := min 1 (c₀ / 2)
  have ht : 0 < t := lt_min zero_lt_one (by linarith)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htc : t ≤ c₀ / 2 := min_le_right _ _
  have hd : binaryFormDisc 1 (roots t) ≠ 0 := by
    rw [disc_eq]
    exact pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast (ne_of_gt ht))) Complex.I_ne_zero)
  have hnorm : ‖binaryFormDisc 1 (roots t)‖ = t ^ 2 := by
    rw [disc_eq, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos ht]
  have hr := Real.one_le_rpow (inf_ge_one t) hc₁.le
  have hl := hb 1 (roots t) hd
  rw [hnorm] at hl
  have hbase : c₀ ≤ c₀ * infMahlerMeasure 1 (roots t) ^ c₁ := by
    simpa using mul_le_mul_of_nonneg_left hr hc₀.le
  have hsmall : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  linarith [hbase.trans hl]
