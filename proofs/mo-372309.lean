import OMAStatements.S_mo_372309
import Mathlib
open Set MeasureTheory OMA.S_mo_372309
open scoped ENNReal
private lemma purePow (r y : ℝ) (hy : 0 < y) (hr : -1 < r) :
    (∫⁻ z in Ioo 0 y, ENNReal.ofReal (z^r)) = ENNReal.ofReal (y^(r+1)/(r+1)) := by
  have hi : IntervalIntegrable (fun z : ℝ => z^r) volume 0 y := intervalIntegral.intervalIntegrable_rpow' hr
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).mp hi)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le, integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r+1 ≠ 0), sub_zero]
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 y) measurableSet_Ioo] with z hz using Real.rpow_nonneg hz.1.le _
private lemma badPow (y : ℝ) (hy : 0 < y) : (∫⁻ z in Ioo 0 y, ENNReal.ofReal (z^(-1:ℝ))) = ⊤ := by
  by_contra hn
  have hf := (hasFiniteIntegral_iff_ofReal (μ := volume.restrict (Ioo 0 y)) (f := fun z => z^(-1:ℝ)) (by filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 y) measurableSet_Ioo] with z hz using Real.rpow_nonneg hz.1.le _)).2 (lt_top_iff_ne_top.mpr hn)
  have hi : IntegrableOn (fun z : ℝ => z^(-1:ℝ)) (Ioo 0 y) := ⟨by fun_prop, hf⟩
  have hj := (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).2 hi
  simp only [Real.rpow_neg_one] at hj
  have hn0 := intervalIntegrable_inv_iff.mp hj
  rcases hn0 with h | h
  · linarith
  · apply h
    simp [Set.uIcc_of_le hy.le]
    simp [scale, endpoint] at *
private lemma test (a b o : ℝ) (ho : o ≠ 0) : endpoint a b o = ⊤ ↔ 1 ≤ a := by
  let f := fun z : ℝ => (1-z)^(-b)
  have hc : ContinuousOn f (Icc 0 (1/2:ℝ)) := by
    apply ContinuousOn.rpow_const (by fun_prop)
    intro x hx
    left
    linarith [hx.2]
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hc
  obtain ⟨M,hM,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hc
  have hp : ∀ x ∈ Icc 0 (1/2:ℝ), 0 < f x := fun x hx => Real.rpow_pos_of_pos (by linarith [hx.2]) _
  have hm' := hp m hm
  have hM' := hp M hM
  by_cases ha : 1 ≤ a
  · simp only [ha, iff_true]
    unfold endpoint
    have hinner (y : ℝ) (hy : y ∈ Ioo 0 (1/2:ℝ)) : (∫⁻ z in Ioo 0 y, ENNReal.ofReal (scale a b z)) = ⊤ := by
      apply top_unique
      calc
        ⊤ = ENNReal.ofReal (f m) * ∫⁻ z in Ioo 0 y, ENNReal.ofReal (z^(-1:ℝ)) := by simp [badPow y hy.1, ENNReal.ofReal_ne_zero_iff.mpr hm']
        _ = _ := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ _ := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro z hz
          rw [← ENNReal.ofReal_mul hm'.le]
          apply ENNReal.ofReal_le_ofReal
          unfold scale
          rw [mul_comm]
          apply mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hz.1 (by linarith [hz.2,hy.2]) (by linarith)) (hmin ⟨hz.1.le, le_trans hz.2.le hy.2.le⟩) hm'.le (Real.rpow_nonneg hz.1.le _)
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => ⊤) (by
      intro y hy
      dsimp only
      rw [hinner y hy, ENNReal.mul_top]
      have hs : 0 < scale a b y := mul_pos (Real.rpow_pos_of_pos hy.1 _) (hp y ⟨hy.1.le,hy.2.le⟩)
      have h : 0 < 1-y := by linarith [hy.2]
      simp [ENNReal.ofReal_ne_zero_iff.mpr (show 0 < 2/(scale a b y*(o^2*y*(1-y))) by have := hy.1; positivity)])]
    simp [Real.volume_Ioo]
  · simp only [ha, iff_false]
    have hr : -1 < -a := by linarith
    let C := (4*f M)/(f m*o^2*(-a+1))
    apply ne_top_of_le_ne_top (b := ∫⁻ _ in Ioo 0 (1/2:ℝ), ENNReal.ofReal C) (by simp [Real.volume_Ioo]; finiteness)
    apply setLIntegral_mono' measurableSet_Ioo
    intro y hy
    have hinner : (∫⁻ z in Ioo 0 y, ENNReal.ofReal (scale a b z)) ≤ ENNReal.ofReal (f M) * ENNReal.ofReal (y^(-a+1)/(-a+1)) := by
      rw [← purePow _ _ hy.1 hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Ioo
      intro z hz
      rw [← ENNReal.ofReal_mul hM'.le, mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmax ⟨hz.1.le, hz.2.le.trans hy.2.le⟩) (Real.rpow_nonneg hz.1.le _))
    refine (mul_le_mul_right hinner _).trans ?_
    have h1 : 0 < 1-y := by linarith [hy.2]
    have hs := Real.rpow_pos_of_pos hy.1 (-a)
    have hfy := hp y ⟨hy.1.le,hy.2.le⟩
    have hsc : 0 < scale a b y := mul_pos hs hfy
    have hy0 := hy.1
    have ho' := sq_pos_of_ne_zero ho
    have hr' : 0 < -a+1 := by linarith
    rw [← ENNReal.ofReal_mul hM'.le, ← ENNReal.ofReal_mul (by positivity), Real.rpow_add hy.1, Real.rpow_one]
    apply ENNReal.ofReal_le_ofReal
    change 2 / (y^(-a)*f y*(o^2*y*(1-y))) * (f M*(y^(-a)*y/(-a+1))) ≤ _
    dsimp only [C]
    field_simp
    have hlow : f m ≤ f y := hmin ⟨hy.1.le,hy.2.le⟩
    have hh : 2 * f m ≤ 4 * f y * (1-y) := by
      calc
        2 * f m ≤ 2 * f y := by nlinarith
        _ ≤ 4 * f y * (1-y) := by
          nlinarith [mul_nonneg hfy.le (show 0 ≤ (1/2:ℝ)-y by linarith [hy.2])]
    exact (div_le_div_of_nonneg_right hh (le_of_lt ho')).trans_eq (by ring)
theorem OMA.solution : type_of% @OMA.S_mo_372309.main := by
  intro u i o ho
  exact ⟨test _ _ _ ho, test _ _ _ ho⟩
