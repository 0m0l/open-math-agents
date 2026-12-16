import OMAStatements.S_mo_136735
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_136735.main := by
  intro X _ _ α s M normV normAv g hα0 hα1 hs hM hV hAv hg_cont hbdd1 hbdd2
  have hs_pos : 0 < s := by linarith
  have h1mα_pos : 0 < 1 - α := by linarith
  let F : ℝ → ℝ := fun t => ‖t ^ (1 - α) • g t‖ ^ s / t
  have hF_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ F t := fun t ht =>
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) s) (le_of_lt ht)
  have hF_cont : ContinuousOn F (Ioi (0 : ℝ)) := by
    have hpow : ContinuousOn (fun t : ℝ => t ^ (1 - α)) (Ioi (0 : ℝ)) := fun t ht =>
      (Real.continuousAt_rpow_const t (1 - α) (Or.inl (ne_of_gt ht))).continuousWithinAt
    have hsmul : ContinuousOn (fun t : ℝ => ‖t ^ (1 - α) • g t‖) (Ioi (0 : ℝ)) :=
      continuous_norm.comp_continuousOn (hpow.smul hg_cont)
    have hpow_s : ContinuousOn (fun t : ℝ => ‖t ^ (1 - α) • g t‖ ^ s) (Ioi (0 : ℝ)) :=
      (Real.continuous_rpow_const (le_of_lt hs_pos)).comp_continuousOn hsmul
    exact hpow_s.div continuousOn_id fun t ht => ne_of_gt ht
  -- Pointwise bounds on (0, ∞)
  have hF_le1 : ∀ t : ℝ, 0 < t → F t ≤ (M * normAv) ^ s * t ^ ((1 - α) * s - 1) := by
    intro t ht
    have hnorm : ‖t ^ (1 - α) • g t‖ ≤ t ^ (1 - α) * (M * normAv) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
      exact mul_le_mul_of_nonneg_left (hbdd1 t ht) (le_of_lt (Real.rpow_pos_of_pos ht _))
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm (le_of_lt hs_pos)
    rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos ht _)) (mul_nonneg hM hAv),
      ← Real.rpow_mul (le_of_lt ht)] at hpow
    have hdiv : ‖t ^ (1 - α) • g t‖ ^ s / t ≤
        t ^ ((1 - α) * s) * (M * normAv) ^ s / t :=
      div_le_div_of_nonneg_right hpow (le_of_lt ht)
    have hrew : t ^ ((1 - α) * s) * (M * normAv) ^ s / t =
        (M * normAv) ^ s * t ^ ((1 - α) * s - 1) := by
      rw [Real.rpow_sub ht, Real.rpow_one]
      ring
    rwa [hrew] at hdiv
  have hF_le2 : ∀ t : ℝ, 0 < t → F t ≤ (M * normV) ^ s * t ^ (-α * s - 1) := by
    intro t ht
    have hnorm : ‖t ^ (1 - α) • g t‖ ≤ t ^ (-α) * (M * normV) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
      have hsplit : t ^ (1 - α) = t ^ (-α) * t := by
        have : 1 - α = -α + 1 := by ring
        rw [this, Real.rpow_add ht, Real.rpow_one]
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbdd2 t ht) (le_of_lt (Real.rpow_pos_of_pos ht _))
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm (le_of_lt hs_pos)
    rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos ht _)) (mul_nonneg hM hV),
      ← Real.rpow_mul (le_of_lt ht)] at hpow
    have hdiv : ‖t ^ (1 - α) • g t‖ ^ s / t ≤ t ^ (-α * s) * (M * normV) ^ s / t :=
      div_le_div_of_nonneg_right hpow (le_of_lt ht)
    have hrew : t ^ (-α * s) * (M * normV) ^ s / t = (M * normV) ^ s * t ^ (-α * s - 1) := by
      rw [Real.rpow_sub ht, Real.rpow_one]
      ring
    rwa [hrew] at hdiv
  -- Part A: Integrability & bound on Ioc 0 1
  have hint_dom1 : IntegrableOn (fun t : ℝ => (M * normAv) ^ s * t ^ ((1 - α) * s - 1))
      (Ioc (0 : ℝ) 1) volume := by
    have hbase : IntervalIntegrable (fun t : ℝ => t ^ ((1 - α) * s - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith [mul_pos h1mα_pos hs_pos])
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hbase
    exact hbase.const_mul _
  have hint_F1 : IntegrableOn F (Ioc (0 : ℝ) 1) volume := by
    refine hint_dom1.mono'
      ((hF_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg t ht.1)]
    exact hF_le1 t ht.1
  have hbound1 : (∫ t in Ioc (0 : ℝ) 1, F t) ≤ (M * normAv) ^ s / ((1 - α) * s) := by
    have hmono : (∫ t in Ioc (0 : ℝ) 1, F t) ≤
        ∫ t in Ioc (0 : ℝ) 1, (M * normAv) ^ s * t ^ ((1 - α) * s - 1) :=
      setIntegral_mono_on hint_F1 hint_dom1 measurableSet_Ioc fun t ht => hF_le1 t ht.1
    have hcalc : (∫ t in Ioc (0 : ℝ) 1, (M * normAv) ^ s * t ^ ((1 - α) * s - 1)) =
        (M * normAv) ^ s / ((1 - α) * s) := by
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith [mul_pos h1mα_pos hs_pos]))]
      have hne : (1 - α) * s ≠ 0 := ne_of_gt (mul_pos h1mα_pos hs_pos)
      have hexp : (1 - α) * s - 1 + 1 = (1 - α) * s := by ring
      rw [hexp, Real.one_rpow, Real.zero_rpow hne, sub_zero]
      ring
    linarith
  -- Part B: Integrability & bound on Ioi 1
  have hint_dom2 : IntegrableOn (fun t : ℝ => (M * normV) ^ s * t ^ (-α * s - 1))
      (Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [mul_pos hα0 hs_pos]) zero_lt_one).const_mul _
  have hint_F2 : IntegrableOn F (Ioi (1 : ℝ)) volume := by
    refine hint_dom2.mono'
      ((hF_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg t ht0)]
    exact hF_le2 t ht0
  have hbound2 : (∫ t in Ioi (1 : ℝ), F t) ≤ (M * normV) ^ s / (α * s) := by
    have hmono : (∫ t in Ioi (1 : ℝ), F t) ≤
        ∫ t in Ioi (1 : ℝ), (M * normV) ^ s * t ^ (-α * s - 1) :=
      setIntegral_mono_on hint_F2 hint_dom2 measurableSet_Ioi fun t ht =>
        hF_le2 t (lt_trans zero_lt_one ht)
    have hcalc : (∫ t in Ioi (1 : ℝ), (M * normV) ^ s * t ^ (-α * s - 1)) =
        (M * normV) ^ s / (α * s) := by
      rw [MeasureTheory.integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith [mul_pos hα0 hs_pos]) zero_lt_one]
      have hexp : -α * s - 1 + 1 = -(α * s) := by ring
      rw [hexp, Real.one_rpow]
      ring
    linarith
  -- Combine Ioi 0 = Ioc 0 1 ∪ Ioi 1
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := Ioc_disjoint_Ioi_same
  refine ⟨?_, ?_⟩
  · rw [hunion]
    exact hint_F1.union hint_F2
  · rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_F1 hint_F2]
    linarith
