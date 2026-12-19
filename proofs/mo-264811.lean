import OMAStatements.S_mo_264811

namespace OMA.S_mo_264811

open Set MeasureTheory
open scoped ENNReal

private def region : Set (ℝ × ℝ) :=
  {z | 1 < z.1 ∧ 0 < z.2 ∧ z.2 < z.1⁻¹}

private noncomputable def witness : ℝ × ℝ → ℝ :=
  region.indicator (fun _ => 1)

private theorem witness_measurable : Measurable witness := by
  apply measurable_const.indicator
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.inv))

private theorem witness_moment (p : ℝ) (hp : 0 < p) (t : ℝ) :
    sliceMoment p witness t = if 1 < t then ENNReal.ofReal t⁻¹ else 0 := by
  classical
  by_cases ht : 1 < t
  · have heq : (fun x : ℝ => ‖witness (t, x)‖ₑ ^ p) =
        (Ioo 0 t⁻¹).indicator (1 : ℝ → ℝ≥0∞) := by
      funext x
      by_cases hx : x ∈ Ioo 0 t⁻¹
      · have htx : (t, x) ∈ region := ⟨ht, hx.1, hx.2⟩
        simp [witness, htx, hx]
      · have htx : (t, x) ∉ region := fun h => hx ⟨h.2.1, h.2.2⟩
        simp [witness, htx, hx, ENNReal.zero_rpow_of_pos hp]
    rw [sliceMoment, heq, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo,
      sub_zero, if_pos ht]
  · simp [sliceMoment, witness, region, ht, ENNReal.zero_rpow_of_pos hp]

private theorem weak_zero (p : ℝ) (hp : 0 < p) :
    weakMixed p (0 : ℝ × ℝ → ℝ) = 0 := by
  simp [weakMixed, sliceMoment, ENNReal.zero_rpow_of_pos hp,
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]

private theorem witness_weak (p : ℝ) (hp : 0 < p) : weakMixed p witness ≤ 1 := by
  apply ENNReal.rpow_le_one _ (inv_nonneg.mpr hp.le)
  refine iSup_le fun a => ?_
  by_cases hzero : a = 0
  · simp [hzero]
  by_cases htop : a = ∞
  · simp [htop]
  have ha : 0 < a.toReal := ENNReal.toReal_pos hzero htop
  have hsub : {t : ℝ | a < sliceMoment p witness t} ⊆ Ioo 0 a.toReal⁻¹ := by
    intro t ht
    change a < sliceMoment p witness t at ht
    rw [witness_moment p hp] at ht
    split at ht
    next ht1 =>
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hlt : a.toReal < t⁻¹ := ENNReal.toReal_lt_of_lt_ofReal ht
      exact ⟨ht0, (lt_inv_comm₀ ht0 ha).mpr hlt⟩
    next => exact (not_lt_of_ge bot_le ht).elim
  calc
    a * volume {t : ℝ | a < sliceMoment p witness t}
        ≤ a * volume (Ioo 0 a.toReal⁻¹) := mul_le_mul_right (measure_mono hsub) a
    _ = 1 := by
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_inv_of_pos ha,
        ENNReal.ofReal_toReal htop, ENNReal.mul_inv_cancel hzero htop]

private theorem witness_k_bounds (s : ℝ) :
    mixedK s witness ≤ 1 ∧ mixedK s witness ≤ ENNReal.ofReal s := by
  constructor
  · unfold mixedK
    apply (iInf_le _ ⟨witness, witness_measurable⟩).trans
    simpa [weak_zero 3 (by norm_num)] using witness_weak (3 / 2) (by norm_num)
  · unfold mixedK
    apply (iInf_le _ ⟨0, measurable_const⟩).trans
    simpa [weak_zero (3 / 2) (by norm_num)] using
      mul_le_mul_right (witness_weak 3 (by norm_num)) (ENNReal.ofReal s)

private theorem witness_interpolation : interpolationSquare witness < ∞ := by
  let F : ℝ → ℝ≥0∞ := fun s => (mixedK s witness / ENNReal.ofReal s) ^ (2 : ℕ)
  have hsmall : (∫⁻ s in Ioc (0 : ℝ) 1, F s) < ∞ := by
    apply lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc
      (g := fun _ => 1) ?_)
    · simp [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioc]
    · intro s _
      have h : mixedK s witness / ENNReal.ofReal s ≤ 1 :=
        (ENNReal.div_le_div_right (witness_k_bounds s).2 _).trans ENNReal.div_self_le_one
      simpa [F] using pow_le_pow_left' h 2
  have hlarge : (∫⁻ s in Ioi (1 : ℝ), F s) < ∞ := by
    have hInt := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
      (c := (1 : ℝ)) zero_lt_one
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun s : ℝ => s ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact Real.rpow_nonneg (zero_lt_one.trans hs).le _
    apply lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi
      (g := fun s : ℝ => ENNReal.ofReal (s ^ (-2 : ℝ))) ?_)
      ((hasFiniteIntegral_iff_ofReal hnonneg).mp hInt.hasFiniteIntegral)
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    have h := pow_le_pow_left' (ENNReal.div_le_div_right (witness_k_bounds s).1
      (ENNReal.ofReal s)) 2
    refine h.trans_eq ?_
    rw [one_div, ← ENNReal.ofReal_inv_of_pos hs0,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hs0.le),
      Real.rpow_neg hs0.le, Real.rpow_two, inv_pow]
  have hcover : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi 1 := by
    ext s
    simp [mem_Ioi]
  change (∫⁻ s in Ioi (0 : ℝ), F s) < ∞
  rw [hcover]
  exact (lintegral_union_le F _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hsmall, hlarge⟩)

private theorem witness_not_mixed : ¬ mixedSquare witness < ∞ := by
  intro h
  have hrestrict : (∫⁻ t in Ioi (1 : ℝ), sliceMoment 2 witness t) < ∞ :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt h
  have heq : (∫⁻ t in Ioi (1 : ℝ), sliceMoment 2 witness t) =
      ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal t⁻¹ := by
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [witness_moment 2 (by norm_num), if_pos (show 1 < t from ht)]
  rw [heq] at hrestrict
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun t : ℝ => t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (zero_lt_one.trans ht).le
  apply not_integrableOn_Ioi_inv (a := 1)
  exact ⟨measurable_id.inv.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr hrestrict⟩

end OMA.S_mo_264811

open OMA.S_mo_264811 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264811.main) := by
  intro h
  exact witness_not_mixed ((Set.ext_iff.mp h witness).mp
    ⟨witness_measurable, witness_interpolation⟩).2
