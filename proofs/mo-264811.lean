import OMAStatements.S_mo_264811

open OMA.S_mo_264811
open Set MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_264811

noncomputable def f : ℝ × ℝ → ℝ :=
  {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1⁻¹}.indicator (fun _ => 1)

lemma mf : Measurable f := by
  apply measurable_const.indicator
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst.inv)

lemma moment (p : ℝ) (hp : 0 < p) (t : ℝ) :
    sliceMoment p f t = ENNReal.ofReal t⁻¹ := by
  unfold sliceMoment
  have h : (fun x : ℝ => ‖f (t, x)‖ₑ ^ p) =
      (Ioo 0 t⁻¹).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) t⁻¹
    · simp [f, hx, mem_Ioo.mp hx]
    · simp [f, hx, show ¬ (0 < x ∧ x < t⁻¹) from hx, ENNReal.zero_rpow_of_pos hp]
  rw [h, lintegral_indicator_const measurableSet_Ioo, one_mul, Real.volume_Ioo, sub_zero]

lemma weak_le (p : ℝ) (hp : 0 < p) : weakMixed p f ≤ 1 := by
  unfold weakMixed
  rw [← ENNReal.one_rpow p⁻¹]
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp.le)
  apply iSup_le
  intro a
  by_cases ha : a = 0
  · simp [ha]
  by_cases ht : a = ∞
  · simp [ht]
  have hap : 0 < a.toReal := ENNReal.toReal_pos ha ht
  have hsub : {t : ℝ | a < sliceMoment p f t} ⊆ Ioo 0 a.toReal⁻¹ := by
    intro t h
    change a < sliceMoment p f t at h
    rw [moment p hp, ENNReal.lt_ofReal_iff_toReal_lt ht] at h
    have htp : 0 < t := inv_pos.mp (hap.trans h)
    exact ⟨htp, (lt_inv_comm₀ htp hap).2 h⟩
  calc
    a * volume {t : ℝ | a < sliceMoment p f t}
        ≤ a * volume (Ioo 0 a.toReal⁻¹) := mul_le_mul_right (measure_mono hsub) a
    _ = 1 := by
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_inv_of_pos hap,
        ENNReal.ofReal_toReal ht, ENNReal.mul_inv_cancel ha ht]

lemma weak_zero (p : ℝ) (hp : 0 < p) : weakMixed p 0 = 0 := by
  have h (t : ℝ) : sliceMoment p 0 t = 0 := by
    simp [sliceMoment, ENNReal.zero_rpow_of_pos hp]
  simp [weakMixed, h, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]

lemma k_le_one (s : ℝ) : mixedK s f ≤ 1 := by
  unfold mixedK
  exact (iInf_le _ ⟨f, mf⟩).trans (by
    simpa [weak_zero 3 (by norm_num)] using weak_le (3 / 2) (by norm_num))

lemma k_le_s (s : ℝ) : mixedK s f ≤ ENNReal.ofReal s := by
  unfold mixedK
  exact (iInf_le _ ⟨0, measurable_const⟩).trans (by
    simp only [weak_zero (3 / 2) (by norm_num), zero_add, sub_zero]
    simpa using mul_le_mul_right (weak_le 3 (by norm_num)) (ENNReal.ofReal s))

lemma interpolates : interpolationSquare f < ∞ := by
  unfold interpolationSquare
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  apply ENNReal.add_lt_top.mpr
  constructor
  · calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro s hs
        have h := (ENNReal.div_le_div_right (k_le_s s) (ENNReal.ofReal s)).trans
          ENNReal.div_self_le_one
        simpa using pow_le_pow_left' h 2
      _ < ∞ := by simp [setLIntegral_const, Real.volume_Ioc]
  · have hi := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (c := 1) (by norm_num)
    calc
      _ ≤ ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ (-2 : ℝ)) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro s hs
        have hs0 : 0 < s := zero_lt_one.trans hs
        calc
          _ ≤ (1 / ENNReal.ofReal s) ^ (2 : ℕ) :=
            pow_le_pow_left' (ENNReal.div_le_div_right (k_le_one s) (ENNReal.ofReal s)) 2
          _ = _ := by
            rw [ENNReal.div_eq_inv_mul, mul_one, ← ENNReal.ofReal_inv_of_pos hs0,
              ← ENNReal.ofReal_pow (inv_nonneg.mpr hs0.le),
              Real.rpow_neg_eq_inv_rpow, Real.rpow_two]
      _ < ∞ := by
        apply (hasFiniteIntegral_iff_ofReal _).mp hi.2
        exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
          Real.rpow_nonneg (zero_lt_one.trans hs).le _

lemma not_square : ¬ mixedSquare f < ∞ := by
  intro h
  unfold mixedSquare at h
  simp_rw [moment 2 (by norm_num)] at h
  apply not_integrableOn_Ioi_inv (a := 0)
  refine ⟨measurable_id.inv.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal _).mpr
  · exact (setLIntegral_le_lintegral (Ioi (0 : ℝ)) (fun t => ENNReal.ofReal t⁻¹)).trans_lt h
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => inv_nonneg.mpr (le_of_lt ht)

end OMA.P_mo_264811

open OMA.P_mo_264811

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264811.main) := by
  intro h
  have hm : f ∈ {g : ℝ × ℝ → ℝ | Measurable g ∧ interpolationSquare g < ∞} := ⟨mf, interpolates⟩
  rw [h] at hm
  exact not_square hm.2
