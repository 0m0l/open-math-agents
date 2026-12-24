import OMAStatements.S_mo_366972
import Mathlib

open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_366972.main := by
  have hD : ∀ t : ℝ, HasDerivAt OMA.S_mo_366972.tailAntideriv (t ^ 4 * Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 4 + 4 * t ^ 3 + 12 * t ^ 2 + 24 * t + 24))
        (-(4 * t ^ 3 + 4 * (3 * t ^ 2) + 12 * (2 * t) + 24)) t := by
      have := ((((hasDerivAt_pow 4 t).add ((hasDerivAt_pow 3 t).const_mul 4)).add
        ((hasDerivAt_pow 2 t).const_mul 12)).add ((hasDerivAt_id t).const_mul 24)).add_const 24
      refine this.neg.congr_deriv ?_
      norm_num
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * -1) t :=
      (hasDerivAt_neg t).exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hT : Tendsto OMA.S_mo_366972.tailAntideriv atTop (nhds 0) := by
    have h := fun n => Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    have := ((((h 4).add ((h 3).const_mul 4)).add ((h 2).const_mul 12)).add
      ((h 1).const_mul 24)).add ((h 0).const_mul 24)
    have := this.neg
    simp only [mul_zero, add_zero, neg_zero] at this
    refine this.congr (fun t => ?_)
    unfold OMA.S_mo_366972.tailAntideriv
    ring
  refine ⟨⟨?_, ?_⟩, fun t => ⟨hD t, hT⟩, ?_, ?_⟩
  · intro s
    refine ⟨by ring, ?_⟩
    simp only [Complex.sub_re]
    norm_num
    constructor <;> intro h <;> linarith
  · intro N hN
    have hpi := Real.pi_pos
    have g1 : Real.Gamma 1 = 1 := Real.Gamma_one
    have g2 : Real.Gamma 2 = 1 := Real.Gamma_two
    have g3 : Real.Gamma 3 = 2 := by
      have h := Real.Gamma_nat_eq_factorial 2
      have e : ((2:ℕ):ℝ) + 1 = 3 := by norm_num
      rw [e] at h
      simpa using h
    refine ⟨?_, ?_, ?_⟩
    · unfold OMA.S_mo_366972.prefac
      norm_num [g1, g2, g3, zpow_neg]
      field_simp
      try ring
    · norm_num [zpow_neg]
      field_simp
      try ring
    · norm_num [zpow_neg]
      field_simp
      try ring
  · intro M x K hM hx hK hb
    have hx0 : 0 < x := by linarith
    have he : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi x) := by
      simpa using exp_neg_integrableOn_Ioi x one_pos
    have h4 : IntegrableOn (fun t : ℝ => t ^ 4 * Real.exp (-t)) (Ioi x) :=
      integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hD t)
        (fun t _ => mul_nonneg (by positivity) (Real.exp_pos _).le) hT
    have i4 : ∫ t in Ioi x, t ^ 4 * Real.exp (-t) = 0 - OMA.S_mo_366972.tailAntideriv x :=
      integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hD t)
        (fun t _ => mul_nonneg (by positivity) (Real.exp_pos _).le) hT
    have hKm : AEStronglyMeasurable K (volume.restrict (Ioi x)) :=
      (hK.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    have hz : ∀ t : ℝ, x < t → 0 ≤ t ^ (-2 : ℤ) ∧ t ^ (-2 : ℤ) ≤ 1 := by
      intro t ht
      have h1 : (1:ℝ) ≤ t := by linarith
      refine ⟨by positivity, ?_⟩
      rw [zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_zpow₀ h1 (by norm_num))
    have a1 : ∀ t : ℝ, x < t → 0 ≤ t ^ (-2 : ℤ) * K t ∧ t ^ (-2 : ℤ) * K t ≤ M * Real.exp (-t) := by
      intro t ht
      have hk := hb t ht.le
      refine ⟨mul_nonneg (hz t ht).1 hk.1, ?_⟩
      calc t ^ (-2 : ℤ) * K t ≤ 1 * K t := mul_le_mul_of_nonneg_right (hz t ht).2 hk.1
        _ ≤ _ := by rw [one_mul]; exact hk.2
    have a2 : ∀ t : ℝ, x < t → 0 ≤ t ^ 4 * K t ∧ t ^ 4 * K t ≤ M * (t ^ 4 * Real.exp (-t)) := by
      intro t ht
      have hk := hb t ht.le
      refine ⟨mul_nonneg (by positivity) hk.1, ?_⟩
      calc t ^ 4 * K t ≤ t ^ 4 * (M * Real.exp (-t)) := mul_le_mul_of_nonneg_left hk.2 (by positivity)
        _ = _ := by ring
    have I1 : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℤ) * K t) (Ioi x) := by
      refine Integrable.mono' (he.const_mul M) ?_ ?_
      · exact (Measurable.aestronglyMeasurable (by fun_prop)).mul hKm
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        rw [Real.norm_of_nonneg (a1 t ht).1]
        exact (a1 t ht).2
    have I2 : IntegrableOn (fun t : ℝ ↦ t ^ 4 * K t) (Ioi x) := by
      refine Integrable.mono' (h4.const_mul M) ?_ ?_
      · exact (Measurable.aestronglyMeasurable (by fun_prop)).mul hKm
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        rw [Real.norm_of_nonneg (a2 t ht).1]
        exact (a2 t ht).2
    refine ⟨I1, I2, ?_, ?_, ?_, ?_⟩
    · exact setIntegral_nonneg measurableSet_Ioi (fun t ht => (a1 t ht).1)
    · calc _ ≤ ∫ t in Ioi x, M * Real.exp (-t) :=
            setIntegral_mono_on I1 (he.const_mul M) measurableSet_Ioi (fun t ht => (a1 t ht).2)
        _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi]
    · exact setIntegral_nonneg measurableSet_Ioi (fun t ht => (a2 t ht).1)
    · calc _ ≤ ∫ t in Ioi x, M * (t ^ 4 * Real.exp (-t)) :=
            setIntegral_mono_on I2 (h4.const_mul M) measurableSet_Ioi (fun t ht => (a2 t ht).2)
        _ = _ := by
          rw [integral_const_mul, i4]
          unfold OMA.S_mo_366972.tailAntideriv
          ring
  · intro α β p X h
    linear_combination ((1 - p * X) * (1 - X) * (2 * X + (α * β + 1) * X ^ 2)) * h
