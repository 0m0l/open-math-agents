import OMAReductions.R_mo_425917_R2

/-! Credit: @bigdegenenergy. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private lemma beta_uniform : betaMeasure 1 1 = volume.restrict (Ioc (0 : ℝ) 1) := by
  have hb : beta 1 1 = 1 := by
    simp [beta, one_add_one_eq_two, Real.Gamma_one]
  have hp : betaPDF 1 1 = (Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) := by
    ext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp [betaPDF, betaPDFReal, hb, hx.1, hx.2, hx]
    · have hh : ¬(0 < x ∧ x < 1) := hx
      simp [betaPDF, betaPDFReal, hh, hx]
  rw [betaMeasure, hp, withDensity_indicator_one measurableSet_Ioo,
    restrict_Ioo_eq_restrict_Ioc]

private lemma shifted_half :
    (volume.restrict (Ioc (0 : ℝ) (1 / 2))).map (fun x => x + 1 / 2) =
      volume.restrict (Ioc (1 / 2 : ℝ) 1) := by
  have h : MeasurePreserving (fun x : ℝ => x + 1 / 2) volume volume :=
    ⟨by fun_prop, map_add_right_eq_self volume (1 / 2 : ℝ)⟩
  have hs : (fun x : ℝ => x + 1 / 2) ⁻¹' Ioc (1 / 2 : ℝ) 1 = Ioc 0 (1 / 2) := by
    ext x
    change (1 / 2 < x + 1 / 2 ∧ x + 1 / 2 ≤ 1) ↔ (0 < x ∧ x ≤ 1 / 2)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hr := (h.restrict_preimage (s := Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc).map_eq
  rwa [hs] at hr

private lemma half_weight : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem OMA.solution : OMA.R_mo_425917_R2.H1 := by
  dsimp only [OMA.R_mo_425917_R2.H1]
  have hcancel : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
    ENNReal.inv_mul_cancel (by norm_num) (by simp)
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_, ?_, ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      half_weight, smul_eq_mul, mul_comm, hcancel]
  · simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, one_add_one_eq_two, hcancel]
  · intro c hc
    have hh := congrArg (fun m : Measure ℝ => m {c}) hc
    rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton c),
      Measure.dirac_apply_of_mem (mem_singleton c)] at hh
    have hz : volume ({c} ∩ Ioc (0 : ℝ) (1 / 2)) = 0 :=
      measure_mono_null inter_subset_left (measure_singleton c)
    rw [hz] at hh
    simp at hh
  · intro c hc
    have hh := congrArg (fun m : Measure ℝ => m {0}) hc
    have ht : (1 / 2 : ℝ) ∉ ({0} : Set ℝ) := by norm_num
    have hv : ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (1 / 2)) : Measure ℝ)
        ({0} : Set ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (mem_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [ht]
    change ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (1 / 2)) : Measure ℝ)
      ({0} : Set ℝ) = Measure.dirac c {0} at hh
    rw [hv, Measure.dirac_apply' _ (measurableSet_singleton _)] at hh
    by_cases hmem : c ∈ ({0} : Set ℝ)
    · simp [hmem] at hh
    · simp [hmem] at hh
  · rw [Measure.conv_smul_right, Measure.conv_smul_left, smul_smul, hcancel, one_smul,
      Measure.conv_add, Measure.conv_dirac, Measure.conv_dirac]
    simp only [add_zero, Measure.map_id', shifted_half]
    rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num), beta_uniform]
