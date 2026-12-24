import OMAStatements.S_arxiv_2103_02890

open MeasureTheory Set OMA.S_arxiv_2103_02890
open scoped ENNReal NNReal InnerProductSpace

namespace OMA.P_arxiv_2103_02890

noncomputable def originMass : Measure (Space 1) :=
  (⊤ : ℝ≥0∞) • Measure.dirac 0

lemma area_originMass (f : Space 1 → ℂ) : area originMass 1 f = 0 := by
  funext ζ
  have hnot : (0 : Space 1) ∉ approach ζ := by
    simp [approach]
  have hrestrict : originMass.restrict (approach ζ) = 0 := by
    rw [Measure.restrict_eq_zero, originMass, Measure.smul_apply, Measure.dirac_apply]
    simp [Set.indicator_of_notMem hnot]
  simp [area, hrestrict]

lemma originMass_bounded : areaBounded 0 1 1 1 originMass := by
  refine ⟨0, ?_⟩
  intro f _ _
  rw [area_originMass f]
  have hm : AEMeasurable (0 : Sphere 1 → ℝ≥0∞) (surface 1) :=
    measurable_const.aemeasurable
  simp [inLp, pIntegral, hm]

lemma normalize_apply_ne_top {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Set X) : OMA.S_arxiv_2103_02890.normalize μ s ≠ ⊤ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  calc
    OMA.S_arxiv_2103_02890.normalize μ s ≤ OMA.S_arxiv_2103_02890.normalize μ univ :=
      measure_mono (subset_univ s)
    _ ≤ 1 := by
      rw [OMA.S_arxiv_2103_02890.normalize, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_le_one _

lemma origin_mem_bergmanBall : (0 : Space 1) ∈ bergmanBall 0 1 := by
  have ht : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq]
    apply div_pos
    · exact sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
    · positivity
  simpa [bergmanBall, ball] using ht

lemma rho_originMass : rho 0 originMass 1 0 = ⊤ := by
  rw [rho, originMass, Measure.smul_apply, Measure.dirac_apply_of_mem origin_mem_bergmanBall,
    smul_eq_mul, mul_one]
  exact ENNReal.top_div_of_ne_top (normalize_apply_ne_top _ _)

end OMA.P_arxiv_2103_02890

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2103_02890.main) := by
  intro h
  open OMA.P_arxiv_2103_02890 in
  obtain ⟨C, hC⟩ :=
    ((h 1 0 1 1 1 1 originMass (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1 le_rfl le_rfl).mp originMass_bounded
  have hzero : (0 : Space 1) ∈ ball 1 := by
    simp [ball]
  have hbound := hC 0 hzero
  norm_num [OMA.P_arxiv_2103_02890.rho_originMass] at hbound
