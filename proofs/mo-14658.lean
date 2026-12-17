import OMAStatements.S_mo_14658
import Mathlib.Probability.Moments.CovarianceBilinDual
import Mathlib.Probability.Distributions.Gaussian.Fernique

open MeasureTheory ProbabilityTheory

lemma OMA.aux_mean_var (μ ν : Measure (ℝ × ℝ)) [IsGaussian μ] [IsGaussian ν]
    (L : StrongDual ℝ (ℝ × ℝ)) (h : μ.map L = ν.map L) :
    μ[L] = ν[L] ∧ covarianceBilinDual μ L L = covarianceBilinDual ν L L := by
  have hμ : MemLp id 2 μ := IsGaussian.memLp_two_id
  have hν : MemLp id 2 ν := IsGaussian.memLp_two_id
  rw [covarianceBilinDual_self_eq_variance hμ, covarianceBilinDual_self_eq_variance hν,
    ← variance_id_map L.continuous.measurable.aemeasurable,
    ← variance_id_map L.continuous.measurable.aemeasurable, h]
  refine ⟨?_, rfl⟩
  have h1 : μ[L] = ∫ x, x ∂(μ.map L) := by
    exact (integral_map (f := fun x : ℝ => x) L.continuous.measurable.aemeasurable aestronglyMeasurable_id).symm
  have h2 : ν[L] = ∫ x, x ∂(ν.map L) := by
    exact (integral_map (f := fun x : ℝ => x) L.continuous.measurable.aemeasurable aestronglyMeasurable_id).symm
  rw [h1, h2, h]

theorem OMA.solution : type_of% @OMA.S_mo_14658.main := by
  intro μ ν _ _ a b ha hb h1 h2 h3
  set f : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ
  set s : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hdec : ∀ L : StrongDual ℝ (ℝ × ℝ), L = L (1, 0) • f + L (0, 1) • s := by
    intro L
    ext <;> simp [f, s]
  have hM : ⇑(a • f + b • s) = fun p : ℝ × ℝ ↦ a * p.1 + b * p.2 := by
    funext p; simp [f, s]
  obtain ⟨mf, vf⟩ := OMA.aux_mean_var μ ν f h1
  obtain ⟨ms, vs⟩ := OMA.aux_mean_var μ ν s h2
  obtain ⟨-, vM⟩ := OMA.aux_mean_var μ ν (a • f + b • s) (by rw [hM]; exact h3)
  have hfs : covarianceBilinDual μ f s = covarianceBilinDual ν f s := by
    have cμ := covarianceBilinDual_comm (μ := μ) s f
    have cν := covarianceBilinDual_comm (μ := ν) s f
    simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at vM
    rw [cμ, cν] at vM
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have : 2 * (a * b) * (covarianceBilinDual μ f s - covarianceBilinDual ν f s) = 0 := by
      linear_combination vM - a * a * vf - b * b * vs
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hab)
    · linarith
  apply Measure.ext_of_charFunDual
  funext L
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  have hmean : μ[L] = ν[L] := by
    rw [hdec L]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((IsGaussian.integrable_dual μ f).const_mul _)
        ((IsGaussian.integrable_dual μ s).const_mul _),
      integral_add ((IsGaussian.integrable_dual ν f).const_mul _)
        ((IsGaussian.integrable_dual ν s).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, mf, ms]
  have hvar : Var[L; μ] = Var[L; ν] := by
    rw [← covarianceBilinDual_self_eq_variance (IsGaussian.memLp_two_id (μ := μ)),
      ← covarianceBilinDual_self_eq_variance (IsGaussian.memLp_two_id (μ := ν)), hdec L]
    simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [covarianceBilinDual_comm (μ := μ) s f, covarianceBilinDual_comm (μ := ν) s f,
      vf, vs, hfs]
  rw [integral_complex_ofReal, integral_complex_ofReal, hmean, hvar]
