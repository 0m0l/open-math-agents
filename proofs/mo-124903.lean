import OMAStatements.S_mo_124903
import Mathlib

open OMA.S_mo_124903
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_124903.main := by
  intro Ω 𝓕 P _ 𝓕₁ hsub D d hD hd hbound hlim hmean
  obtain ⟨C, hC⟩ := hbound
  have hui : UnifIntegrable D 1 P := by
    intro ε hε
    refine ⟨(ε / ((C : ℝ) + 1)) ^ 2, by positivity, fun n s hs hμs => ?_⟩
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
    have h12 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
    calc eLpNorm (D n) 1 (P.restrict s)
        ≤ eLpNorm (D n) 2 (P.restrict s) *
            (P.restrict s Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ h12 (hD n).1.restrict
      _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal ((ε / ((C : ℝ) + 1)) ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [Measure.restrict_apply_univ]
          norm_num
          gcongr
          exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC n)
      _ ≤ ((C : ℝ≥0∞) + 1) * (ENNReal.ofReal ((ε / ((C : ℝ) + 1)) ^ 2)) ^ (1 / 2 : ℝ) := by
          gcongr
          exact le_self_add
      _ = ENNReal.ofReal ε := by
          have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
          have hq : 0 ≤ ε / ((C : ℝ) + 1) := div_nonneg hε.le hC1.le
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
            ← Real.rpow_two, ← Real.rpow_mul hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            Real.rpow_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add C.coe_nonneg zero_le_one,
            ← ENNReal.ofReal_mul hC1.le, mul_div_cancel₀ _ hC1.ne']
  have hL1 : Tendsto (fun n => eLpNorm (D n - d) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top (fun n => (hD n).1)
      (hd.mono_exponent one_le_two) hui hlim
  refine (ae_eq_condExp_of_forall_setIntegral_eq hsub (hd.integrable one_le_two)
    (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero).symm
  have h_tend : Tendsto (fun n => ∫ x in s, D n x ∂P) atTop (𝓝 (∫ x in s, d x ∂P)) :=
    tendsto_setIntegral_of_L1' d hd.1 (Eventually.of_forall fun n => (hD n).integrable one_le_two)
      hL1 s
  have h_zero : ∀ n, ∫ x in s, D n x ∂P = 0 := fun n => by
    rw [← setIntegral_condExp hsub ((hD n).integrable one_le_two) hs,
      setIntegral_congr_ae (hsub s hs) ((hmean n).mono fun x hx _ => hx)]
    simp
  simp_rw [h_zero] at h_tend
  have h_int_d : 0 = ∫ x in s, d x ∂P := tendsto_nhds_unique tendsto_const_nhds h_tend
  simpa using h_int_d
