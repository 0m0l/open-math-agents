import OMAStatements.S_mo_451217
import Mathlib

-- Problem: mo-451217
-- Upstream: https://mathoverflow.net/questions/451217
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory ProbabilityTheory OMA.S_mo_451217
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_451217.main := by
  intro Ω _ μ n γ hg X hm hi hl a
  let f := cauchyPDFReal 0 γ
  let F := fun x : Fin (n+1) → ℝ => ∏ i, f (x i)
  have hp : ∀ x, 0 ≤ f x := fun x => (cauchyPDF_pos 0 hg.ne' x).le
  have hP : ∀ x, 0 ≤ F x := fun x => Finset.prod_nonneg fun i _ => hp (x i)
  have hf : Integrable f := integrable_cauchyPDFReal 0
  have hF : Integrable F :=
    Integrable.fintype_prod (μ := fun _ : Fin (n+1) => volume)
      (f := fun _ => f) (fun _ => hf)
  have hd : Measure.pi (fun _ : Fin (n+1) => cauchyMeasure 0 γ) =
      volume.withDensity (fun x => ENNReal.ofReal (F x)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← ofReal_integral_eq_lintegral_ofReal hF.integrableOn
        (Filter.Eventually.of_forall hP)]
    unfold F
    rw [volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (E := fun _ : Fin (n+1) => ℝ) (fun _ => f),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg hp)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [cauchyMeasure_of_scale_ne_zero 0 hg.ne', withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Filter.Eventually.of_forall hp)]
    rfl
  have hb : MeasurableSet (below (m := n+1) a) := by
    unfold below
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le
      (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i) measurable_const
  have he : {ω | runningMax (fun i => X i ω) ≤ a} =
      (fun ω i => X i ω) ⁻¹' below a := by
    ext ω
    simp [runningMax, Finset.sup'_le_iff, below]
  have hj := hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)
  simp_rw [hl] at hj
  rw [he, measureReal_def, ← Measure.map_apply (measurable_pi_iff.mpr hm) hb,
    hj, hd, withDensity_apply _ hb,
    ← ofReal_integral_eq_lintegral_ofReal hF.integrableOn (Filter.Eventually.of_forall hP),
    ENNReal.toReal_ofReal (integral_nonneg hP)]
