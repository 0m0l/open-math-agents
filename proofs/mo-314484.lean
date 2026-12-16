import OMAStatements.S_mo_314484
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open OMA.S_mo_314484 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_314484.main := by
  intro E _ μ n k ω ω' bound c x₀ s hs hmeas hω_int hω'_meas hbound hbound_int hdiff
  refine ⟨?_, ?_⟩
  · intro v
    let ev : ContinuousAlternatingMap ℝ (Fin n → ℝ) ℝ (Fin k) →L[ℝ] ℝ :=
      { toFun := fun α => α v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_eval_const v }
    have hcomm := ev.integral_comp_comm hω_int
    change c * ev (∫ t, ω t x₀ ∂μ) = c * ∫ t, ev (ω t x₀) ∂μ
    rw [hcomm]
  · have hfd : HasFDerivAt (fun x => ∫ t, ω t x ∂μ) (∫ t, ω' t x₀ ∂μ) x₀ :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le hs hmeas hω_int hω'_meas hbound hbound_int
        hdiff
    exact hfd.const_smul c
