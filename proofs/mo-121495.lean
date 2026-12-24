import OMAStatements.S_mo_121495
import Mathlib

/-!
A deterministic field works: on the one-point probability space take
`X x _ = expNegInvGlue (x 0)`. Every finite-dimensional law is a Dirac measure, which is
Gaussian. The sample path is smooth, vanishes on the open set `{x | x 0 < 0}` and is positive
at the point with all coordinates `1`, so by the identity theorem it is not analytic.
-/

open MeasureTheory ProbabilityTheory in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_121495.main := by
  intro d hd
  let i0 : Fin d := ⟨0, hd⟩
  let f : (Fin d → ℝ) → ℝ := fun x => expNegInvGlue (x i0)
  have hcd : ContDiff ℝ ∞ f := (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_apply ℝ ℝ i0)
  have hna : ¬ AnalyticOnNhd ℝ f Set.univ := by
    intro ha
    have hev : f =ᶠ[nhds (fun _ => (-1:ℝ))] 0 := by
      have hopen : IsOpen {x : Fin d → ℝ | x i0 < 0} :=
        isOpen_lt (continuous_apply i0) continuous_const
      filter_upwards [hopen.mem_nhds (show (fun _ : Fin d => (-1:ℝ)) i0 < 0 by norm_num)]
        with x hx
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hx)
    have h1 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hev (Set.mem_univ (fun _ => (1:ℝ)))
    have h2 : 0 < f (fun _ => (1:ℝ)) := expNegInvGlue.pos_of_pos one_pos
    rw [h1] at h2
    simp at h2
  refine ⟨Unit, inferInstance, Measure.dirac (), fun x _ => f x, inferInstance,
    ⟨fun I => ⟨?_⟩⟩, ae_of_all _ (fun _ => ⟨hcd, hna⟩)⟩
  show IsGaussian (Measure.map (fun _ : Unit => I.restrict f) (Measure.dirac ()))
  rw [Measure.map_dirac' measurable_const]
  infer_instance
