import OMAStatements.S_mo_278530
import Mathlib

open MeasureTheory Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s hu
  have hsm : StronglyMeasurable f :=
    stronglyMeasurable_of_tendsto atTop (fun n => (s n).stronglyMeasurable)
      (tendsto_pi_nhds.2 fun x => hu.tendsto_at x)
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.1 hu) 1 one_pos |>.exists_forall_of_atTop
  have hint : ∀ n, Integrable (fun x => s n x) μ := fun n => (s n).integrable_of_isFiniteMeasure
  have hfb : ∀ x, ‖f x‖ ≤ ‖s N x‖ + 1 := by
    intro x
    have := hN N le_rfl x
    rw [dist_eq_norm] at this
    calc ‖f x‖ ≤ ‖s N x‖ + ‖f x - s N x‖ := by
          have := norm_sub_norm_le (f x) (s N x); linarith
      _ ≤ ‖s N x‖ + 1 := by linarith
  have hfi : Integrable f μ := by
    refine Integrable.mono' ((hint N).norm.add (integrable_const 1)) hsm.aestronglyMeasurable ?_
    exact Eventually.of_forall hfb
  refine ⟨hfi, ?_⟩
  have heq : (fun n => (s n).integral μ) = fun n => ∫ x, s n x ∂μ := by
    funext n; exact ((s n).integral_eq_integral (hint n))
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖s N x‖ + 2)
    (Eventually.of_forall fun n => (s n).stronglyMeasurable.aestronglyMeasurable) ?_
    ((hint N).norm.add (integrable_const 2)) (Eventually.of_forall fun x => hu.tendsto_at x)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine Eventually.of_forall fun x => ?_
  have h1 := hN n hn x
  rw [dist_eq_norm] at h1
  have h2 := hfb x
  have h3 := norm_sub_norm_le (s n x) (f x)
  rw [norm_sub_rev] at h3
  linarith
