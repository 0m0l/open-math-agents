import OMAStatements.S_mo_484099
import Mathlib

/-!
The integrand ‖x + z‖ - ‖z‖ is bounded by ‖x‖, which gives integrability and the upper bound.
‖z‖ is integrable since ‖z‖ ≤ Σ_j |z j| and each coordinate is standard Gaussian. For the lower
bound, every coordinate satisfies |x i| = |E (x i + z i)| ≤ E |x i + z i| ≤ E ‖x + z‖, so
‖x‖ ≤ E ‖x + z‖ and F x ≥ ‖x‖ - E ‖z‖ ≥ ‖x‖ / 2 by the hypothesis.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_484099.main := by
  intro n x hx
  unfold OMA.S_mo_484099.F
  rw [show OMA.S_mo_484099.gauss n = Measure.pi (fun _ : Fin n => gaussianReal 0 1) from rfl]
    at hx ⊢
  have hcoord : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ => z i)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
    fun _ => integrable_eval IsGaussian.integrable_id
  have hnorm : Integrable (fun z : Fin n → ℝ => ‖z‖)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (hcoord j).norm)
      continuous_norm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    show ‖‖z‖‖ ≤ ∑ j, ‖z j‖
    rw [norm_norm]
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (z j))).2
      fun i => Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
  have hInt : Integrable (fun z : Fin n → ℝ => ‖x + z‖ - ‖z‖)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    refine Integrable.mono' (integrable_const ‖x‖)
      (by fun_prop : Continuous fun z : Fin n → ℝ => ‖x + z‖ - ‖z‖).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    show ‖‖x + z‖ - ‖z‖‖ ≤ ‖x‖
    have h := abs_norm_sub_norm_le (x + z) z
    rwa [add_sub_cancel_right, ← Real.norm_eq_abs] at h
  have hxz : Integrable (fun z : Fin n → ℝ => ‖x + z‖)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
    (hInt.add hnorm).congr (ae_of_all _ fun z => by simp)
  have hsplit : ∫ z, (‖x + z‖ - ‖z‖) ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
      ∫ z, ‖x + z‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) -
        ∫ z, ‖z‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
    integral_sub hxz hnorm
  have hlow : ‖x‖ ≤ ∫ z, ‖x + z‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    refine (pi_norm_le_iff_of_nonneg (integral_nonneg fun z => norm_nonneg _)).2 fun i => ?_
    have h1 : ∫ z : Fin n → ℝ, (x i + z i) ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
        x i := by
      have h0 : ∫ z : Fin n → ℝ, z i ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = 0 :=
        (integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
          aestronglyMeasurable_id).trans integral_id_gaussianReal
      rw [integral_add (integrable_const _) (hcoord i), h0]
      simp
    calc ‖x i‖ = |∫ z : Fin n → ℝ, (x i + z i) ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))| := by
          rw [h1, Real.norm_eq_abs]
      _ ≤ ∫ z : Fin n → ℝ, |x i + z i| ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, ‖x + z‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
          integral_mono ((integrable_const (x i)).add (hcoord i)).abs hxz
            fun z => norm_le_pi_norm (x + z) i
  have hup : ∫ z, (‖x + z‖ - ‖z‖) ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤ ‖x‖ := by
    calc ∫ z, (‖x + z‖ - ‖z‖) ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))
        ≤ ∫ _z : Fin n → ℝ, ‖x‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
          integral_mono hInt (integrable_const _) fun z => by
            have := norm_add_le x z
            linarith
      _ = ‖x‖ := by simp
  constructor
  · rw [hsplit]
    linarith
  · exact hup
