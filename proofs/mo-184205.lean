import OMAStatements.S_mo_184205
import Mathlib

namespace OMA.MO184205

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

theorem lap_normsq (m : ℕ) :
    Δ (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 2) 0 = 2 * (m : ℝ) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin m) ℝ)]
  have h : ∀ v : EuclideanSpace ℝ (Fin m),
      iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 2) 0 ![v, v] =
        2 * ‖v‖ ^ 2 := by
    intro v
    have hfun : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 2) =
        ⇑((2 : ℝ) • innerSL ℝ (E := EuclideanSpace ℝ (Fin m))) := by
      funext x
      rw [fderiv_norm_sq_apply]
      ext w
      simp [two_smul]
    rw [iteratedFDeriv_two_apply, hfun, ContinuousLinearMap.fderiv]
    simp
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hb : ∀ i, ‖EuclideanSpace.basisFun (Fin m) ℝ i‖ = 1 := fun i =>
    (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.1 i
  simp only [h, hb]
  simp
  ring

theorem main' : ∀ (m : ℕ), 0 < m → ∀ r : ℝ, 0 < r → ¬ ∃ C : ℝ,
    ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ f →
      Δ f 0 = C * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        (f (r • (u : EuclideanSpace ℝ (Fin m))) - f 0)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere) := by
  intro m hm r hr
  rintro ⟨C, hC⟩
  have h := hC (fun x => ‖x‖ ^ 2) (contDiff_norm_sq ℝ)
  have e1 : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ‖r • (u : EuclideanSpace ℝ (Fin m))‖ ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 = r ^ 2 := by
    intro u
    rw [norm_smul, norm_eq_of_mem_sphere u, norm_zero, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  simp only [e1] at h
  rw [lap_normsq, integral_const] at h
  obtain ⟨φ, hin, hout⟩ : ∃ φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)),
      φ.rIn = r / 4 ∧ φ.rOut = r / 2 :=
    ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, rfl, rfl⟩
  have h2 := hC (fun x => 1 - φ x) (contDiff_const.sub φ.contDiff)
  have e2 : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (1 - φ (r • (u : EuclideanSpace ℝ (Fin m)))) - (1 - φ 0) = 1 := by
    intro u
    have hz : φ (r • (u : EuclideanSpace ℝ (Fin m))) = 0 := by
      apply φ.zero_of_le_dist
      rw [dist_zero_right, norm_smul, norm_eq_of_mem_sphere u, Real.norm_eq_abs, abs_of_pos hr,
        mul_one, hout]
      linarith
    have ho : φ 0 = 1 :=
      φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by rw [hin]; positivity))
    rw [hz, ho]
    ring
  simp only [e2] at h2
  have hl : Δ (fun x : EuclideanSpace ℝ (Fin m) => 1 - φ x) 0 = 0 := by
    have hev : (fun x : EuclideanSpace ℝ (Fin m) => 1 - φ x) =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      filter_upwards [φ.eventuallyEq_one] with x hx
      simp [hx]
    rw [(laplacian_congr_nhds hev).eq_of_nhds]
    simp
  rw [hl, integral_const] at h2
  simp only [smul_eq_mul, mul_one] at h h2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (2 : ℝ) * m = 0 := by rw [h, ← mul_assoc, ← h2, zero_mul]
  linarith

end OMA.MO184205

theorem OMA.solution : type_of% @OMA.S_mo_184205.main := by
  exact OMA.MO184205.main'
