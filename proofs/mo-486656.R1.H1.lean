import OMAReductions.R_mo_486656_R1
import Mathlib

open OMA.S_mo_486656 Filter
open scoped ContDiff Topology

private theorem coefficientTest (a b u p q : GermFun) (hu : DifferentiableAt ℝ u 0)
    (hp : DifferentiableAt ℝ p 0) (u0 : u 0 = 0) (p0 : p 0 ≠ 0)
    (du : fderiv ℝ u 0 ≠ 0) (ha : a =ᶠ[𝓝 0] u * p) (hb : b =ᶠ[𝓝 0] u * q) : Tests a b := by
  constructor
  · simp_all [ha.fderiv_eq, fderiv_mul]
  · filter_upwards [ha, hb, hp.continuousAt.eventually_ne p0]
    simp_all

theorem OMA.solution : OMA.R_mo_486656_R1.H1 := by
  intro φ ⟨u, v, hu, hv, uz, _, h⟩
  have ⟨hj, ha0, hb0⟩ := h.self_of_nhds
  have ha : A φ =ᶠ[𝓝 0] u * dx v := h.mono fun _ hx => hx.2.1
  have hb : B φ =ᶠ[𝓝 0] u * dy v := h.mono fun _ hx => hx.2.2
  have du : fderiv ℝ u 0 ≠ 0 := by
    intro hz
    simp [jac, dx, dy, hz] at hj
  have ud := hu.self_of_nhds.differentiableAt (by simp)
  have vd w : DifferentiableAt ℝ (fun x => fderiv ℝ v x w) 0 :=
    ((contDiffAt_infty.mp hv.self_of_nhds 2).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp) |>.clm_apply (by simp)
  refine ⟨by simp_all, by simp_all, ?_⟩
  by_cases p : dx v 0 = 0
  · exact .inr (coefficientTest _ _ _ _ _ ud (vd _) uz (fun q : dy v 0 = 0 => by simp [jac, p, q] at hj) du hb ha)
  · exact .inl (coefficientTest _ _ _ _ _ ud (vd _) uz p du ha hb)
