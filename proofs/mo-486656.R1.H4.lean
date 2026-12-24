import OMAReductions.R_mo_486656_R1
import Mathlib

open OMA.S_mo_486656 Filter
open scoped ContDiff Topology

theorem OMA.solution : OMA.R_mo_486656_R1.H4 := by
  intro φ u v hφ hu hv hcoeff
  filter_upwards [hφ, hu, hv, hcoeff.eventually_nhds] with z hf hU hV h
  have D {f : GermFun} (hf : ContDiffAt ℝ ∞ f z) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((contDiffAt_infty.mp hf 2).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have F {f : GermFun} (hf : ContDiffAt ℝ ∞ f z) (v w : Plane) :
      fderiv ℝ (fun x => fderiv ℝ f x v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
    simp [fderiv_clm_apply (D hf)]
  have M {f : GermFun} (hf : ContDiffAt ℝ ∞ f z) := (contDiffAt_infty.mp hf 2).isSymmSndFDerivAt (by simp) (1,0) (0,1)
  have P {f : GermFun} (hf : ContDiffAt ℝ ∞ f z) (w : Plane) : DifferentiableAt ℝ (fun x => fderiv ℝ f x w) z := (D hf).clm_apply (by simp)
  have ha : (-fun x => fderiv ℝ φ x (1,0)) =ᶠ[𝓝 z] u * fun x => fderiv ℝ v x (1,0) := h.mono fun _ hx => hx.1
  have hb : (Prod.fst - fun x => fderiv ℝ φ x (0,1)) =ᶠ[𝓝 z] u * fun x => fderiv ℝ v x (0,1) := h.mono fun _ hx => hx.2
  have hy := congr($(ha.fderiv_eq (𝕜 := ℝ)) (0,1))
  have hx := congr($(hb.fderiv_eq (𝕜 := ℝ)) (1,0))
  have U := hU.differentiableAt (by simp)
  rw [fderiv_neg, fderiv_mul U (P hV _)] at hy
  rw [fderiv_sub differentiableAt_fst (P hf _), fderiv_mul U (P hV _)] at hx
  simp [F, hf, hV, M, dx, dy, jac, fderiv_fst] at *
  linear_combination hy - hx
