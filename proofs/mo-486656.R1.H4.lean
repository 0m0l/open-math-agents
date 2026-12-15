import OMAReductions.R_mo_486656_R1

/- Taking the exterior derivative of the coefficient identity is the necessity
   calculation in Robert Bryant's comments to MathOverflow 486656. -/
open OMA.S_mo_486656 Filter
open scoped ContDiff Topology

private theorem partialDifferentiable (f : GermFun) (z v : Plane)
    (hf : ContDiffAt ℝ ∞ f z) : DifferentiableAt ℝ (fun x => fderiv ℝ f x v) z := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) z := (contDiffAt_infty.mp hf 2).fderiv_right (by norm_num)
  exact hd.differentiableAt (by simp) |>.clm_apply (differentiableAt_const v)

private theorem partialFormula (f : GermFun) (z v w : Plane) (hf : ContDiffAt ℝ ∞ f z) :
    fderiv ℝ (fun x => fderiv ℝ f x v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) z := (contDiffAt_infty.mp hf 2).fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hd.differentiableAt (by simp)) (differentiableAt_const (c := v))]
  simp

private theorem mixedPartials (f : GermFun) (z : Plane) (hf : ContDiffAt ℝ ∞ f z) :
    dx (dy f) z = dy (dx f) z := by
  unfold dx dy
  rw [partialFormula _ _ _ _ hf,partialFormula _ _ _ _ hf]
  exact (contDiffAt_infty.mp hf 2).isSymmSndFDerivAt (by simp) _ _

theorem OMA.solution : OMA.R_mo_486656_R1.H4 := by
  intro φ u v hφ hu hv hcoeff
  filter_upwards [hφ,hu,hv,hcoeff.eventually_nhds] with z hf hU hV h
  have ha : A φ =ᶠ[𝓝 z] u * dx v := h.mono (fun _ hx => hx.1)
  have hb : B φ =ᶠ[𝓝 z] u * dy v := h.mono (fun _ hx => hx.2)
  have hy := congrArg (fun l : Plane →L[ℝ] ℝ => l (0,1)) (ha.fderiv_eq (𝕜 := ℝ))
  have hx := congrArg (fun l : Plane →L[ℝ] ℝ => l (1,0)) (hb.fderiv_eq (𝕜 := ℝ))
  change fderiv ℝ (-(dx φ)) z (0,1) = fderiv ℝ (u * dx v) z (0,1) at hy
  change fderiv ℝ ((Prod.fst : GermFun) - dy φ) z (1,0) = fderiv ℝ (u * dy v) z (1,0) at hx
  have hdx : DifferentiableAt ℝ (dx v) z := partialDifferentiable v _ (1,0) hV
  have hdy : DifferentiableAt ℝ (dy v) z := partialDifferentiable v _ (0,1) hV
  have hφy : DifferentiableAt ℝ (dy φ) z := partialDifferentiable φ _ (0,1) hf
  rw [fderiv_neg,fderiv_mul (hU.differentiableAt (by simp)) hdx] at hy
  rw [fderiv_sub differentiableAt_fst hφy,fderiv_fst,
      fderiv_mul (hU.differentiableAt (by simp)) hdy] at hx
  change -(dy (dx φ) z) = u z * dy (dx v) z + dx v z * dy u z at hy
  change 1 - dx (dy φ) z = u z * dx (dy v) z + dy v z * dx u z at hx
  rw [mixedPartials φ z hf,mixedPartials v z hV] at hx
  dsimp [jac]
  linear_combination hy - hx
