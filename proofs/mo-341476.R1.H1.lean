import OMAReductions.R_mo_341476_R1

-- Credit: @connoranderson
open MeasureTheory OMA.S_mo_341476

private noncomputable def helmholtzKernel (z : E) : ℂ :=
  Complex.exp (Complex.I * (‖z‖ : ℝ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)

private theorem helmholtzKernel_locallyIntegrable : LocallyIntegrable helmholtzKernel volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := (4 * Real.pi)⁻¹) (α := 1) ?_ ?_ ?_ ?_
  · norm_num [E, finrank_euclideanSpace_fin]
  · norm_num [E, finrank_euclideanSpace_fin]
  · apply Filter.Eventually.of_forall
    intro z
    simp [helmholtzKernel, Complex.norm_exp, Complex.mul_re, Real.rpow_neg_one,
      abs_of_pos Real.pi_pos, mul_comm, mul_assoc]
  · apply Measurable.aestronglyMeasurable
    unfold helmholtzKernel
    fun_prop

theorem OMA.solution : OMA.R_mo_341476_R1.H1 := by
  intro f hf
  have fc : Continuous f := hf.1.continuous
  constructor
  · intro x
    have cs : HasCompactSupport (fun z : E => f (x-z)) := hf.2.comp_homeomorph (Homeomorph.subLeft x)
    have hi := helmholtzKernel_locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (fc.comp (continuous_const.sub continuous_id)) cs
    change Integrable (fun y => helmholtzKernel (x-y) * f y) volume
    simpa [smul_eq_mul] using hi.comp_sub_left x
  · intro n
    have joint : Measurable (Function.uncurry (fun x y : E => (damp n x y : ℂ) * core f x y)) := by
      dsimp [Function.uncurry, damp, core]
      fun_prop
    exact (joint.stronglyMeasurable.integral_prod_right (ν := volume)).aestronglyMeasurable
