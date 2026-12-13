import OMAStatements.S_mo_417543

open OMA.S_mo_417543

theorem OMA.solution : type_of% @OMA.S_mo_417543.main := by
  intro n F x hG hx g ν
  have hgx : g x ≠ 0 := norm_ne_zero_iff.mpr hx
  have hg : DifferentiableAt ℝ g x := hG.norm ℝ hx
  have hgi : DifferentiableAt ℝ (fun y => (g y)⁻¹) x := hg.inv hgx
  have hν : DifferentiableAt ℝ ν x := hgi.smul hG
  have hfun : (fun y => (g y ^ 2)⁻¹ • gradient F y) = fun y => (g y)⁻¹ • ν y := by
    funext y
    simp only [ν, smul_smul, pow_two, mul_inv]
  have hinv : HasFDerivAt (fun y => (g y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp (fderiv ℝ g x)) x :=
    (hasFDerivAt_inv hgx).comp x hg.hasFDerivAt
  unfold divField
  rw [hfun, fderiv_fun_smul hgi hν, hinv.fderiv]
  have hsr : ((((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp
      (fderiv ℝ g x)).smulRight (ν x) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      LinearMap.smulRight (((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp
        (fderiv ℝ g x) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
        (ν x) := LinearMap.ext fun _ => rfl
  rw [ContinuousLinearMap.coe_add, ContinuousLinearMap.coe_smul, map_add, map_smul, hsr,
    LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp
  ring
