import OMAStatements.S_mo_243301

-- Problem: Implicit function theorem and selfadjoint operators
-- Upstream: formal-conjectures statements/mo-243301.lean:0 (declaration OMA.S_mo_243301.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro t
    have h1 := ((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * (lambda : ℂ))).comp_ofReal
    have h2 := ((Complex.hasDerivAt_exp (Complex.I * (lambda : ℂ) * (t : ℂ))).comp t h1).mul_const u₀
    refine h2.congr_deriv ?_
    ring
  · intro t
    have hre : (Complex.I * (lambda : ℂ) * (t : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
