import OMAStatements.S_mo_127336

/-!
Robert Bryant observed in the original discussion that the proposed
coordinates need not patch. Here the explicit coordinate change is
the exponential, with inverse logarithm on the positive reals. At I
the two directions 1 and I violate the Cauchy–Riemann condition.
-/

open OMA.S_mo_127336 Set Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127336.main) := by
  intro h
  have hol : DifferentiableAt ℂ (tangentChange Real.exp) I := by
    refine h Set.univ (Ioi 0) isOpen_univ isOpen_Ioi Real.exp Real.log
      (fun _ _ => Real.exp_pos _) (fun _ _ => Set.mem_univ _) (fun _ _ => Real.log_exp _)
      (fun _ hx => Real.exp_log hx) Real.contDiff_exp.contDiffOn
      (Real.contDiffOn_log.mono fun x hx => ?_) I (Set.mem_univ _)
    exact (show 0 < x from hx).ne'
  let F : ℂ → ℂ := fun z => (Real.exp z.re : ℂ) + I * ((Real.exp z.re * z.im : ℝ) : ℂ)
  have X := reCLM.hasFDerivAt (x := I)
  have Y := imCLM.hasFDerivAt (x := I)
  have A := ofRealCLM.hasFDerivAt.comp I X.exp
  have B := ofRealCLM.hasFDerivAt.comp I (X.exp.mul Y)
  have df := A.add (B.const_mul I)
  have hF : tangentChange Real.exp = F := by
    funext z
    change (Real.exp z.re : ℂ) + I * ((deriv Real.exp z.re * z.im : ℝ) : ℂ) = F z
    rw [Real.deriv_exp]
  have Fhol : DifferentiableAt ℂ F I := hF ▸ hol
  have df' : HasFDerivAt F _ I := df
  have cr := (differentiableAt_complex_iff_differentiableAt_real.mp Fhol).2
  rw [df'.fderiv] at cr
  have impossible := congrArg Complex.re cr
  norm_num [Complex.mul_re, Complex.mul_im, smul_eq_mul] at impossible
