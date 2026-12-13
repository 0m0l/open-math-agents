import OMAStatements.S_mo_492908

/-! The spin connection on the unit circle in the ambient frame and a local parallel frame. -/

open OMA.S_mo_492908 Complex

private theorem exp_linear_real (c : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((u : ℂ) * c)) (exp ((t : ℂ) * c) * c) t := by
  simpa using (((hasDerivAt_id t).ofReal_comp).mul_const c).cexp

private theorem normal_deriv (t : ℝ) : HasDerivAt normal (tangent t) t := by
  change HasDerivAt (fun u : ℝ => exp ((u : ℂ) * I)) (I * exp ((t : ℂ) * I)) t
  rw [mul_comm I]
  exact exp_linear_real I t

private theorem tangent_deriv (t : ℝ) : HasDerivAt tangent (-normal t) t := by
  change HasDerivAt (fun u : ℝ => I * normal u) (-normal t) t
  simpa only [tangent, ← mul_assoc, I_mul_I, neg_one_mul] using (normal_deriv t).const_mul I

private theorem cliff_boundary (t : ℝ) (s : ℂ) : cBoundary t s = -I * s := by
  have hunit : starRingEnd ℂ (normal t) * normal t = 1 := by
    rw [Complex.conj_mul', show ‖normal t‖ = 1 from Complex.norm_exp_ofReal_mul_I t]
    norm_num
  unfold cBoundary cliff tangent
  change -(starRingEnd ℂ (normal t)) * (I * normal t * s) = -I * s
  calc
    _ = -(starRingEnd ℂ (normal t) * normal t) * I * s := by ring
    _ = _ := by rw [hunit]; ring

private theorem spin_formula (ψ : ℝ → ℂ) (t : ℝ) :
    spinConnection ψ t = deriv ψ t + I * ψ t / 2 := by
  rw [spinConnection, cliff_boundary]
  ring

private theorem dirac_formula (ψ : ℝ → ℂ) (t : ℝ) :
    dirac ψ t = -I * deriv ψ t + ψ t / 2 := by
  rw [dirac, cliff_boundary, spin_formula]
  linear_combination -(ψ t / 2) * Complex.I_mul_I

private theorem frame_deriv (t : ℝ) : HasDerivAt frame ((-I / 2) * frame t) t := by
  have h : (fun u : ℝ => exp ((u : ℂ) * (-I / 2))) = frame := by
    funext u
    unfold frame
    congr 1
    ring
  have hd := exp_linear_real (-I / 2) t
  rw [h, congrFun h t] at hd
  simpa [mul_comm] using hd

theorem OMA.solution : type_of% @OMA.S_mo_492908.main := by
  refine ⟨?_, fun ψ t => ⟨spin_formula ψ t, dirac_formula ψ t⟩, ?_, ?_⟩
  · intro t
    refine ⟨normal_deriv t, Complex.norm_exp_ofReal_mul_I t, ?_⟩
    intro a b hb
    have hd : deriv (fun u => (b u : ℂ) * tangent u) t =
        ((deriv b t : ℝ) : ℂ) * tangent t + (b t : ℂ) * (-normal t) :=
      ((hb.hasDerivAt.ofReal_comp).mul (tangent_deriv t)).deriv
    rw [hd]
    push_cast
    ring
  · intro f t hf
    have hd : deriv (fun u => frame u * f u) t = (-I / 2) * frame t * f t + frame t * deriv f t :=
      ((frame_deriv t).mul hf.hasDerivAt).deriv
    rw [dirac_formula, hd]
    linear_combination (frame t * f t / 2) * Complex.I_mul_I
  · intro t
    unfold frame
    rw [show -(↑(t + 2 * Real.pi) : ℂ) * I / 2 = -(t : ℂ) * I / 2 - (Real.pi : ℂ) * I by
      push_cast
      ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
