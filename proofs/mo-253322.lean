import OMAStatements.S_mo_253322

open OMA.S_mo_253322 in
theorem OMA.solution : type_of% @OMA.S_mo_253322.main := by
  have C (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (h : E → ℝ)
      (hd : Differentiable ℝ h) (hp : ∀ z, 0 < h z) (hz : ∀ z v, chernForm h z v = 0) :
      ∃ c, ∀ z, h z = c := by
    refine ⟨h 0, fun z => is_const_of_fderiv_eq_zero hd (fun x => ?_) z 0⟩
    ext v
    have e := congrArg Complex.re (hz x v)
    simp only [chernForm, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, mul_zero, Complex.zero_re] at e
    have pos := hp x
    simpa using (div_eq_zero_iff.mp e).resolve_right (by positivity)
  refine ⟨fun E _ _ h hd hp => ⟨C E h hd hp, ?_⟩, ?_⟩
  · rintro ⟨c,hc⟩
    rw [show h = fun _ => c from funext hc]
    simp [chernForm]
  let h (z : ℂ) := Real.exp z.re
  have d : ContDiff ℝ 1 h := Complex.reCLM.contDiff.exp
  refine ⟨h,d,fun _ => Real.exp_pos _, ?_⟩
  by_contra! e
  obtain ⟨c,hc⟩ := C ℂ h (d.differentiable (by simp)) (fun _ => Real.exp_pos _) e
  have bad := Real.exp_injective ((hc 0).trans (hc 1).symm)
  norm_num at bad
