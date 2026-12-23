import OMAReductions.R_mo_372825_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_372825

theorem OMA.solution : OMA.R_mo_372825_R1.H1 := by
  intro n X P topX topP A e hp hA hB hs
  obtain ⟨p⟩ := hp
  obtain ⟨q, j, a, _, hscale, _, hdiff⟩ := hs
  let x : X := e.symm (p, (j 1).val)
  let f : ℂ → X := fun z => e.symm (p, (j (Complex.exp z)).val)
  have hf : Continuous f :=
    e.symm.continuous.comp (continuous_const.prodMk
      (continuous_subtype_val.comp (j.continuous.comp Complex.continuous_exp)))
  have horbit (z : ℂ) : a (Complex.exp z) x = f z := by
    simpa only [x, f, mul_one] using hscale (Complex.exp z) (Complex.exp_ne_zero z) p 1
  have hcharts (k : X) (z : ℂ) (hz : f z ∈ (A k).source) :
      DifferentiableAt ℂ (fun u => A k (f u)) z := by
    have hx := hA.1 x
    have h := hdiff x k x (Complex.exp z) (Complex.exp_ne_zero z) hx
      (show a (Complex.exp z) x ∈ (A k).source by rwa [horbit])
    have hg : DifferentiableAt ℂ (fun u : ℂ => (Complex.exp u, A x x)) z :=
      Complex.differentiable_exp.differentiableAt.prodMk (differentiableAt_const (A x x))
    have hc := h.comp z hg
    change DifferentiableAt ℂ (fun u => A k (a (Complex.exp u) ((A x).symm (A x x)))) z at hc
    simpa only [(A x).left_inv hx, horbit] using hc
  have he := hB f hf hcharts 1
  have hj : Complex.exp 1 = Complex.exp 0 := j.injective (Subtype.ext
    (congrArg Prod.snd (e.symm.injective he)))
  have hr : Real.exp 1 = Real.exp 0 := by
    have hcast : ((Real.exp 1 : ℝ) : ℂ) = ((Real.exp 0 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_exp, Complex.ofReal_one, Complex.ofReal_zero] using hj
    exact Complex.ofReal_injective hcast
  exact one_ne_zero (Real.exp_injective hr)
