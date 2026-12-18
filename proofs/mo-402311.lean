import OMAStatements.S_mo_402311

open OMA.S_mo_402311

noncomputable section

private def factor (a t : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (z * x + a * ((Real.cos (x+t) : ℂ) - Real.cos t))

private lemma factor_ne (a t : ℝ) (z : ℂ) (x : ℝ) : factor a t z x ≠ 0 :=
  Complex.exp_ne_zero _

private lemma facZero (a t : ℝ) (z : ℂ) : factor a t z 0 = 1 := by simp [factor]

private lemma facEnd (a t : ℝ) (z : ℂ) :
    factor a t z period = Complex.exp (z * (2 * Real.pi)) := by
  simp [factor, period, add_comm (2 * Real.pi) t, Real.cos_add_two_pi]

private lemma waveDx (a t x : ℝ) : HasDerivAt (wave a t) (a * Real.cos (x+t)) x := by
  unfold wave
  simpa using (((Real.hasDerivAt_sin (x+t)).comp x ((hasDerivAt_id x).add_const t)).const_mul a)

private lemma waveDt (a t x : ℝ) : HasDerivAt (fun s ↦ wave a s x) (a * Real.cos (x+t)) t := by
  simpa [wave] using (((Real.hasDerivAt_sin (x+t)).comp t ((hasDerivAt_id t).const_add x)).const_mul a)

private lemma facD (a t : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (factor a t z) ((z - wave a t x) * factor a t z x) x := by
  have hc := ((Real.hasDerivAt_cos (x+t)).comp x ((hasDerivAt_id x).add_const t)).ofReal_comp
  have hz := ((hasDerivAt_id x).ofReal_comp.const_mul z).add
    ((hc.sub_const (Real.cos t : ℂ)).const_mul (a : ℂ))
  unfold factor
  convert hz.cexp using 1 <;> simp [wave] <;> ring

private lemma facResonance (a t : ℝ) (z : ℂ) :
    factor a t z period = 1 ↔ ∃ n : ℤ, z = (n : ℂ) * Complex.I := by
  rw [facEnd, Complex.exp_eq_one_iff]
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (ne_of_gt (by positivity : 0 < 2*Real.pi))
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, (mul_right_cancel₀ hp) ?_⟩
    rw [hn]
    ring
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

private lemma spectrumCalc (a t : ℝ) :
    periodicSpectrum (wave a t) = {z | ∃ n : ℤ, z = (n : ℂ) * Complex.I} := by
  ext z
  change (¬ ∀ f : ℝ → ℂ, Continuous f → ∃! y, boundarySolution (wave a t) z f y) ↔ ∃ n : ℤ, z = (n : ℂ) * Complex.I
  rw [← facResonance]
  let M := factor a t z
  have hm : ∀ x, M x ≠ 0 := factor_ne a t z
  have hd : ∀ x, HasDerivAt M ((z - wave a t x) * M x) x := facD a t z
  have h0 : M 0 = 1 := facZero a t z
  constructor
  · contrapose!
    intro hend f hf
    let J (x : ℝ) : ℂ := ∫ s in 0..x, f s / M s
    have hc : Continuous (fun x ↦ f x / M x) := hf.div (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt) hm
    have hJ (x : ℝ) : HasDerivAt J (f x / M x) x :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have j0 : J 0 = 0 := by simp [J]
    let c := M period * J period / (1 - M period)
    have h1 : 1 - M period ≠ 0 := sub_ne_zero.mpr (Ne.symm hend)
    have ec : M period * (c + J period) = c := by dsimp [c]; field_simp; ring
    let Y (x : ℝ) := M x * (c + J x)
    have dY (x : ℝ) : HasDerivAt Y ((z - wave a t x) * Y x + f x) x := by
      apply ((hd x).mul ((hJ x).const_add c)).congr_deriv
      change _ = (z - _) * (M x * (c + J x)) + f x
      field_simp [hm x]
    refine ⟨Y, ⟨by simpa [Y,h0,j0] using ec, dY⟩, ?_⟩
    rintro y ⟨hyb,hy⟩
    let D (x : ℝ) := (y x - Y x) / M x
    have dD (x : ℝ) : HasDerivAt D 0 x := by
      apply (((hy x).sub (dY x)).div (hd x) (hm x)).congr_deriv
      simp only [Pi.sub_apply]
      ring
    have deq (x : ℝ) : D x = D 0 := is_const_of_deriv_eq_zero
      (fun p ↦ (dD p).differentiableAt) (fun p ↦ (dD p).deriv) _ _
    have hb : Y period = Y 0 := by simpa [Y,h0,j0] using ec
    have he := deq period
    change (y period - Y period) / M period = (y 0 - Y 0) / M 0 at he
    rw [hyb,hb,h0,div_one,div_eq_iff (hm _)] at he
    have base : y 0 - Y 0 = 0 := by
      apply (mul_eq_zero.mp (show (y 0 - Y 0) * (1 - M period) = 0 by linear_combination he)).resolve_right h1
    funext x
    have h := deq x
    change (y x - Y x) / M x = (y 0 - Y 0) / M 0 at h
    apply sub_eq_zero.mp
    simpa [base,hm x] using h
  · intro hend good
    obtain ⟨y, _, uniq⟩ := good (fun _ ↦ 0) continuous_const
    have Z : boundarySolution (wave a t) z (fun _ ↦ 0) (fun _ ↦ 0) :=
      ⟨rfl, fun x ↦ by simpa using (hasDerivAt_const x (0 : ℂ))⟩
    have H : boundarySolution (wave a t) z (fun _ ↦ 0) M :=
      ⟨hend.trans h0.symm, fun x ↦ by simpa using hd x⟩
    have eq := congrFun ((uniq _ H).trans (uniq _ Z).symm) 0
    exact (hm 0) eq

private lemma energyCalc (a t : ℝ) : energy (wave a t) = a^2 * Real.pi := by
  simp only [energy,wave,mul_pow,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_add_right (fun x ↦ Real.sin x ^ 2), integral_sin_sq]
  simp [period,add_comm (2 * Real.pi) t,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem OMA.solution : type_of% @OMA.S_mo_402311.main := by
  refine ⟨?_, fun a t x ↦ (waveDt a t x).deriv.trans (waveDx a t x).deriv.symm, ?_,
    spectrumCalc, ?_, energyCalc, ?_⟩
  · intro a t x
    simp [wave,period,add_right_comm x (2*Real.pi) t,Real.sin_add_two_pi]
  · intro a t x f hf hf'
    have htime := (((waveDt a t x).ofReal_comp.mul_const (f x)).const_add (deriv f x)).deriv
    have hspace := ((hf' x).hasDerivAt.add ((waveDx a t x).ofReal_comp.mul (hf x).hasDerivAt)).deriv
    dsimp [lax] at *
    change deriv (lax (wave a t) f) x = _ at hspace
    rw [htime,hspace]
    ring
  · intro g hg t
    have hp : Function.Periodic (fun x ↦ (g x)^2) period := fun x ↦ congrArg (fun y : ℝ ↦ y^2) (hg x)
    unfold energy
    rw [intervalIntegral.integral_comp_add_right (fun x ↦ (g x)^2)]
    simpa [add_comm period t] using hp.intervalIntegral_add_eq t 0
  · rintro ⟨F,hF⟩
    have h := hF 1 0
    have h' := hF 2 0
    rw [spectrumCalc] at h h'
    have e := h.trans h'.symm
    rw [energyCalc,energyCalc] at e
    nlinarith [Real.pi_pos]

end
