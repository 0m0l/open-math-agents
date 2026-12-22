import OMAStatements.S_mo_237273

open scoped ContDiff Topology
open Filter Polynomial

namespace OMA.S_mo_237273

private noncomputable def damped (p q : ℝ[X]) (x : ℝ) : ℝ :=
  (p.eval x⁻¹ * Real.sin x⁻¹ + q.eval x⁻¹ * Real.cos x⁻¹) * expNegInvGlue x

private theorem damped_tendsto (p q : ℝ[X]) :
    Tendsto (damped p q) (𝓝 0) (𝓝 0) := by
  have hsin : IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℝ))
      (fun x : ℝ => ‖Real.sin x⁻¹‖) :=
    isBoundedUnder_of ⟨1, fun x => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one x⁻¹⟩
  have hcos : IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℝ))
      (fun x : ℝ => ‖Real.cos x⁻¹‖) :=
    isBoundedUnder_of ⟨1, fun x => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x⁻¹⟩
  have hp := (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).zero_mul_isBoundedUnder_le hsin
  have hq := (expNegInvGlue.tendsto_polynomial_inv_mul_zero q).zero_mul_isBoundedUnder_le hcos
  have h := hp.add hq
  rw [add_zero] at h
  refine h.congr fun x => ?_
  unfold damped
  ring

private theorem damped_hasDerivAt (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (damped p q)
      (damped (X ^ 2 * (p + q - derivative p)) (X ^ 2 * (q - p - derivative q)) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h : (damped p q) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [damped, expNegInvGlue.zero_of_nonpos hy.le]
    simpa [damped, expNegInvGlue.zero_of_nonpos hx.le] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h
  · have hz : ∀ (a b : ℝ[X]), damped a b 0 = 0 := by
      intro a b
      simp [damped, expNegInvGlue.zero]
    rw [hz, hasDerivAt_iff_tendsto_slope]
    refine ((damped_tendsto (p * X) (q * X)).mono_left nhdsWithin_le_nhds).congr ?_
    intro y
    rw [slope_def_field, hz]
    simp only [damped, eval_mul, eval_X, sub_zero, div_eq_mul_inv]
    ring
  · have h := (((p.hasDerivAt x⁻¹).mul (Real.hasDerivAt_sin x⁻¹)).add
      ((q.hasDerivAt x⁻¹).mul (Real.hasDerivAt_cos x⁻¹))).mul (hasDerivAt_neg x⁻¹).exp
    have hd := h.comp x (hasDerivAt_inv hx.ne')
    have heq : (damped p q) =ᶠ[𝓝 x]
        ((fun y : ℝ => (p.eval y * Real.sin y + q.eval y * Real.cos y) * Real.exp (-y)) ∘ Inv.inv) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [damped, expNegInvGlue, hy.not_ge]
    convert (hd.congr_of_eventuallyEq heq) using 1 <;> try rfl
    simp [damped, expNegInvGlue, hx.not_ge, Pi.add_apply, Pi.mul_apply, ← inv_pow]
    ring

private theorem damped_smooth (p q : ℝ[X]) : ContDiff ℝ ∞ (damped p q) := by
  have hd (p q : ℝ[X]) : Differentiable ℝ (damped p q) :=
    fun x => (damped_hasDerivAt p q x).differentiableAt
  refine contDiff_all_iff_nat.2 (fun m => ?_) ⊤
  induction m generalizing p q with
  | zero => exact contDiff_zero.2 (hd p q).continuous
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : ℕ∞ω) = m + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hd p q, by simp, ?_⟩
    have heq : deriv (damped p q) =
        damped (X ^ 2 * (p + q - derivative p)) (X ^ 2 * (q - p - derivative q)) :=
      funext fun x => (damped_hasDerivAt p q x).deriv
    rw [heq]
    exact ih _ _


open Set

private noncomputable def coreWave (u : ℝ) : ℝ := Real.exp (-u) * Real.sin u

private noncomputable def realWave (x : ℝ) : ℝ := damped 1 0 (Real.sin x)

private theorem realWave_of_pos {x : ℝ} (h : 0 < Real.sin x) :
    realWave x = coreWave ((Real.sin x)⁻¹) := by
  simp [realWave, damped, expNegInvGlue, h.not_ge, coreWave, mul_comm]

private theorem realWave_of_nonpos {x : ℝ} (h : Real.sin x ≤ 0) : realWave x = 0 := by
  simp [realWave, damped, expNegInvGlue.zero_of_nonpos h]

private theorem realWave_smooth : ContDiff ℝ ∞ realWave :=
  (damped_smooth 1 0).comp Real.contDiff_sin

private theorem realWave_le_one (x : ℝ) : realWave x ≤ 1 := by
  by_cases h : 0 < Real.sin x
  · rw [realWave_of_pos h, coreWave]
    calc
      _ ≤ Real.exp (-(Real.sin x)⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left (Real.sin_le_one _) (Real.exp_pos _).le
      _ ≤ 1 := by
        rw [mul_one, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (inv_nonneg.mpr h.le)
  · simp [realWave_of_nonpos (le_of_not_gt h)]

private theorem realWave_periodic : Function.Periodic realWave (2 * Real.pi) := by
  intro x
  simp [realWave, Real.sin_add_two_pi]

private theorem deriv_periodic {g : ℝ → ℝ} {a : ℝ} (hg : Function.Periodic g a) :
    Function.Periodic (deriv g) a := by
  intro x
  rw [← deriv_comp_add_const, show (fun y => g (y + a)) = g from funext hg]

private noncomputable def phase (y : ℝ) : ℂ := Complex.exp ((y : ℂ) * Complex.I)

private theorem phase_formula (y : ℝ) :
    phase y = (Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I := by
  rw [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem phase_smooth : ContDiff ℝ ∞ phase := by
  rw [show phase = (fun y => (Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I) from
    funext phase_formula]
  exact ((Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).add
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const))

private theorem phase_periodic : Function.Periodic phase (2 * Real.pi) := by
  intro y
  simp [phase_formula, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem phase_deriv (y : ℝ) : HasDerivAt phase (Complex.I * phase y) y := by
  have hd : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I)
  have he := (Complex.hasDerivAt_exp ((y : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ
  change HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I))
    (Complex.I * phase y) y
  simpa [phase, Function.comp_def, mul_comm] using he.comp_hasDerivAt y hd

private noncomputable def solSection (t : ℝ) (p : ℝ × ℝ) : ℂ :=
  (realWave p.1 : ℂ) + phase p.2 - (1 + (t : ℂ))

private noncomputable def coefficient (p : ℝ × ℝ) : ℂ :=
  -(Complex.ofReal (deriv (deriv realWave) p.1) - phase p.2) / (Complex.I * phase p.2)

private theorem phase_ne_zero (y : ℝ) : phase y ≠ 0 := Complex.exp_ne_zero _

private theorem solSection_smooth (t : ℝ) : ContDiff ℝ ∞ (solSection t) :=
  (((Complex.ofRealCLM.contDiff.comp realWave_smooth).comp contDiff_fst).add
    (phase_smooth.comp contDiff_snd)).sub contDiff_const

private theorem solSection_periodic (t : ℝ) : DoublyPeriodic (solSection t) :=
  ⟨fun x y => by simp [solSection, realWave_periodic x],
   fun x y => by simp [solSection, phase_periodic y]⟩

private theorem coefficient_smooth : ContDiff ℝ ∞ coefficient := by
  have hdd : ContDiff ℝ ∞ (deriv (deriv realWave)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp realWave_smooth).2).2
  have hnum : ContDiff ℝ ∞
      (fun p : ℝ × ℝ => -(Complex.ofReal (deriv (deriv realWave) p.1) - phase p.2)) :=
    (((Complex.ofRealCLM.contDiff.comp hdd).comp contDiff_fst).sub
      (phase_smooth.comp contDiff_snd)).neg
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Complex.I * phase p.2) :=
    contDiff_const.mul (phase_smooth.comp contDiff_snd)
  have hinv := hden.inv (fun p : ℝ × ℝ => mul_ne_zero Complex.I_ne_zero (phase_ne_zero p.2))
  convert hnum.mul hinv using 1 <;> rfl

private theorem coefficient_periodic : DoublyPeriodic coefficient :=
  ⟨fun x y => by simp [coefficient, deriv_periodic (deriv_periodic realWave_periodic) x],
   fun x y => by simp [coefficient, phase_periodic y]⟩

private theorem solSection_dxx (t x y : ℝ) :
    deriv (deriv (fun u => solSection t (u, y))) x = Complex.ofReal (deriv (deriv realWave) x) := by
  have hs := (contDiff_infty_iff_deriv.mp realWave_smooth)
  have hfirst (u : ℝ) :
      deriv (fun v => solSection t (v, y)) u = Complex.ofReal (deriv realWave u) :=
    (((hs.1 u).hasDerivAt.ofReal_comp.add_const (phase y)).sub_const
      (1 + (t : ℂ))).deriv
  rw [show deriv (fun u => solSection t (u, y)) = fun u => Complex.ofReal (deriv realWave u) from
    funext hfirst]
  exact (((contDiff_infty_iff_deriv.mp hs.2).1 x).hasDerivAt.ofReal_comp).deriv

private theorem solSection_dy (t x y : ℝ) :
    deriv (fun u => solSection t (x, u)) y = Complex.I * phase y :=
  (((phase_deriv y).const_add (realWave x : ℂ)).sub_const (1 + (t : ℂ))).deriv

private theorem solSection_dyy (t x y : ℝ) :
    deriv (deriv (fun u => solSection t (x, u))) y = -phase y := by
  rw [show deriv (fun u => solSection t (x, u)) = fun u => Complex.I * phase u from
    funext (solSection_dy t x)]
  simpa [← mul_assoc, Complex.I_mul_I] using ((phase_deriv y).const_mul Complex.I).deriv

private theorem solSection_kernel (t : ℝ) (p : ℝ × ℝ) :
    torusOperator coefficient (solSection t) p = 0 := by
  rw [torusOperator, solSection_dxx, solSection_dyy, solSection_dy]
  unfold coefficient
  rw [div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (phase_ne_zero p.2))]
  ring

private theorem analytic_level_isolated {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g univ) (hn : ∃ a b, g a ≠ g b) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, g y = g x → y = x := by
  have hconst : AnalyticOnNhd ℝ (fun _ : ℝ => g x) univ :=
    fun _ _ => analyticAt_const
  have hneq : ∀ᶠ y in 𝓝[≠] x, g y ≠ g x := by
    apply ((hg x (mem_univ x)).eventually_eq_or_eventually_ne
      (hconst x (mem_univ x))).resolve_left
    intro he
    have heq := hg.eq_of_eventuallyEq hconst he
    obtain ⟨a, b, hab⟩ := hn
    exact hab (by rw [heq])
  filter_upwards [eventually_nhdsWithin_iff.mp hneq] with y hy he
  by_contra h
  exact hy (by simpa using h) he

private theorem coreWave_analytic : AnalyticOnNhd ℝ coreWave univ := by
  intro u _
  exact (analyticAt_rexp.comp analyticAt_id.neg).mul Real.analyticAt_sin

private theorem realWave_level_isolated {x t : ℝ} (ht : 0 < t) (hx : realWave x = t) :
    ∀ᶠ y in 𝓝 x, realWave y = t → y = x := by
  have hpos : 0 < Real.sin x := by
    by_contra h
    rw [realWave_of_nonpos (le_of_not_gt h)] at hx
    exact ht.ne hx
  have hc : ContinuousAt (fun z => (Real.sin z)⁻¹) x :=
    Real.continuous_sin.continuousAt.inv₀ hpos.ne'
  have hcore := analytic_level_isolated coreWave_analytic
    ⟨0, Real.pi / 2, by
      simp only [coreWave, Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one]
      exact (Real.exp_pos _).ne⟩ ((Real.sin x)⁻¹)
  have hsin := analytic_level_isolated (fun _ _ => Real.analyticAt_sin)
    ⟨0, Real.pi / 2, by simp⟩ x
  have hpos' : ∀ᶠ y in 𝓝 x, 0 < Real.sin y :=
    Real.continuous_sin.continuousAt.eventually (lt_mem_nhds hpos)
  filter_upwards [hc.eventually hcore, hsin, hpos'] with y hy hySin hyPos hEq
  apply hySin
  apply inv_injective
  apply hy
  rw [← realWave_of_pos hyPos, ← realWave_of_pos hpos, hEq, hx]

private theorem solSection_zero_components {t : ℝ} (ht : 0 < t) {p : ℝ × ℝ}
    (hp : solSection t p = 0) : realWave p.1 = t ∧ Real.cos p.2 = 1 := by
  have hre := congrArg Complex.re hp
  have him := congrArg Complex.im hp
  simp only [solSection, phase, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.one_re, Complex.zero_re, Complex.exp_ofReal_mul_I_re] at hre
  simp only [solSection, phase, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
    Complex.one_im, Complex.zero_im, Complex.exp_ofReal_mul_I_im, add_zero, zero_add,
    sub_zero] at him
  have hcos_pos : 0 < Real.cos p.2 := by linarith [realWave_le_one p.1]
  have hsq := Real.sin_sq_add_cos_sq p.2
  rw [him, zero_pow (by decide), zero_add] at hsq
  have hcos : Real.cos p.2 = 1 := by
    have hprod : (Real.cos p.2 - 1) * (Real.cos p.2 + 1) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by linarith))
  exact ⟨by linarith, hcos⟩

private theorem solSection_isolated {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ)
    (hp : solSection t p = 0) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ (∀ q ∈ U, solSection t q = 0 → q = p) := by
  obtain ⟨hx, hy⟩ := solSection_zero_components ht hp
  have hx' : ∀ᶠ q : ℝ × ℝ in 𝓝 p, realWave q.1 = t → q.1 = p.1 :=
    continuous_fst.continuousAt.eventually (realWave_level_isolated ht hx)
  have hy' : ∀ᶠ q : ℝ × ℝ in 𝓝 p, Real.cos q.2 = Real.cos p.2 → q.2 = p.2 :=
    continuous_snd.continuousAt.eventually
      (analytic_level_isolated (fun _ _ => Real.analyticAt_cos) ⟨0, Real.pi, by norm_num⟩ p.2)
  have hloc : ∀ᶠ q : ℝ × ℝ in 𝓝 p, solSection t q = 0 → q = p := by
    filter_upwards [hx', hy'] with q hq₁ hq₂ hq
    obtain ⟨hq₃, hq₄⟩ := solSection_zero_components ht hq
    exact Prod.ext (hq₁ hq₃) (hq₂ (hq₄.trans hy.symm))
  obtain ⟨U, hsub, hopen, hmem⟩ := mem_nhds_iff.mp hloc
  exact ⟨U, hopen, hmem, fun q hq => hsub hq⟩

private theorem solSection_many (n : ℕ) :
    ∃ t : ℝ, 0 < t ∧
      ∃ z : Fin n → ℝ × ℝ, Function.Injective z ∧
        ∀ i, (z i).1 ∈ Ico 0 (2 * Real.pi) ∧ (z i).2 ∈ Ico 0 (2 * Real.pi) ∧
          solSection t (z i) = 0 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  let lo (i : ℕ) := Real.pi / 2 + (i : ℝ) * (2 * Real.pi)
  let hi (i : ℕ) := Real.pi + (i : ℝ) * (2 * Real.pi)
  let t := Real.exp (-(hi n)) / 2
  have ht : 0 < t := half_pos (Real.exp_pos _)
  have hc : Continuous coreWave := (Real.continuous_exp.comp continuous_neg).mul Real.continuous_sin
  have hex (i : Fin n) : ∃ u ∈ Icc (lo i) (hi i), coreWave u = t := by
    have hle : lo i ≤ hi i := by dsimp [lo, hi]; linarith
    apply intermediate_value_Icc' hle hc.continuousOn
    have hbot : coreWave (hi i) = 0 := by
      simp [coreWave, hi, Real.sin_add_nat_mul_two_pi]
    have htop : coreWave (lo i) = Real.exp (-(lo i)) := by
      simp [coreWave, lo, Real.sin_add_nat_mul_two_pi]
    have hic : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    have hh : lo i ≤ hi n := by
      dsimp [lo, hi]
      linarith [mul_le_mul_of_nonneg_right hic (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
    rw [mem_Icc, hbot, htop]
    refine ⟨ht.le, ?_⟩
    exact (half_le_self (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (neg_le_neg hh))
  choose s hsI hsEq using hex
  have hsBig (i : Fin n) : 1 < s i := by
    have ha := (hsI i).1
    change lo i ≤ s i at ha
    dsimp [lo] at ha
    linarith [Real.pi_gt_three, mul_nonneg (Nat.cast_nonneg i.val) (show 0 ≤ 2 * Real.pi by positivity)]
  have hsInj : Function.Injective s := by
    apply StrictMono.injective
    intro i j hij
    have hic : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    have hsep : hi i < lo j := by
      dsimp [hi, lo]
      linarith [mul_le_mul_of_nonneg_right hic (show 0 ≤ 2 * Real.pi by positivity)]
    exact (hsI i).2.trans_lt (hsep.trans_le (hsI j).1)
  let x (i : Fin n) := Real.arcsin (s i)⁻¹
  have hInvPos (i : Fin n) : 0 < (s i)⁻¹ := inv_pos.mpr (zero_lt_one.trans (hsBig i))
  have hInvLt (i : Fin n) : (s i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hsBig i)
  have hxSin (i : Fin n) : Real.sin (x i) = (s i)⁻¹ :=
    Real.sin_arcsin (by linarith [hInvPos i]) (hInvLt i).le
  have hxG (i : Fin n) : realWave (x i) = t := by
    rw [realWave_of_pos (by rw [hxSin]; exact hInvPos i), hxSin, inv_inv, hsEq]
  refine ⟨t, ht, fun i => (x i, 0), ?_, ?_⟩
  · intro i j h
    have he : x i = x j := congrArg Prod.fst h
    have he' := congrArg Real.sin he
    rw [hxSin, hxSin] at he'
    exact hsInj (inv_injective he')
  · intro i
    have hx₁ : 0 < x i := Real.arcsin_pos.mpr (hInvPos i)
    have hx₂ : x i < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (hInvLt i)
    refine ⟨⟨hx₁.le, by linarith⟩, ⟨le_rfl, by positivity⟩, ?_⟩
    rw [solSection, hxG]
    simp [phase, add_comm]

end OMA.S_mo_237273

open OMA.S_mo_237273

theorem OMA.solution : type_of% @OMA.S_mo_237273.main := by
  refine ⟨coefficient, coefficient_smooth, coefficient_periodic, ?_⟩
  intro n
  obtain ⟨t, ht, hmany⟩ := solSection_many n
  exact ⟨solSection t, solSection_smooth t, solSection_periodic t, solSection_kernel t,
    solSection_isolated ht, hmany⟩
