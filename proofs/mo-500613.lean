import OMAStatements.S_mo_500613
open OMA.S_mo_500613
open scoped Manifold
open Set
namespace MO500613

universe u

abbrev Surface := ULift.{u} ℂ

def lin₀ : ℂ ≃ₗ[ℝ] Plane where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  left_inv z := by apply Complex.ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' z w := by ext i; fin_cases i <;> rfl
  map_smul' r z := by
    ext i
    fin_cases i
    · change (r • z).re = r * z.re
      simp
    · change (r • z).im = r * z.im
      simp

noncomputable def lin : ℂ ≃L[ℝ] Plane := lin₀.toContinuousLinearEquiv

lemma lin_zero (z : ℂ) : lin z 0 = z.re := rfl
lemma lin_one (z : ℂ) : lin z 1 = z.im := rfl

noncomputable def E (z : ℂ) : ℂ ≃L[ℂ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun w => w * Complex.exp z
    invFun := fun w => w * (Complex.exp z)⁻¹
    left_inv := fun w => by dsimp; rw [mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero z), mul_one]
    right_inv := fun w => by dsimp; rw [mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero z), mul_one]
    map_add' := fun a b => add_mul a b _
    map_smul' := fun a b => by simp [smul_eq_mul, mul_assoc] }

lemma dexp (z : ℂ) : HasStrictFDerivAt Complex.exp (E z).toContinuousLinearMap z := by
  exact (Complex.hasStrictDerivAt_exp z).hasStrictFDerivAt

noncomputable def chart (z : Surface.{u}) : OpenPartialHomeomorph Surface.{u} Plane :=
  Homeomorph.ulift.toOpenPartialHomeomorph.trans
    (((dexp z.down).toOpenPartialHomeomorph Complex.exp).trans lin.toHomeomorph.toOpenPartialHomeomorph)

lemma chart_mem (z : Surface.{u}) : z ∈ (chart z).source := by
  simp [chart]
  exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source (dexp z.down)

noncomputable instance : ChartedSpace Plane Surface.{u} where
  atlas := range chart
  chartAt := chart
  mem_chart_source := chart_mem
  chart_mem_atlas := fun z => ⟨z, rfl⟩

noncomputable def F (z : Surface.{u}) : Plane := lin (Complex.exp z.down)

lemma chart_eq (z w : Surface.{u}) : chart z w = F w := rfl

lemma affine : HasAffineTransitions Surface.{u} := by
  rintro e ⟨z, rfl⟩ e' ⟨w, rfl⟩
  refine ⟨ContinuousLinearEquiv.refl ℝ Plane |>.toContinuousAffineEquiv, ?_⟩
  intro v hv
  have hh : v ∈ (chart z).target := hv.1
  change chart w ((chart z).symm v) = v
  rw [chart_eq, ← chart_eq z, (chart z).right_inv hh]

lemma written (z : Surface.{u}) : extChartAt 𝓘(ℝ, Plane) z = (chart z).toPartialEquiv := by
  ext <;> try rfl
  simp [extChartAt, OpenPartialHomeomorph.extend, chartAt]
  rfl

lemma Fderiv (z : Surface.{u}) : HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) F z
    (ContinuousLinearMap.id ℝ Plane) := by
  refine ⟨(lin.continuous.comp (Complex.continuous_exp.comp Homeomorph.ulift.continuous)).continuousAt, ?_⟩
  change HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) z F)
    (ContinuousLinearMap.id ℝ Plane) _ _
  unfold writtenInExtChartAt
  rw [extChartAt_model_space_eq_id, written]
  change HasFDerivWithinAt (F ∘ (chart z).symm) _ _ (chart z z)
  apply (hasFDerivAt_id (chart z z)).hasFDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [nhdsWithin_le_nhds ((chart z).open_target.mem_nhds
      ((chart z).map_source (chart_mem z)))] with y hy
    exact (chart z).right_inv hy
  · exact (chart z).right_inv ((chart z).map_source (chart_mem z))

lemma logcont {z : ℂ} (h : 0 < z.re) : ContinuousAt Complex.log z := by
  exact continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl h))


noncomputable def V (w : ℂ) : ℂ :=
  Complex.I * w + (1 - Complex.normSq w) • w

noncomputable def X (z : Surface.{u}) : TangentSpace 𝓘(ℝ, Plane) z :=
  lin (V (Complex.exp z.down - 2))

lemma Vre (w : ℂ) : (V w).re = -w.im + (1 - Complex.normSq w) * w.re := by
  simp [V, Complex.mul_re]

lemma Vim (w : ℂ) : (V w).im = w.re + (1 - Complex.normSq w) * w.im := by
  simp [V, Complex.mul_im]

open MvPolynomial in
lemma poly : IsPolynomialVectorField X := by
  let a : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - 2
  let b : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let r := 1 - (a * a + b * b)
  intro z
  refine ⟨(chart z).source, (chart z).open_source, chart_mem z, fun _ h => h,
    ![-b + r * a, a + r * b], ?_⟩
  intro y hy
  refine ⟨ContinuousLinearMap.id ℝ Plane, Fderiv y, ?_⟩
  have he : chartAt Plane z = chart z := rfl
  rw [he]
  intro i
  fin_cases i
  · simp [X, lin_zero, Vre, a, b, r, chart_eq, F, lin_one, Complex.normSq_apply]
  · simp [X, lin_one, Vim, a, b, r, chart_eq, F, lin_zero, Complex.normSq_apply]

lemma rederiv {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).re) v.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

lemma imderiv {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).im) v.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

lemma normderiv {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => Complex.normSq (f s))
      (2 * ((f t).re * v.re + (f t).im * v.im)) t := by
  convert ((rederiv h).mul (rederiv h)).add ((imderiv h).mul (imderiv h)) using 1 <;>
    first | rfl | (funext s; exact Complex.normSq_apply _) | ring

lemma radial {f : ℝ → ℂ} {t : ℝ} (h : HasDerivAt f (V (f t)) t) :
    HasDerivAt (fun s => Complex.normSq (f s))
      (2 * Complex.normSq (f t) * (1 - Complex.normSq (f t))) t := by
  convert normderiv h using 1
  rw [Vre, Vim]
  simp only [Complex.normSq_apply]
  ring

lemma anti_periodic {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic f T) (ha : Antitone f) : ∀ s t, f s = f t := by
  have hc : ∀ s t : ℝ, f s ≤ f t := by
    intro s t
    obtain ⟨n, hn⟩ := exists_nat_ge ((t-s)/T)
    have H := (div_le_iff₀ hT).mp hn
    rw [← hp.nat_mul n s]
    exact ha (by linarith)
  intro s t
  exact le_antisymm (hc s t) (hc t s)

lemma unit_orbit {f : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic f T) (hn : ∀ t, f t ≠ 0)
    (hd : ∀ t, HasDerivAt f (V (f t)) t) : ∀ t, Complex.normSq (f t) = 1 := by
  let L : ℝ → ℝ := fun t => (Complex.normSq (f t) - 1)^2
  have dL (t : ℝ) : HasDerivAt L
      (-4 * Complex.normSq (f t) * (Complex.normSq (f t) - 1)^2) t := by
    convert ((radial (hd t)).sub_const 1).pow 2 using 1 <;> first | rfl | ring
  have ha : Antitone L := antitone_of_deriv_nonpos
    (fun t => (dL t).differentiableAt) (fun t => by
      rw [(dL t).deriv]
      have h := Complex.normSq_nonneg (f t)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have hc := anti_periodic hT (fun t => by dsimp [L]; rw [hp t]) ha
  have he : L = fun _ => L 0 := funext (fun t => hc t 0)
  intro t
  have hz := (dL t).deriv
  rw [he, deriv_const] at hz
  have hpos : 0 < Complex.normSq (f t) := by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hn t))
  rcases mul_eq_zero.mp hz.symm with h | h
  · exfalso
    nlinarith
  · nlinarith

noncomputable def rot (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

lemma drot (t : ℝ) : HasDerivAt rot (Complex.I * rot t) t := by
  have H := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t
    ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I)
  change HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) _ t
  convert H using 1 <;> first | rfl | simp [rot, mul_comm]

lemma rot_norm (t : ℝ) : ‖rot t‖ = 1 := by
  simp [rot, Complex.norm_exp, Complex.mul_re]

lemma rot_periodic : Function.Periodic rot (2 * Real.pi) := by
  intro t
  change Complex.exp (((↑(t + 2 * Real.pi)) : ℂ) * Complex.I) = _
  push_cast
  rw [add_mul]
  exact Complex.exp_periodic _

lemma eq_rot_of_unit {w : ℂ} (h : Complex.normSq w = 1) : rot w.arg = w := by
  have h' : ‖w‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg w]
  simpa [rot, h'] using Complex.norm_mul_exp_arg_mul_I w

lemma rotating_unique {f g : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (Complex.I * f t) t)
    (hg : ∀ t, HasDerivAt g (Complex.I * g t) t)
    (h₀ : f 0 = g 0) : f = g := by
  let L := fun t => Complex.normSq (f t - g t)
  have hd (t : ℝ) : HasDerivAt L 0 t := by
    have H := normderiv ((hf t).sub (hg t))
    change HasDerivAt L _ t at H
    convert H using 1
    simp only [Pi.sub_apply, ← mul_sub, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub, add_zero, zero_add]
    ring
  have hdiff : Differentiable ℝ L := fun t => (hd t).differentiableAt
  have hmono := monotone_of_deriv_nonneg hdiff (fun t => by rw [(hd t).deriv])
  have hanti := antitone_of_deriv_nonpos hdiff (fun t => by rw [(hd t).deriv])
  funext t
  have hz : L t = L 0 := le_antisymm
    (by rcases le_total t 0 with h|h; exact hmono h; exact hanti h)
    (by rcases le_total t 0 with h|h; exact hanti h; exact hmono h)
  have hz' : Complex.normSq (f t - g t) = 0 := by simpa [L, h₀] using hz
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz')

lemma unit_range {f : ℝ → ℂ} (hd : ∀ t, HasDerivAt f (V (f t)) t)
    (hu : ∀ t, Complex.normSq (f t) = 1) : range f = range rot := by
  let a := (f 0).arg
  have h := rotating_unique
    (fun t => by simpa [V, hu t] using hd t)
    (g := fun t => rot (t + a))
    (fun t => by simpa [Function.comp_def] using (drot (t+a)).scomp t ((hasDerivAt_id t).add_const a : HasDerivAt (fun s => s+a) 1 t))
    (by simpa [a] using (eq_rot_of_unit (hu 0)).symm)
  rw [h]
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t + a, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t - a, by simp⟩

lemma project {g : ℝ → Surface.{u}} (h : IsMIntegralCurve g X) (t : ℝ) :
    HasDerivAt (fun s => Complex.exp (g s).down - 2) (V (Complex.exp (g t).down - 2)) t := by
  let D : ℝ →L[ℝ] Plane := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (g t))
  have H : HasFDerivAt (F ∘ g) ((ContinuousLinearMap.id ℝ Plane).comp D) t :=
    ((Fderiv (g t)).comp t (h t)).hasFDerivAt
  rw [ContinuousLinearMap.id_comp] at H
  have hv : D 1 = (X (g t) : Plane) := by
    change (1 : ℝ) • (X (g t) : Plane) = _
    exact one_smul ℝ _
  have H' : HasDerivAt (F ∘ g) (X (g t)) t := by
    have H₀ := H.hasDerivAt
    rw [hv] at H₀
    exact H₀
  have H'' := lin.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t H'
  simpa [Function.comp_def, F, X] using H''.sub_const 2

lemma integral {g : ℝ → Surface.{u}} (hc : Continuous g)
    (hd : ∀ t, HasDerivAt (F ∘ g) (X (g t)) t) : IsMIntegralCurve g X := by
  intro t
  refine ⟨hc.continuousAt, ?_⟩
  change HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) t g)
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (g t))) _ _
  unfold writtenInExtChartAt
  rw [extChartAt_model_space_eq_id, written]
  change HasFDerivWithinAt (chart (g t) ∘ g) _ _ t
  exact (hd t).hasFDerivAt.hasFDerivWithinAt

noncomputable def shift (n : ℕ) : ℂ := (n : ℂ) * (2 * Real.pi * Complex.I)
noncomputable def lift (n : ℕ) (t : ℝ) : Surface.{u} := ⟨Complex.log (2 + rot t) + shift n⟩

lemma pos_re (t : ℝ) : 0 < (2 + rot t).re := by
  have h := Complex.abs_re_le_norm (rot t)
  rw [rot_norm] at h
  have hh := (abs_le.mp h).1
  simp
  linarith

lemma shift_im (n : ℕ) : (shift n).im = (n : ℝ) * (2 * Real.pi) := by
  simp [shift, Complex.mul_im]

lemma shift_exp (n : ℕ) : Complex.exp (shift n) = 1 := by
  simp [shift, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]

lemma lift_exp (n : ℕ) (t : ℝ) : Complex.exp (lift.{u} n t).down = 2 + rot t := by
  change Complex.exp (Complex.log (2 + rot t) + shift n) = _
  rw [Complex.exp_add, shift_exp, mul_one, Complex.exp_log]
  intro e
  have h := pos_re t
  rw [e] at h
  simpa using h

lemma lift_cont (n : ℕ) : Continuous (lift.{u} n) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hh : ContinuousAt (fun s => (2 : ℂ) + rot s) t := continuousAt_const.add (drot t).continuousAt
  have hlog : ContinuousAt (fun s => Complex.log (2 + rot s)) t :=
    (logcont (pos_re t)).comp (f := fun s : ℝ => (2 : ℂ) + rot s) hh
  have hl : ContinuousAt (fun s => Complex.log (2 + rot s) + shift n) t :=
    hlog.add continuousAt_const
  have hu : Continuous (fun z : ℂ => (ULift.up z : Surface.{u})) :=
    Homeomorph.ulift.symm.continuous
  exact hu.continuousAt.comp (f := fun s : ℝ => Complex.log (2 + rot s) + shift n) hl

lemma lift_int (n : ℕ) : IsMIntegralCurve (lift.{u} n) X := by
  apply integral (lift_cont n)
  intro t
  have hu : Complex.normSq (rot t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, rot_norm]
    norm_num
  have hh := lin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((drot t).const_add (2 : ℂ))
  have hfun : F ∘ lift n = fun s => lin ((2 : ℂ) + rot s) := by
    funext s
    exact congrArg lin (lift_exp n s)
  rw [hfun]
  simpa [Function.comp_def, X, lift_exp, V, hu] using hh

lemma lift_nonconst (n : ℕ) : ∃ s t : ℝ, lift.{u} n s ≠ lift.{u} n t := by
  refine ⟨0, Real.pi, ?_⟩
  intro he
  have h := congrArg (fun z : Surface.{u} => Complex.exp z.down) he
  change Complex.exp (lift n 0).down = Complex.exp (lift n Real.pi).down at h
  rw [lift_exp, lift_exp, add_right_inj] at h
  have hh := congrArg Complex.re h
  simp [rot, Complex.exp_mul_I] at hh
  norm_num at hh

def U (n : ℕ) : Set Surface.{u} :=
  {z | (z.down - shift n).im ∈ Ioo (-Real.pi) Real.pi ∧ Complex.exp z.down ≠ 2}

lemma Uopen (n : ℕ) : IsOpen (U n) :=
  (isOpen_Ioo.preimage (Complex.continuous_im.comp (Homeomorph.ulift.continuous.sub continuous_const))).inter
    (isOpen_ne.preimage (Complex.continuous_exp.comp Homeomorph.ulift.continuous))

lemma lift_U (n : ℕ) (t : ℝ) : lift.{u} n t ∈ U n := by
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (pos_re t))
  have hp := Real.pi_pos
  refine ⟨?_, ?_⟩
  · change (Complex.log (2 + rot t) + shift n - shift n).im ∈ Ioo (-Real.pi) Real.pi
    rw [add_sub_cancel_right, Complex.log_im]
    exact ⟨by linarith [(abs_lt.mp harg).1], by linarith [(abs_lt.mp harg).2]⟩
  · rw [lift_exp]
    intro he
    have hh : rot t = 0 := by linear_combination he
    have hz := rot_norm t
    rw [hh, norm_zero] at hz
    norm_num at hz

lemma inj_U (n : ℕ) : InjOn (fun z : Surface.{u} => Complex.exp z.down) (U n) := by
  intro z hz w hw h
  have h1 : Complex.exp (z.down - shift n) = Complex.exp (w.down - shift n) := by
    change Complex.exp z.down = Complex.exp w.down at h
    rw [Complex.exp_sub, Complex.exp_sub, h]
  have h2 := congrArg Complex.log h1
  rw [Complex.log_exp hz.1.1 hz.1.2.le, Complex.log_exp hw.1.1 hw.1.2.le] at h2
  exact ULift.ext _ _ (sub_left_inj.mp h2)

lemma cyc (n : ℕ) : IsLimitCycle X (range (lift.{u} n)) := by
  refine ⟨⟨lift n, 2 * Real.pi, by positivity, ?_, lift_int n, lift_nonconst n, rfl⟩,
    U n, Uopen n, ?_, ?_⟩
  · intro t
    simp only [lift, rot_periodic t]
  · rintro _ ⟨t, rfl⟩
    exact lift_U n t
  · rintro _ ⟨g, T, hT, hp, hi, _, rfl⟩ hs
    let f := fun t => Complex.exp (g t).down - 2
    have hg (t : ℝ) : g t ∈ U n := hs ⟨t, rfl⟩
    have hr : range f = range rot := unit_range (project hi) (unit_orbit hT
      (fun t => by dsimp [f]; rw [hp t])
      (fun t => sub_ne_zero.mpr (hg t).2) (project hi))
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      have hm : f t ∈ range rot := hr ▸ mem_range_self t
      obtain ⟨s, hs⟩ := hm
      refine ⟨s, inj_U n (lift_U n s) (hg t) ?_⟩
      change _ = _ 
      dsimp only
      rw [lift_exp]
      dsimp [f] at hs
      linear_combination hs
    · rintro ⟨s, rfl⟩
      have hm : rot s ∈ range f := hr.symm ▸ mem_range_self s
      obtain ⟨t, ht⟩ := hm
      refine ⟨t, inj_U n (hg t) (lift_U n s) ?_⟩
      change _ = _ 
      dsimp only
      rw [lift_exp]
      dsimp [f] at ht
      linear_combination ht

lemma range_inj : Function.Injective (fun n : ℕ => range (lift.{u} n)) := by
  intro m n h
  change range (lift.{u} m) = range (lift.{u} n) at h
  by_contra hmn
  have hm : lift m 0 ∈ U m := lift_U m 0
  have hn : lift m 0 ∈ U n := by
    have he : lift m 0 ∈ range (lift.{u} n) := h ▸ mem_range_self 0
    obtain ⟨t, ht⟩ := he
    rw [← ht]
    exact lift_U n t
  have hm' := hm.1
  have hn' := hn.1
  simp only [mem_Ioo, Complex.sub_im, shift_im] at hm' hn'
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hh : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2 * Real.pi by positivity)
    linarith [hm'.2, hn'.1]
  · have hh : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2 * Real.pi by positivity)
    linarith [hn'.2, hm'.1]

end MO500613

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500613.main) := by
  intro H
  have hf := H (ULift ℂ) MO500613.affine MO500613.X MO500613.poly
  exact (Set.infinite_range_of_injective MO500613.range_inj)
    (hf.subset (by rintro _ ⟨n, rfl⟩; exact MO500613.cyc n))
