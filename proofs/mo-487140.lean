import OMAStatements.S_mo_487140

namespace OMA.S_mo_487140
open Real Set Filter MeasureTheory Topology
open scoped FourierTransform Interval

private noncomputable def cusp := Function.update (fun x : ℝ => (1-log x)⁻¹) 0 0
private noncomputable def slope (x : ℝ) := 1/(x*(1-log x)^2)

private theorem cusp_cont : ContinuousOn cusp (Icc 0 1) := by
  intro x hx
  by_cases h : x = 0
  · subst x; apply ContinuousAt.continuousWithinAt
    unfold cusp; rw [continuousAt_update_same]
    apply tendsto_inv_atTop_zero.comp
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero
    exact tendsto_atTop_add_const_left _ (1:ℝ) h
  · apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr_of_eventuallyEq (f := fun x : ℝ => (1-log x)⁻¹) _ ?_
    · apply ContinuousAt.inv₀ (continuousAt_const.sub (Real.continuousAt_log h))
      change 1-log x ≠ 0; have hh := Real.log_nonpos hx.1 hx.2; linarith
    · filter_upwards [isOpen_ne.mem_nhds h] with y hy; simp [cusp,Function.update_of_ne hy]

private theorem cusp_deriv {x : ℝ} (hx : x ∈ Ioo 0 1) : HasDerivAt cusp (slope x) x := by
  have l := Real.hasDerivAt_log hx.1.ne'
  have pos : 0 < 1-log x := by have := Real.log_nonpos hx.1.le hx.2.le; linarith
  have H := ((hasDerivAt_const x (1:ℝ)).sub l).inv pos.ne'
  apply HasDerivAt.congr_of_eventuallyEq (f := fun x : ℝ => (1-log x)⁻¹) _ ?_
  · convert H using 1 <;> first | rfl | (dsimp [slope]; field_simp [hx.1.ne',pos.ne'] <;> ring)
  · filter_upwards [isOpen_ne.mem_nhds hx.1.ne'] with y hy; simp [cusp,Function.update_of_ne hy]

private noncomputable def g : ℝ → ℝ := (Ioc 0 1).indicator slope - (Ioc 1 2).indicator (fun _ => 1)
private noncomputable def f (x : ℝ) := ∫ t in (0 : ℝ)..x, g t

private theorem gi : Integrable g := by
  have h := intervalIntegral.integrableOn_deriv_of_nonneg cusp_cont (fun _ hx => cusp_deriv hx) (fun x hx => by have pos := hx.1; unfold slope; positivity)
  exact (h.integrable_indicator measurableSet_Ioc).sub ((integrableOn_const (C := (1:ℝ)) (by simp : volume (Ioc (1 : ℝ) 2) ≠ ⊤)).integrable_indicator measurableSet_Ioc)

private theorem fc : Continuous f := intervalIntegral.continuous_primitive (fun _ _ => gi.intervalIntegrable) 0

private theorem fsmall {x : ℝ} (hx : x ∈ Icc 0 1) : f x = cusp x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (cusp_cont.mono (Icc_subset_Icc le_rfl hx.2))
    (f' := g) (fun y hy => by
      have hh : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans_le hx.2⟩
      simpa [g,hh.1,hh.2.le,show ¬ 1 < y by linarith [hh.2 ] ] using cusp_deriv hh) gi.intervalIntegrable
  simpa [f,cusp] using h

private theorem fneg {x : ℝ} (hx : x ≤ 0) : f x = 0 := by
  unfold f; rw [intervalIntegral.integral_symm]
  have h : ∫ t in x..0, g t = ∫ t in x..0, (0:ℝ) := intervalIntegral.integral_congr_Ioo_of_le hx (by
    intro y hy; simp [g,show ¬ 0 < y by linarith [hy.2],show ¬ 1 < y by linarith [hy.2 ] ])
  simp [h]

private theorem fmid {x : ℝ} (hx : x ∈ Icc 1 2) : f x = 2-x := by
  have h : ∫ t in (1:ℝ)..x, g t = ∫ t in (1:ℝ)..x, (-1:ℝ) := intervalIntegral.integral_congr_Ioo_of_le hx.1 (by
    intro y hy; simp [g,not_le.mpr hy.1,hy.1,hy.2.le.trans hx.2])
  have e := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=1) (c:=x) gi.intervalIntegrable gi.intervalIntegrable
  change f 1 + _ = f x at e
  rw [fsmall (by norm_num : 1 ∈ Icc (0:ℝ) 1),h] at e
  simpa [cusp] using (show f x = 2-x by simp [cusp] at e; linarith)

private theorem flarge {x : ℝ} (hx : 2 ≤ x) : f x = 0 := by
  have h : ∫ t in (2:ℝ)..x, g t = ∫ t in (2:ℝ)..x, (0:ℝ) := intervalIntegral.integral_congr_Ioo_of_le hx (by
    intro y hy; simp [g,not_le.mpr hy.1,show ¬ y ≤ 1 by linarith [hy.1 ] ])
  have e := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=2) (c:=x) gi.intervalIntegrable gi.intervalIntegrable
  change f 2 + _ = f x at e
  rw [fmid (by norm_num : 2 ∈ Icc (1:ℝ) 2),h] at e
  simpa using e.symm

private theorem fsupp : HasCompactSupport f := HasCompactSupport.intro (isCompact_Icc (a:=(0:ℝ)) (b:=2)) (by
  intro x hx; by_cases h : x ≤ 0; exact fneg h; exact flarge (by by_contra! hh; exact hx ⟨by linarith,hh.le⟩))

private theorem fpos (x : ℝ) : 0 ≤ f x := by
  by_cases h : x ≤ 0; simp [fneg h]
  by_cases lx : x ≤ 1
  · rw [fsmall ⟨le_of_not_ge h,lx⟩]; simp [cusp,Function.update_of_ne (ne_of_gt (lt_of_not_ge h))]
    have := Real.log_nonpos (le_of_not_ge h) lx; linarith
  by_cases ux : x ≤ 2; rw [fmid ⟨le_of_not_ge lx,ux⟩]; linarith
  simp [flarge (le_of_not_ge ux)]
private noncomputable def probe (a : ℝ) := (Ioi (0:ℝ)).indicator (fun ξ : ℝ => Complex.exp (((-(2*π*a) : ℝ) : ℂ)*ξ))

private theorem probe_int {a : ℝ} (ha : 0 < a) : Integrable (probe a) :=
  (integrableOn_exp_mul_complex_Ioi (a := ((-(2*π*a) : ℝ) : ℂ)) (by simp; positivity) 0).integrable_indicator measurableSet_Ioi

private theorem probe_le {a : ℝ} (ha : 0 < a) (ξ : ℝ) : ‖probe a ξ‖ ≤ 1 := by
  by_cases h : 0 < ξ
  · simp [probe,h,Complex.norm_exp]; positivity
  · simp [probe,h]

private theorem transform {a : ℝ} (ha : 0 < a) (x : ℝ) :
    𝓕 (probe a) x = ((2*π : ℝ) : ℂ)⁻¹ * ((a:ℂ)+(x:ℂ)*Complex.I)⁻¹ := by
  let c : ℂ := -((2*π : ℝ):ℂ)*((a:ℂ)+(x:ℂ)*Complex.I)
  have hc : c.re < 0 := by dsimp [c]; simp; positivity
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ ξ : ℝ, (Ioi (0:ℝ)).indicator (fun t : ℝ => Complex.exp (c*t)) ξ := by
      apply integral_congr_ae; filter_upwards with ξ
      by_cases h : ξ ∈ Ioi (0:ℝ)
      · simp only [probe,indicator_of_mem h,smul_eq_mul,←Complex.exp_add]; congr 1
        push_cast; dsimp [c]; push_cast; ring
      · simp [probe,indicator_of_notMem h,h]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi,integral_exp_mul_complex_Ioi hc]
      simp [c,div_eq_mul_inv,mul_comm]

private noncomputable def F (x : ℝ) : ℂ := f x
private theorem Fc : Continuous F := Complex.continuous_ofReal.comp fc
private theorem Fsupp : HasCompactSupport F := fsupp.comp_left (g := Complex.ofReal) (by simp)
private theorem Fi : Integrable F := Fc.integrable_of_hasCompactSupport Fsupp

private theorem swap {a : ℝ} (ha : 0 < a) :
    (∫ ξ : ℝ, 𝓕 F ξ * probe a ξ) = ∫ x : ℝ, F x * 𝓕 (probe a) x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner Fi (probe_int ha)

private noncomputable def w (a x : ℝ) := x*f x/(a^2+x^2)
private theorem wzero (a x : ℝ) : 0 ≤ w a x := by
  by_cases h : 0 ≤ x
  · exact div_nonneg (mul_nonneg h (fpos x)) (by positivity)
  · simp [w,fneg (le_of_not_ge h)]

private theorem wimag {a : ℝ} (ha : 0 < a) (x : ℝ) :
    w a x = -(2*π)*(F x * 𝓕 (probe a) x).im := by
  rw [transform ha]
  simp [F, w, Complex.mul_im,Complex.inv_im,Complex.inv_re,Complex.normSq_apply, sq, div_eq_mul_inv, field, Real.pi_ne_zero] <;> ring

private theorem wbound (hf : Integrable (𝓕 F)) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, w a x) ≤ 2*π*(∫ ξ : ℝ, ‖𝓕 F ξ‖) := by
  have hc : Continuous (𝓕 (probe a)) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ (probe_int ha)
  have hi : Integrable (fun x => F x * 𝓕 (probe a) x) := (Fc.mul hc).integrable_of_hasCompactSupport Fsupp.mul_right
  have hnorm : ‖∫ ξ : ℝ, 𝓕 F ξ * probe a ξ‖ ≤ ∫ ξ : ℝ, ‖𝓕 F ξ‖ :=
    norm_integral_le_of_norm_le hf.norm (ae_of_all _ fun ξ => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (probe_le ha ξ))
  rw [swap ha] at hnorm
  simp_rw [wimag ha]; rw [integral_const_mul]
  have hi' : (∫ x, (F x * 𝓕 (probe a) x).im) = (∫ x, F x * 𝓕 (probe a) x).im := integral_im hi
  rw [hi']
  have h := (neg_le_abs (∫ x, F x * 𝓕 (probe a) x).im).trans (Complex.abs_im_le_norm _)
  nlinarith [mul_le_mul_of_nonneg_left (h.trans hnorm) (le_of_lt (by positivity : 0 < 2*π))]
private theorem wi {a : ℝ} (ha : 0 < a) : Integrable (w a) := by
  have c : Continuous (w a) := (continuous_id.mul fc).div (by fun_prop) (fun x => by dsimp; positivity)
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a:=(0:ℝ)) (b:=2)) (by
    intro x hx; by_cases h : x ≤ 0; simp [w,fneg h]
    simp [w,flarge (show 2 ≤ x by by_contra! hh; exact hx ⟨by linarith,hh.le⟩)]))

private theorem mass {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (∫ x in a..1, f x / x) = log (1-log a) := by
  let P (x : ℝ) := -log (1-log x)
  have step (x : ℝ) (hx : x ∈ Icc a 1) : HasDerivAt P (f x/x) x := by
    have xp := ha.trans_le hx.1
    have den : 0 < 1-log x := by have := Real.log_nonpos xp.le hx.2; linarith
    have H := (((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_log xp.ne')).log den.ne').neg
    rw [fsmall ⟨xp.le,hx.2⟩,cusp,Function.update_of_ne xp.ne']
    convert H using 1 <;> first | rfl | (dsimp; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=P) (f':=fun x => f x/x) (a:=a) (b:=1)
    (by rw [uIcc_of_le ha1]; exact step) (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ha1]; exact fc.continuousOn.div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne'))
  simpa [P] using h

private theorem mass_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : log (1-log a) ≤ 2*∫ x, w a x := by
  have h : (∫ x in a..1, f x/x) ≤ ∫ x in a..1, 2*w a x := by
    apply intervalIntegral.integral_mono_on ha1
    · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ha1]
      exact fc.continuousOn.div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne')
    · exact ((wi ha).const_mul 2).intervalIntegrable
    · intro x hx
      have xp := ha.trans_le hx.1
      unfold w
      rw [← mul_div_assoc,div_le_div_iff₀ xp (by positivity)]
      nlinarith [mul_nonneg (fpos x) (mul_nonneg (sub_nonneg.mpr hx.1) (add_nonneg xp.le ha.le))]
  rw [mass ha ha1,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ha1] at h
  exact h.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral (wi ha) (ae_of_all _ (wzero a))) (by norm_num))

end OMA.S_mo_487140

open OMA.S_mo_487140 Real MeasureTheory Filter in
open scoped FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_487140.main := by
  intro universal
  have hf := universal f (fc.integrable_of_hasCompactSupport fsupp) ⟨0,g,gi, ae_of_all _ (fun _ => by simp [f])⟩
  change Integrable (𝓕 F) at hf
  let M := 4*π*(∫ ξ : ℝ, ‖𝓕 F ξ‖)
  have mp : 0 ≤ M := by dsimp [M]; positivity
  let a := exp (1-exp (M+1))
  have ap : 0 < a := exp_pos _
  have al : a ≤ 1 := by unfold a; rw [exp_le_one_iff]; have := Real.add_one_le_exp (M+1); linarith
  have hl : log (1-log a) = M+1 := by simp [a]
  have hb := mass_le ap al
  rw [hl] at hb
  have upper := wbound hf ap
  dsimp [M] at hb; linarith
