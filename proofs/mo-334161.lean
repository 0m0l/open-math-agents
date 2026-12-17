import OMAStatements.S_mo_334161
import Mathlib

-- Wiener–Ikehara: ported from PrimeNumberTheoremAnd (A. Kontorovich, T. Tao et al., Apache 2.0) via proofs/Erdos969.erdos_969.variants.prime_number_theorem.lean.
namespace h7_WI

section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end PNTX_Sobolev

section PNTX_Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

end PNTX_Fourier

section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

end PNTX_Smooth

section PNTX_Wiener

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

theorem isBigO_natCast {f g : ℝ → ℝ} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

scoped instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
scoped instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp

lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx

lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)

lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

open _root_.Finset in
lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

open _root_.Finset in
lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma _root_.Filter.EventuallyEq.h7_summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.h7_summable, huv.symm.h7_summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma _root_.Asymptotics.IsBigO.h7_add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma _root_.Asymptotics.IsBigO.h7_sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).h7_sq.trans ; simp_rw [add_comm a]
  refine IsBigO.h7_add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).h7_sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert isBigO_natCast (nnabla_bound C hx) ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)

lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm

lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩

noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring

lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f

noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]

lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4

lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this

lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith

lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A
end PNTX_Wiener

end h7_WI


namespace Gem2Mo334161PNT

open Complex Filter Topology Finset BigOperators

/-- Abstract Wiener-Ikehara signature matching `h7_WI.WienerIkeharaTheorem'`. -/
def WienerIkeharaHyp : Prop :=
  ∀ {f : ℕ → ℝ} {A : ℝ} {G : ℂ → ℂ},
    0 ≤ f →
    (∀ σ' : ℝ, 1 < σ' → Summable (fun n => ‖LSeries.term (fun n => (f n : ℂ)) σ' n‖)) →
    (∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ range N, f n ≤ C * N) →
    ContinuousOn G {s | 1 ≤ s.re} →
    Set.EqOn G (fun s => LSeries (fun n => (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re} →
    Tendsto (fun N : ℕ => (∑ n ∈ range N, f n) / N) atTop (𝓝 A)

private lemma lss_of_le_vonMangoldt (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n, g n ≤ ArithmeticFunction.vonMangoldt n) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ‖LSeries.term (fun n => (g n : ℂ)) s n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt hs))
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · gcongr
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg0 n),
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using hg n

private lemma cheby_of_le_vonMangoldt (g : ℕ → ℝ)
    (hg : ∀ n, g n ≤ ArithmeticFunction.vonMangoldt n) :
    ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ range N, g n ≤ C * N := by
  refine ⟨Real.log 4 + 4, fun N => ?_⟩
  have h1 : ∑ n ∈ range N, ArithmeticFunction.vonMangoldt n ≤ Chebyshev.psi N := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg (fun n hn => by
      simp only [mem_range, mem_Icc] at hn ⊢; omega)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h2 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  exact (sum_le_sum fun n _ => hg n).trans (h1.trans h2)

lemma psi_ap (hWI : WienerIkeharaHyp) {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, ArithmeticFunction.vonMangoldt.residueClass r n) / N)
      atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  refine hWI
    (fun n => ArithmeticFunction.vonMangoldt.residueClass_nonneg r n)
    (fun σ' hσ' => lss_of_le_vonMangoldt _
      (ArithmeticFunction.vonMangoldt.residueClass_nonneg r)
      (ArithmeticFunction.vonMangoldt.residueClass_le r)
      (s := (σ' : ℂ)) (by simpa using hσ'))
    (cheby_of_le_vonMangoldt _ (ArithmeticFunction.vonMangoldt.residueClass_le r))
    (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux r)
    (fun s hs => ?_)
  have heq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux hr hs
  simpa using heq

private lemma nonprime_residueClass_tendsto {q : ℕ} (r : ZMod q) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ (range N).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt.residueClass r n) / N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hb : ∀ N : ℕ,
      ‖(∑ n ∈ (range N).filter (fun n => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt.residueClass r n) / N‖ ≤
        C * (Real.sqrt N / N) := by
    intro N
    have hnn : 0 ≤ ∑ n ∈ (range N).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt.residueClass r n :=
      sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg r n
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnn, Nat.abs_cast, mul_div_assoc']
    gcongr
    refine le_trans ?_ (hC N)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    calc _ ≤ ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n :=
          sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt.residueClass_le r n
      _ ≤ _ := by
        rw [← sum_filter_ne_zero]
        refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        simp only [mem_filter, mem_range, mem_Ioc] at hn ⊢
        exact ⟨⟨Nat.pos_of_ne_zero fun h0 => hn.2 (by simp [h0]), hn.1.1.le⟩, hn.1.2⟩
  have hs : Tendsto (fun N : ℕ => Real.sqrt N / N) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine this.congr fun N => ?_
    simp [Real.sqrt_div_self']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  simpa using hs.const_mul C

lemma theta_ap (hWI : WienerIkeharaHyp) {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r) :
    Tendsto (fun N : ℕ =>
      (∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter (fun p : ℕ => (p : ZMod q) = r),
        Real.log p) / N)
      atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have h1 := ((psi_ap hWI hr).sub (nonprime_residueClass_tendsto r)).comp (tendsto_add_atTop_nat 1)
  have h2 := h1.mul ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat)
  have hlim : ((q.totient : ℝ)⁻¹ - 0) * (1 + 0) = (q.totient : ℝ)⁻¹ := by ring
  rw [hlim] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hsum : ∑ n ∈ range (N + 1), ArithmeticFunction.vonMangoldt.residueClass r n -
      ∑ n ∈ (range (N + 1)).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt.residueClass r n =
      ∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter (fun p : ℕ => (p : ZMod q) = r),
        Real.log p := by
    rw [← sum_filter_add_sum_filter_not (range (N + 1)) Nat.Prime, add_sub_cancel_right]
    rw [← sum_filter_add_sum_filter_not ((range (N + 1)).filter Nat.Prime)
      (fun p : ℕ => (p : ZMod q) = r)]
    have hzero : ∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => ¬ (p : ZMod q) = r),
        ArithmeticFunction.vonMangoldt.residueClass r p = 0 := by
      refine sum_eq_zero fun p hp => ?_
      simp only [mem_filter] at hp
      simp [ArithmeticFunction.vonMangoldt.residueClass, hp.2]
    rw [hzero, add_zero]
    refine sum_congr rfl fun p hp => ?_
    simp only [mem_filter] at hp
    simp [ArithmeticFunction.vonMangoldt.residueClass, hp.2,
      ArithmeticFunction.vonMangoldt_apply_prime hp.1.2]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  simp only [Function.comp_apply, ← sub_div, hsum, Nat.cast_add, Nat.cast_one]
  field_simp

lemma pi_from_theta (P : ℕ → Prop) [DecidablePred P] {c : ℝ} (hc : 0 ≤ c)
    (htheta : Tendsto (fun N : ℕ =>
      (∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter P, Real.log p) / N) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ =>
      ((((range (N + 1)).filter Nat.Prime).filter P).card : ℝ) / ((N : ℝ) / Real.log N))
      atTop (𝓝 c) := by
  set T : ℕ → ℝ := fun N => ∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter P, Real.log p
  set K : ℕ → ℝ := fun N => ((((range (N + 1)).filter Nat.Prime).filter P).card : ℝ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / (4 * (c + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_ge : 1 / 2 ≤ 1 - δ := by linarith
  have hc_gap : c / (1 - δ) - c ≤ ε / 2 := by
    have hdiff : c / (1 - δ) - c = c * δ / (1 - δ) := by field_simp; ring
    rw [hdiff, div_le_iff₀ h1δ_pos]
    have hδ2 : δ ≤ ε / (4 * (c + 1)) := min_le_right _ _
    have hmul : c * δ ≤ (c + 1) * (ε / (4 * (c + 1))) := by
      nlinarith
    have hsimp : (c + 1) * (ε / (4 * (c + 1))) = ε / 4 := by
      have hc1 : c + 1 ≠ 0 := by positivity
      field_simp
    nlinarith
  have h_small1 : Tendsto (fun N : ℕ => Real.log N / (N : ℝ) ^ δ) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have h_small2 : Tendsto (fun N : ℕ => Real.log N / (N : ℝ)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr fun N => ?_
    simp
  have h_small : Tendsto (fun N : ℕ => Real.log N / (N : ℝ) ^ δ + Real.log N / (N : ℝ))
      atTop (𝓝 0) := by
    simpa using h_small1.add h_small2
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htheta (min (ε / 2) ((1 - δ) * (ε / 4)))
    (lt_min (by positivity) (by positivity))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp h_small (ε / 4) (by positivity)
  refine ⟨max 2 (max N₁ N₂), fun N hN => ?_⟩
  have hN_ge2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge2' : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog_pos : 0 < Real.log N := Real.log_pos hN_gt1
  have hdiv_eq : K N / ((N : ℝ) / Real.log N) = K N * Real.log N / N := by
    rw [div_div_eq_mul_div]
  -- Lower bound: T N ≤ K N * Real.log N
  have hT_le : T N ≤ K N * Real.log N := by
    dsimp [T, K]
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_mul, one_mul]
    refine sum_le_sum fun p hp => ?_
    simp only [mem_filter, mem_range] at hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.1.2.pos
    have hp_le : (p : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.mp hp.1.1)
    exact Real.log_le_log hp_pos hp_le
  have hlow_T := hN₁ N hN_ge1
  rw [Real.dist_eq] at hlow_T
  have hlow1 : c - ε / 2 < T N / N := by
    have := (abs_lt.mp (lt_of_lt_of_le hlow_T (min_le_left _ _))).1
    linarith
  have hlow : c - ε < K N * Real.log N / N := by
    have : T N / N ≤ K N * Real.log N / N := div_le_div_of_nonneg_right hT_le hN_pos.le
    linarith
  -- Upper bound via split at N ^ (1 - δ)
  set S := ((range (N + 1)).filter Nat.Prime).filter P
  set S_sm := S.filter (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) ^ (1 - δ))
  set S_lg := S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ (N : ℝ) ^ (1 - δ))
  have hcard_split : K N = (S_sm.card : ℝ) + (S_lg.card : ℝ) := by
    dsimp [K, S, S_sm, S_lg]
    exact_mod_cast (card_filter_add_card_filter_not _).symm
  have h_sm_card : (S_sm.card : ℝ) ≤ (N : ℝ) ^ (1 - δ) + 1 := by
    have hsub : S_sm ⊆ range (⌊(N : ℝ) ^ (1 - δ)⌋₊ + 1) := by
      intro p hp
      simp only [mem_filter, S_sm] at hp
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor hp.2
    have hc_nat : S_sm.card ≤ ⌊(N : ℝ) ^ (1 - δ)⌋₊ + 1 :=
      (card_le_card hsub).trans (by simp)
    have hc_real : (S_sm.card : ℝ) ≤ (⌊(N : ℝ) ^ (1 - δ)⌋₊ : ℝ) + 1 := by exact_mod_cast hc_nat
    linarith [Nat.floor_le (Real.rpow_nonneg hN_pos.le (1 - δ))]
  have h_sm_bound : (S_sm.card : ℝ) * Real.log N / N ≤
      Real.log N / (N : ℝ) ^ δ + Real.log N / N := by
    calc (S_sm.card : ℝ) * Real.log N / N
        ≤ ((N : ℝ) ^ (1 - δ) + 1) * Real.log N / N := by gcongr
      _ = (N : ℝ) ^ (1 - δ) / (N : ℝ) ^ (1 : ℝ) * Real.log N + Real.log N / N := by
          rw [Real.rpow_one]; ring
      _ = Real.log N / (N : ℝ) ^ δ + Real.log N / N := by
          rw [← Real.rpow_sub hN_pos, show (1 - δ) - 1 = -δ by ring, Real.rpow_neg hN_pos.le,
            inv_mul_eq_div]
  have h_lg_sum : (S_lg.card : ℝ) * ((1 - δ) * Real.log N) ≤ T N := by
    calc (S_lg.card : ℝ) * ((1 - δ) * Real.log N)
        = ∑ _p ∈ S_lg, (1 - δ) * Real.log N := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S_lg, Real.log p := by
          refine sum_le_sum fun p hp => ?_
          simp only [mem_filter, not_le, S_lg] at hp
          rw [← Real.log_rpow hN_pos]
          exact Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hp.2.le
      _ ≤ T N := by
          dsimp [T, S, S_lg]
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
          simp only [mem_filter] at hp
          exact Real.log_nonneg (by exact_mod_cast hp.1.2.one_lt.le)
  have h_lg_bound : (S_lg.card : ℝ) * Real.log N / N ≤ (T N / N) / (1 - δ) := by
    rw [div_le_div_iff₀ hN_pos h1δ_pos]
    calc (S_lg.card : ℝ) * Real.log N * (1 - δ)
        = (S_lg.card : ℝ) * ((1 - δ) * Real.log N) := by ring
      _ ≤ T N := h_lg_sum
      _ = T N / N * N := by field_simp
  have hup_T : (T N / N) / (1 - δ) < c / (1 - δ) + ε / 4 := by
    have ht1 : T N / N < c + (1 - δ) * (ε / 4) := by
      have := (abs_lt.mp (lt_of_lt_of_le hlow_T (min_le_right _ _))).2
      linarith
    rw [div_lt_iff₀ h1δ_pos]
    calc T N / N < c + (1 - δ) * (ε / 4) := ht1
      _ = (c / (1 - δ) + ε / 4) * (1 - δ) := by field_simp
  have hsm_eps : Real.log N / (N : ℝ) ^ δ + Real.log N / N < ε / 4 := by
    have hs := hN₂ N hN_ge2'
    rw [Real.dist_eq, sub_zero] at hs
    exact (abs_lt.mp hs).2
  have hup : K N * Real.log N / N < c + ε := by
    rw [hcard_split, add_mul, add_div]
    linarith [h_sm_bound, h_lg_bound, hup_T, hsm_eps, hc_gap]
  rw [Real.dist_eq, hdiv_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma pi_ap_ratio (hWI : WienerIkeharaHyp) {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r) :
    Tendsto (fun N : ℕ =>
      ((((range (N + 1)).filter Nat.Prime).filter (fun p : ℕ => (p : ZMod q) = r)).card : ℝ) /
        (((range (N + 1)).filter Nat.Prime).card : ℝ))
      atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have h_num := pi_from_theta (fun p : ℕ => (p : ZMod q) = r) (by positivity) (theta_ap hWI hr)
  have hu1 : IsUnit (0 : ZMod 1) := by
    refine ⟨1, Subsingleton.elim _ _⟩
  have h_den0 := pi_from_theta (fun p : ℕ => (p : ZMod 1) = 0) (by positivity)
    (theta_ap hWI (q := 1) (r := 0) hu1)
  have h_den : Tendsto (fun N : ℕ =>
      (((range (N + 1)).filter Nat.Prime).card : ℝ) / ((N : ℝ) / Real.log N))
      atTop (𝓝 1) := by
    simpa [Subsingleton.elim _ (0 : ZMod 1)] using h_den0
  have h_div := h_num.div h_den one_ne_zero
  rw [div_one] at h_div
  refine h_div.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hscale_ne : ((N : ℝ) / Real.log N) ≠ 0 :=
    div_ne_zero (by positivity) (Real.log_pos hN_gt1).ne'
  exact div_div_div_cancel_right₀ hscale_ne _ _

end Gem2Mo334161PNT

namespace Gem2Mo334161Core

open Filter Topology Finset BigOperators OMA.S_mo_334161
open scoped Classical

def PNT_Hyp : Prop :=
  Tendsto (fun N : ℕ =>
    (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / ((N : ℝ) / Real.log N))
    atTop (𝓝 1)

noncomputable def piNat (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter Nat.Prime).card

lemma piNat_mono {m n : ℕ} (h : m ≤ n) : piNat m ≤ piNat n := by
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro k hk
  rw [Finset.mem_range] at hk ⊢
  omega

lemma choose_le_pow_nat (m k : ℕ) : m.choose k ≤ m ^ k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ]
      calc m.choose k + m.choose (k + 1)
          ≤ m ^ k + m ^ (k + 1) := Nat.add_le_add (ih k) (ih (k + 1))
        _ = m ^ k * (1 + m) := by ring
        _ ≤ (m + 1) ^ k * (m + 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) k) (by omega)
        _ = (m + 1) ^ (k + 1) := by ring

lemma pnt_upper_eventually (hPNT : PNT_Hyp) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (piNat N : ℝ) ≤ 2 * (N : ℝ) / Real.log N := by
  have h1 : ∀ᶠ N : ℕ in atTop,
      |((piNat N : ℝ) / ((N : ℝ) / Real.log N)) - 1| < 1 := by
    have h := (Metric.tendsto_nhds.mp hPNT) 1 zero_lt_one
    simpa [Real.dist_eq, piNat] using h
  rw [Filter.eventually_atTop] at h1
  obtain ⟨M, hM⟩ := h1
  refine ⟨max M 3, le_max_right M 3, fun N hN => ?_⟩
  have hNM : M ≤ N := (le_max_left M 3).trans hN
  have hN3 : 3 ≤ N := (le_max_right M 3).trans hN
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log N := Real.log_pos hN_gt1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hscale : 0 < (N : ℝ) / Real.log N := div_pos hN_pos hlog
  have habs := (abs_lt.mp (hM N hNM)).2
  have hlt : (piNat N : ℝ) / ((N : ℝ) / Real.log N) < 2 := by linarith
  have hmul := (div_lt_iff₀ hscale).mp hlt
  linarith [show 2 * ((N : ℝ) / Real.log N) = 2 * (N : ℝ) / Real.log N by ring]

lemma tendsto_nat_floor_atTop_real : Tendsto (fun Y : ℝ => ⌊Y⌋₊) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨(b : ℝ), fun a ha => Nat.le_floor ha⟩

lemma tendsto_pi_floor_div (hPNT : PNT_Hyp) :
    Tendsto (fun Y : ℝ => (piNat ⌊Y⌋₊ : ℝ) / (Y / Real.log Y)) atTop (𝓝 1) := by
  have h_floor_atTop : Tendsto (fun Y : ℝ => ⌊Y⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop_real
  have h1 : Tendsto (fun Y : ℝ =>
      (piNat ⌊Y⌋₊ : ℝ) / ((⌊Y⌋₊ : ℝ) / Real.log (⌊Y⌋₊ : ℝ))) atTop (𝓝 1) :=
    hPNT.comp h_floor_atTop
  have h2 : Tendsto (fun Y : ℝ => (⌊Y⌋₊ : ℝ) / Y) atTop (𝓝 1) := by
    have h_lo : (fun Y : ℝ => 1 - 1 / Y) ≤ᶠ[atTop] (fun Y : ℝ => (⌊Y⌋₊ : ℝ) / Y) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
      have hY_pos : 0 < Y := zero_lt_one.trans hY
      have hlt := (Nat.lt_floor_add_one Y).le
      rw [show (1 : ℝ) - 1 / Y = (Y - 1) / Y by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hY_pos.le
    have h_hi : (fun Y : ℝ => (⌊Y⌋₊ : ℝ) / Y) ≤ᶠ[atTop] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
      have hY_pos : 0 < Y := zero_lt_one.trans hY
      exact (div_le_one hY_pos).mpr (Nat.floor_le hY_pos.le)
    have h_sub : Tendsto (fun Y : ℝ => 1 - 1 / Y) atTop (𝓝 1) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_sub tendsto_const_nhds h_lo h_hi
  have h3 : Tendsto (fun Y : ℝ => Real.log Y / Real.log (⌊Y⌋₊ : ℝ)) atTop (𝓝 1) := by
    have h_inv : Tendsto (fun Y : ℝ => Real.log (⌊Y⌋₊ : ℝ) / Real.log Y) atTop (𝓝 1) := by
      have h_eq : (fun Y : ℝ => 1 + Real.log ((⌊Y⌋₊ : ℝ) / Y) / Real.log Y) =ᶠ[atTop]
          (fun Y : ℝ => Real.log (⌊Y⌋₊ : ℝ) / Real.log Y) := by
        filter_upwards [eventually_gt_atTop (3 : ℝ)] with Y hY
        have hY_pos : 0 < Y := by linarith
        have hfl_pos : (0 : ℝ) < ⌊Y⌋₊ := by
          have := Nat.lt_floor_add_one Y
          linarith
        have hlogY : Real.log Y ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hprod : (⌊Y⌋₊ : ℝ) = Y * ((⌊Y⌋₊ : ℝ) / Y) := by field_simp
        symm
        conv_lhs => rw [hprod]
        rw [Real.log_mul hY_pos.ne' (div_pos hfl_pos hY_pos).ne', add_div, div_self hlogY]
      refine Tendsto.congr' h_eq ?_
      have hlog_rat : Tendsto (fun Y : ℝ => Real.log ((⌊Y⌋₊ : ℝ) / Y)) atTop (𝓝 0) := by
        have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
        rwa [Real.log_one] at hc
      simpa using tendsto_const_nhds.add (hlog_rat.div_atTop Real.tendsto_log_atTop)
    simpa using h_inv.inv₀ one_ne_zero
  have h_prod := (h1.mul h2).mul h3
  rw [mul_one, mul_one] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_gt_atTop (3 : ℝ)] with Y hY
  have hY_pos : 0 < Y := by linarith
  have hfl_gt1 : (1 : ℝ) < ⌊Y⌋₊ := by
    have := Nat.lt_floor_add_one Y
    linarith
  have hfl_pos : (0 : ℝ) < ⌊Y⌋₊ := zero_lt_one.trans hfl_gt1
  have hlogY : Real.log Y ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogfl : Real.log (⌊Y⌋₊ : ℝ) ≠ 0 := (Real.log_pos hfl_gt1).ne'
  field_simp

lemma pnt_interval_lower (hPNT : PNT_Hyp) {γ : ℝ} (hγ : 1 < γ) :
    ∀ᶠ Y : ℝ in atTop,
      (((Finset.Ioc ⌊Y / γ⌋₊ ⌊Y⌋₊).filter Nat.Prime).card : ℝ) ≥
        ((1 - γ⁻¹) / 2) * Y / Real.log Y := by
  have hγ_pos : 0 < γ := by linarith
  have h_top := tendsto_pi_floor_div hPNT
  have h_div_atTop : Tendsto (fun Y : ℝ => Y / γ) atTop atTop :=
    Tendsto.atTop_div_const hγ_pos (tendsto_id (α := ℝ))
  have h_bot1 := h_top.comp h_div_atTop
  have h_log_rat : Tendsto (fun Y : ℝ => Real.log Y / Real.log (Y / γ)) atTop (𝓝 1) := by
    have h_inv : Tendsto (fun Y : ℝ => Real.log (Y / γ) / Real.log Y) atTop (𝓝 1) := by
      have h_eq : (fun Y : ℝ => 1 - Real.log γ / Real.log Y) =ᶠ[atTop]
          (fun Y : ℝ => Real.log (Y / γ) / Real.log Y) := by
        filter_upwards [eventually_gt_atTop γ] with Y hY
        have hY_pos : 0 < Y := hγ_pos.trans hY
        have hlogY : Real.log Y ≠ 0 := (Real.log_pos (hγ.trans hY)).ne'
        symm
        rw [Real.log_div hY_pos.ne' hγ_pos.ne', sub_div, div_self hlogY]
      refine Tendsto.congr' h_eq ?_
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    simpa using h_inv.inv₀ one_ne_zero
  have h_bot : Tendsto (fun Y : ℝ => (piNat ⌊Y / γ⌋₊ : ℝ) / (Y / Real.log Y)) atTop (𝓝 γ⁻¹) := by
    have hp := (tendsto_const_nhds (x := γ⁻¹).mul h_bot1).mul h_log_rat
    rw [mul_one, mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [eventually_gt_atTop (3 * γ)] with Y hY
    have hY_pos : 0 < Y := by linarith
    have hYγ_gt1 : 1 < Y / γ := by
      rw [one_lt_div hγ_pos]
      linarith
    have hlogY : Real.log Y ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogYγ : Real.log (Y / γ) ≠ 0 := (Real.log_pos hYγ_gt1).ne'
    dsimp [Function.comp]
    field_simp
  have h_diff := h_top.sub h_bot
  have h_pos : 0 < 1 - γ⁻¹ := by
    rw [sub_pos, inv_lt_one₀ hγ_pos]
    exact hγ
  have h_ord := (tendsto_order.mp h_diff).1 ((1 - γ⁻¹) / 2) (by linarith)
  filter_upwards [h_ord, eventually_gt_atTop (3 * γ)] with Y hY_lo hY_gt
  have hY_pos : 0 < Y := by linarith
  have hY_gt1 : 1 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY_gt1
  have hscale : 0 < Y / Real.log Y := div_pos hY_pos hlogY
  set A := ⌊Y / γ⌋₊
  set B := ⌊Y⌋₊
  have hAB : A ≤ B := Nat.floor_le_floor (div_le_self hY_pos.le hγ.le)
  have h_ioc_eq : ((Finset.Ioc A B).filter Nat.Prime).card = piNat B - piNat A := by
    have hsub : (Finset.range (A + 1)).filter Nat.Prime ⊆
        (Finset.range (B + 1)).filter Nat.Prime := by
      apply Finset.filter_subset_filter
      intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    have hsdiff : ((Finset.range (B + 1)).filter Nat.Prime) \
        ((Finset.range (A + 1)).filter Nat.Prime) = (Finset.Ioc A B).filter Nat.Prime := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hkB, hkp⟩, hkA⟩
        refine ⟨⟨?_, by omega⟩, hkp⟩
        by_contra hle
        exact hkA ⟨by omega, hkp⟩
      · rintro ⟨⟨hkA, hkB⟩, hkp⟩
        exact ⟨⟨by omega, hkp⟩, fun ⟨h1, _⟩ => by omega⟩
    rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    rfl
  have h_card_real : (((Finset.Ioc A B).filter Nat.Prime).card : ℝ) =
      (piNat B : ℝ) - (piNat A : ℝ) := by
    rw [h_ioc_eq, Nat.cast_sub (piNat_mono hAB)]
  rw [ge_iff_le, h_card_real]
  rw [← sub_div] at hY_lo
  have hmul := (lt_div_iff₀ hscale).mp hY_lo
  linarith [show ((1 - γ⁻¹) / 2) * (Y / Real.log Y) = ((1 - γ⁻¹) / 2) * Y / Real.log Y by ring]

lemma balanced_iff_ratio {a b : ℝ} (ha0 : 0 < a) (n : ℕ) :
    Balanced a b n ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, (q : ℝ) < min b a⁻¹ * p := by
  constructor
  · rintro ⟨hsf, hbal⟩
    refine ⟨hsf, fun p hp q hq => ?_⟩
    have h1 := (hbal p hp q hq).2
    have h2 := (hbal q hq p hp).1
    rw [min_mul_of_nonneg _ _ (by positivity), lt_min_iff]
    refine ⟨h1, ?_⟩
    rw [inv_mul_eq_div, lt_div_iff₀' ha0]
    exact h2
  · rintro ⟨hsf, hrat⟩
    refine ⟨hsf, fun p hp q hq => ?_⟩
    have h1 := hrat p hp q hq
    have h2 := hrat q hq p hp
    rw [min_mul_of_nonneg _ _ (by positivity), lt_min_iff] at h1 h2
    refine ⟨?_, h1.1⟩
    have := h2.2
    rwa [inv_mul_eq_div, lt_div_iff₀' ha0] at this

lemma minFac_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) : n.minFac ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩

lemma minFac_pow_card_le {n : ℕ} (hsf : Squarefree n) :
    n.minFac ^ n.primeFactors.card ≤ n := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod' fun q hq => ?_
  exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
    (Nat.dvd_of_mem_primeFactors hq)

lemma cast_le_ratio_pow_card {c : ℝ} {n : ℕ} (hsf : Squarefree n)
    (hrat : ∀ q ∈ n.primeFactors, (q : ℝ) < c * n.minFac) :
    (n : ℝ) ≤ (c * n.minFac) ^ n.primeFactors.card := by
  have hprod : (n : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    push_cast
    rfl
  rw [hprod, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun q _ => Nat.cast_nonneg q) fun q hq => (hrat q hq).le

lemma card_balanced_fixed_minFac_card {a b : ℝ} (ha0 : 0 < a) (X p₁ r : ℕ) :
    (((Finset.Icc 2 X).filter (fun n =>
      Balanced a b n ∧ n.primeFactors.card = r ∧ n.minFac = p₁)).card) ≤
      (((Finset.Ioc p₁ ⌊min b a⁻¹ * p₁⌋₊).filter Nat.Prime).card) ^ (r - 1) := by
  set c := min b a⁻¹
  set Pset := (Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime
  set S := (Finset.Icc 2 X).filter (fun n =>
    Balanced a b n ∧ n.primeFactors.card = r ∧ n.minFac = p₁)
  have hinj : ∀ n ∈ S, n.primeFactors.erase p₁ ∈ Pset.powersetCard (r - 1) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, S] at hn
    rcases hn with ⟨⟨hn2, _⟩, hbal, hcard, hmin⟩
    have hbal' := (balanced_iff_ratio ha0 n).mp hbal
    have hp1_mem : p₁ ∈ n.primeFactors := hmin ▸ minFac_mem_primeFactors hn2
    rw [Finset.mem_powersetCard]
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [Finset.mem_erase] at hq
      rcases hq with ⟨hq_ne, hq_mem⟩
      have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd := Nat.dvd_of_mem_primeFactors hq_mem
      have hp1_le : p₁ ≤ q := hmin ▸ Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd
      have hp1_lt : p₁ < q := lt_of_le_of_ne hp1_le hq_ne.symm
      have hq_lt_cp1 : (q : ℝ) < c * p₁ := hbal'.2 p₁ hp1_mem q hq_mem
      have hq_le_fl : q ≤ ⌊c * p₁⌋₊ := Nat.le_floor hq_lt_cp1.le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp1_lt, hq_le_fl⟩, hq_prime⟩
    · exact (Finset.card_erase_of_mem hp1_mem).trans (by rw [hcard])
  have hmap_inj : Set.InjOn (fun n : ℕ => n.primeFactors.erase p₁) S := by
    intro m hm n hn h_eq
    dsimp at h_eq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, S] at hm hn
    have hm1 : p₁ ∈ m.primeFactors := hm.2.2.2 ▸ minFac_mem_primeFactors hm.1.1
    have hn1 : p₁ ∈ n.primeFactors := hn.2.2.2 ▸ minFac_mem_primeFactors hn.1.1
    have hpf : m.primeFactors = n.primeFactors := by
      rw [← Finset.insert_erase hm1, h_eq, Finset.insert_erase hn1]
    rw [← Nat.prod_primeFactors_of_squarefree hm.2.1.1,
        ← Nat.prod_primeFactors_of_squarefree hn.2.1.1, hpf]
  calc S.card ≤ (Pset.powersetCard (r - 1)).card :=
        Finset.card_le_card_of_injOn _ hinj hmap_inj
    _ = Pset.card.choose (r - 1) := Finset.card_powersetCard _ _
    _ ≤ Pset.card ^ (r - 1) := choose_le_pow_nat _ _

lemma harmonic_sum_le_log (X : ℕ) (hX : 1 ≤ X) :
    (∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / k) ≤ 1 + Real.log X := by
  induction X with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have h_prev := ih hm_pos
      have h_step : (1 : ℝ) / (m + 1 : ℕ) ≤ Real.log (m + 1 : ℕ) - Real.log m := by
        have hm_rpos : (0 : ℝ) < m := by positivity
        have hm1_rpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have h_eq : Real.log (m + 1 : ℕ) - Real.log m = -Real.log ((m : ℝ) / (m + 1 : ℕ)) := by
          rw [Real.log_div hm_rpos.ne' hm1_rpos.ne']
          ring
        rw [h_eq]
        have hlog_le := Real.log_le_sub_one_of_pos (div_pos hm_rpos hm1_rpos)
        have h_simp : 1 - (m : ℝ) / (m + 1 : ℕ) = (1 : ℝ) / (m + 1 : ℕ) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

-- Asymptotic helper: X^(3/4) ≤ X / (log X)^R eventually
lemma rpow_three_fourths_le_scale (R : ℕ) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) / Real.log X ^ R := by
  have h0 : Tendsto (fun x : ℝ => Real.log x ^ R / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (R : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
  have h_nat : Tendsto (fun X : ℕ => Real.log X ^ R / (X : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    h0.comp tendsto_natCast_atTop_atTop
  have h_ev := (tendsto_order.mp h_nat).2 1 zero_lt_one
  filter_upwards [h_ev, eventually_ge_atTop 3] with X hlt hX3
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlog_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hrpow14 : 0 < (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX_pos _
  have h1 : Real.log X ^ R ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
    le_of_lt ((div_lt_one hrpow14).mp hlt)
  rw [le_div_iff₀ (pow_pos hlog_pos R)]
  calc (X : ℝ) ^ (3 / 4 : ℝ) * Real.log X ^ R
      ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by gcongr
    _ = (X : ℝ) ^ ((3 / 4 : ℝ) + (1 / 4 : ℝ)) := (Real.rpow_add hX_pos _ _).symm
    _ = (X : ℝ) := by norm_num

-- Asymptotic helper for S4: (2 * log X + 2) * exp(0.1 * sqrt(log X)) * (1/2)^(⌈3 * sqrt(log X)⌉₊) ≤ 1 / (log X)^R
lemma subexp_tail_le_inv_log_pow (R : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      (2 * Real.log X + 2) * Real.exp (0.1 * Real.sqrt (Real.log X)) *
        ((1 / 2 : ℝ) ^ ⌈3 * Real.sqrt (Real.log X)⌉₊) ≤ 1 / Real.log X ^ R := by
  have h_lim : Tendsto (fun t : ℝ => (2 * t ^ 2 + 2) * t ^ (2 * R) * Real.exp (-t))
      atTop (𝓝 0) := by
    have hexp1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * R + 2)
    have hexp2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * R)
    have hcomb := (tendsto_const_nhds (x := (2 : ℝ)).mul hexp1).add
      (tendsto_const_nhds (x := (2 : ℝ)).mul hexp2)
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    ring
  have h_sqrt_atTop : Tendsto (fun X : ℕ => Real.sqrt (Real.log X)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_ev := (tendsto_order.mp (h_lim.comp h_sqrt_atTop)).2 1 zero_lt_one
  filter_upwards [h_ev, eventually_ge_atTop 16] with X hlt hX16
  dsimp [Function.comp] at hlt
  set t := Real.sqrt (Real.log X)
  have hlog_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hlog_pos
  have ht_sq : t ^ 2 = Real.log X := Real.sq_sqrt hlog_pos.le
  have ht_pow : t ^ (2 * R) = Real.log X ^ R := by
    rw [pow_mul, ht_sq]
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have h_half_pow : ((1 / 2 : ℝ) ^ ⌈3 * t⌉₊) ≤ Real.exp (-2 * t) := by
    have h1 : ((1 / 2 : ℝ) ^ ⌈3 * t⌉₊) = Real.exp (-(⌈3 * t⌉₊ : ℝ) * Real.log 2) := by
      have hbase : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hbase, ← Real.exp_nat_mul]
      ring_nf
    rw [h1]
    apply Real.exp_le_exp.mpr
    have hceil : 3 * t ≤ (⌈3 * t⌉₊ : ℝ) := Nat.le_ceil _
    nlinarith
  have hexp_prod : Real.exp (0.1 * t) * ((1 / 2 : ℝ) ^ ⌈3 * t⌉₊) ≤ Real.exp (-t) := by
    calc Real.exp (0.1 * t) * ((1 / 2 : ℝ) ^ ⌈3 * t⌉₊)
        ≤ Real.exp (0.1 * t) * Real.exp (-2 * t) := by gcongr
      _ = Real.exp (-1.9 * t) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  rw [le_div_iff₀ (pow_pos hlog_pos R)]
  calc (2 * Real.log X + 2) * Real.exp (0.1 * t) * ((1 / 2 : ℝ) ^ ⌈3 * t⌉₊) * Real.log X ^ R
      = (2 * t ^ 2 + 2) * t ^ (2 * R) * (Real.exp (0.1 * t) * ((1 / 2 : ℝ) ^ ⌈3 * t⌉₊)) := by
        rw [ht_sq, ht_pow]; ring
    _ ≤ (2 * t ^ 2 + 2) * t ^ (2 * R) * Real.exp (-t) := by gcongr
    _ ≤ 1 := hlt.le


lemma count_eq_card_filter (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    count P X = (((Finset.Icc 1 X).filter P).card : ℝ) := by
  unfold count
  congr 2
  exact Finset.filter_congr_decidable (Finset.Icc 1 X) P _

lemma one_le_scale_eventually (R : ℕ) :
    ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ (X : ℝ) / Real.log X ^ R := by
  have h0 : Tendsto (fun x : ℝ => Real.log x ^ R / x ^ (1 : ℝ)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (R : ℝ) zero_lt_one).tendsto_div_nhds_zero
  have h_nat := h0.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_order.mp h_nat).2 1 zero_lt_one, eventually_ge_atTop 3] with X hlt hX3
  dsimp [Function.comp] at hlt
  rw [Real.rpow_one] at hlt
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlog_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have h1 : Real.log X ^ R ≤ (X : ℝ) := le_of_lt ((div_lt_one hX_pos).mp hlt)
  exact (one_le_div (pow_pos hlog_pos R)).mpr h1

noncomputable def balSet (a b : ℝ) (R X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => Balanced a b n ∧ R ≤ n.primeFactors.card)

lemma mem_balSet_two_and_rmax {a b : ℝ} {R X n : ℕ} (hR2 : 2 ≤ R) (hn : n ∈ balSet a b R X) :
    2 ≤ n ∧ n.primeFactors.card ≤ ⌊Real.log X / Real.log 2⌋₊ := by
  rw [balSet, Finset.mem_filter, Finset.mem_Icc] at hn
  rcases hn with ⟨⟨hn1, hnX⟩, hbal, hR_le⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt2
    have hn_eq1 : n = 1 := by omega
    subst hn_eq1
    simp at hR_le
    omega
  have h2pow : 2 ^ n.primeFactors.card ≤ X := by
    calc 2 ^ n.primeFactors.card
        ≤ n.minFac ^ n.primeFactors.card :=
          Nat.pow_le_pow_left (Nat.minFac_prime (by omega)).two_le _
      _ ≤ n := minFac_pow_card_le hbal.1
      _ ≤ X := hnX
  have h2pow_r : ((2 : ℝ) ^ n.primeFactors.card) ≤ (X : ℝ) := by exact_mod_cast h2pow
  have hlog_le : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log X := by
    have := Real.log_le_log (by positivity) h2pow_r
    rwa [Real.log_pow] at this
  have hcard_le_div : (n.primeFactors.card : ℝ) ≤ Real.log X / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog_le
  exact ⟨hn2, Nat.le_floor hcard_le_div⟩

lemma bound_S1 {a b : ℝ} (ha0 : 0 < a) {R X P₂ : ℕ} (hR2 : 2 ≤ R)
    (h1_scale : (1 : ℝ) ≤ (X : ℝ) / Real.log X ^ R) :
    (((balSet a b R X).filter (fun n => n.minFac < P₂)).card : ℝ) ≤
      ((2 ^ (⌊min b a⁻¹ * P₂⌋₊ + 1) : ℕ) : ℝ) * ((X : ℝ) / Real.log X ^ R) := by
  set c := min b a⁻¹
  set S₁ := (balSet a b R X).filter (fun n => n.minFac < P₂)
  have hinj : ∀ n ∈ S₁, n.primeFactors ∈ (Finset.range (⌊c * P₂⌋₊ + 1)).powerset := by
    intro n hn
    have hn_f : n ∈ balSet a b R X ∧ n.minFac < P₂ := Finset.mem_filter.mp hn
    have hn2 := (mem_balSet_two_and_rmax hR2 hn_f.1).1
    have hbal : Balanced a b n := (Finset.mem_filter.mp hn_f.1).2.1
    have hbal' := (balanced_iff_ratio ha0 n).mp hbal
    have hp1_mem := minFac_mem_primeFactors hn2
    rw [Finset.mem_powerset]
    intro q hq
    have hq_lt : (q : ℝ) < c * n.minFac := hbal'.2 n.minFac hp1_mem q hq
    have hc_nonneg : 0 ≤ c := by
      have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hp_pos : (0 : ℝ) < n.minFac := by exact_mod_cast (Nat.minFac_prime (by omega)).pos
      nlinarith
    have hq_lt2 : (q : ℝ) < c * P₂ := by
      have hm_lt : (n.minFac : ℝ) < P₂ := by exact_mod_cast hn_f.2
      nlinarith
    rw [Finset.mem_range]
    have hle : q ≤ ⌊c * P₂⌋₊ := Nat.le_floor hq_lt2.le
    omega
  have hmap_inj : Set.InjOn (fun n : ℕ => n.primeFactors) S₁ := by
    intro m hm n hn h_eq
    dsimp at h_eq
    have hm_b := (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1
    have hn_b := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).1
    have hsf_m := (Finset.mem_filter.mp hm_b).2.1.1
    have hsf_n := (Finset.mem_filter.mp hn_b).2.1.1
    rw [← Nat.prod_primeFactors_of_squarefree hsf_m,
        ← Nat.prod_primeFactors_of_squarefree hsf_n, h_eq]
  have hc_nat : S₁.card ≤ 2 ^ (⌊c * P₂⌋₊ + 1) := by
    calc S₁.card ≤ ((Finset.range (⌊c * P₂⌋₊ + 1)).powerset).card :=
          Finset.card_le_card_of_injOn _ hinj hmap_inj
      _ = 2 ^ (⌊c * P₂⌋₊ + 1) := by simp
  have hc_r : (S₁.card : ℝ) ≤ ((2 ^ (⌊c * P₂⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hc_nat
  calc (S₁.card : ℝ) ≤ ((2 ^ (⌊c * P₂⌋₊ + 1) : ℕ) : ℝ) * 1 := by linarith
    _ ≤ ((2 ^ (⌊c * P₂⌋₊ + 1) : ℕ) : ℝ) * ((X : ℝ) / Real.log X ^ R) :=
        mul_le_mul_of_nonneg_left h1_scale (by positivity)

lemma bound_S3 {a b : ℝ} (ha0 : 0 < a) (hc1 : 1 < min b a⁻¹)
    {N₀ P₂ R X : ℕ} (hN₀3 : 3 ≤ N₀) (hP₂_N₀ : N₀ ≤ P₂) (hR2 : 2 ≤ R)
    (hX100 : 100 ≤ X) (hlogX_ge16 : (16 : ℝ) ≤ Real.log X)
    (hrpow14_big : max (P₂ : ℝ) 16 ≤ (X : ℝ) ^ (1 / 14 : ℝ))
    (hpi_up : ∀ N : ℕ, N₀ ≤ N → (piNat N : ℝ) ≤ 2 * (N : ℝ) / Real.log N)
    (hM_bound : ∀ p₁ : ℕ, P₂ ≤ p₁ →
      (((Finset.Ioc p₁ ⌊min b a⁻¹ * p₁⌋₊).filter Nat.Prime).card : ℝ) ≤
        2 * min b a⁻¹ * p₁ / Real.log p₁ ∧
      2 * min b a⁻¹ / Real.log p₁ ≤ 1 / 2 ∧
      min b a⁻¹ * p₁ ≤ (p₁ : ℝ) ^ 2) :
    (((balSet a b R X).filter (fun n =>
      P₂ ≤ n.minFac ∧ ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ < n ∧ n.primeFactors.card ≤ 14)).card : ℝ) ≤
      840 * (224 * min b a⁻¹ / 3) ^ 13 * ((X : ℝ) / Real.log X ^ R) := by
  set c := min b a⁻¹
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlogX_pos : 0 < Real.log X := by linarith
  set S₃ := (balSet a b R X).filter (fun n =>
    P₂ ≤ n.minFac ∧ ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ < n ∧ n.primeFactors.card ≤ 14)
  have hsub3 : S₃ ⊆ (Finset.Icc R 14).biUnion (fun r =>
      ((Finset.Icc P₂ ⌊(X : ℝ) ^ (1 / (r : ℝ))⌋₊).filter Nat.Prime).biUnion (fun p₁ =>
        S₃.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁))) := by
    intro n hn
    have hn_f := Finset.mem_filter.mp hn
    have hn_b := Finset.mem_filter.mp hn_f.1
    have hn_icc := Finset.mem_Icc.mp hn_b.1
    have hn2 := (mem_balSet_two_and_rmax hR2 hn_f.1).1
    rw [Finset.mem_biUnion]
    refine ⟨n.primeFactors.card, Finset.mem_Icc.mpr ⟨hn_b.2.2, hn_f.2.2.2⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨n.minFac, ?_, Finset.mem_filter.mpr ⟨hn, rfl, rfl⟩⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hn_f.2.1, ?_⟩, Nat.minFac_prime (by omega)⟩
    have hpow_le : (n.minFac : ℝ) ^ (n.primeFactors.card : ℝ) ≤ (X : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (minFac_pow_card_le hn_b.2.1.1).trans hn_icc.2
    have hr_pos : (0 : ℝ) < n.primeFactors.card := by
      have := hn_b.2.2; exact_mod_cast (show 0 < n.primeFactors.card by omega)
    have hp_rpow : (n.minFac : ℝ) ≤ (X : ℝ) ^ (1 / (n.primeFactors.card : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hpow_le (div_nonneg zero_le_one hr_pos.le)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one] at h1
    exact Nat.le_floor hp_rpow
  have hcard3_nat : S₃.card ≤ ∑ r ∈ Finset.Icc R 14,
      ∑ p₁ ∈ (Finset.Icc P₂ ⌊(X : ℝ) ^ (1 / (r : ℝ))⌋₊).filter Nat.Prime,
        (S₃.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card := by
    calc S₃.card
        ≤ ((Finset.Icc R 14).biUnion _).card := Finset.card_le_card hsub3
      _ ≤ ∑ r ∈ Finset.Icc R 14, _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  have hcard3_r : (S₃.card : ℝ) ≤ ∑ r ∈ Finset.Icc R 14,
      ∑ p₁ ∈ (Finset.Icc P₂ ⌊(X : ℝ) ^ (1 / (r : ℝ))⌋₊).filter Nat.Prime,
        ((S₃.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ) := by
    exact_mod_cast hcard3_nat
  have hr_term : ∀ r ∈ Finset.Icc R 14,
      (∑ p₁ ∈ (Finset.Icc P₂ ⌊(X : ℝ) ^ (1 / (r : ℝ))⌋₊).filter Nat.Prime,
        ((S₃.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ)) ≤
        56 * (224 * c / 3) ^ 13 * ((X : ℝ) / Real.log X ^ R) := by
    intro r hr_mem
    rw [Finset.mem_Icc] at hr_mem
    rcases hr_mem with ⟨hr_ge_R, hr_le14⟩
    have hr_ge2 : 2 ≤ r := hR2.trans hr_ge_R
    have hr_pos : (0 : ℝ) < r := by positivity
    set Y_r := (X : ℝ) ^ (1 / (r : ℝ))
    have hYr_ge : max (P₂ : ℝ) 16 ≤ Y_r := by
      calc max (P₂ : ℝ) 16 ≤ (X : ℝ) ^ (1 / 14 : ℝ) := hrpow14_big
        _ ≤ Y_r := by
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega))
            exact one_div_le_one_div_of_le hr_pos (by exact_mod_cast hr_le14)
    have hYr_ge16 : (16 : ℝ) ≤ Y_r := (le_max_right _ _).trans hYr_ge
    have hYr_geP2 : (P₂ : ℝ) ≤ Y_r := (le_max_left _ _).trans hYr_ge
    have hfl_Yr_N0 : N₀ ≤ ⌊Y_r⌋₊ := hP₂_N₀.trans (Nat.le_floor hYr_geP2)
    have hp1_fiber : ∀ p₁ ∈ (Finset.Icc P₂ ⌊Y_r⌋₊).filter Nat.Prime,
        ((S₃.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ) ≤
          (224 * c / 3) ^ (r - 1) * Y_r ^ (r - 1) / Real.log X ^ (r - 1) := by
      intro p₁ hp₁_mem
      rcases Finset.eq_empty_or_nonempty
        (S₃.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)) with hemp | ⟨n₀, hn₀⟩
      · rw [hemp]; simp; positivity
      · have hp₁_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁_mem).1
        have hn₀_fib := Finset.mem_filter.mp hn₀
        have hn₀_S3 := Finset.mem_filter.mp hn₀_fib.1
        have hn₀_bal := Finset.mem_filter.mp hn₀_S3.1
        have hn02 := (mem_balSet_two_and_rmax hR2 hn₀_S3.1).1
        have hsub_fib : S₃.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁) ⊆
            (Finset.Icc 2 X).filter (fun n => Balanced a b n ∧ n.primeFactors.card = r ∧ n.minFac = p₁) := by
          intro n hn
          have hnf := Finset.mem_filter.mp hn
          have hns3 := Finset.mem_filter.mp hnf.1
          have hnb := Finset.mem_filter.mp hns3.1
          have hnicc := Finset.mem_Icc.mp hnb.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(mem_balSet_two_and_rmax hR2 hns3.1).1, hnicc.2⟩,
            hnb.2.1, hnf.2.1, hnf.2.2⟩
        have hfib_le_M : ((S₃.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ) ≤
            (((Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime).card : ℝ) ^ (r - 1) := by
          exact_mod_cast (Finset.card_le_card hsub_fib).trans (card_balanced_fixed_minFac_card ha0 X p₁ r)
        obtain ⟨hM1, _, hM3⟩ := hM_bound p₁ hp₁_icc.1
        have hn0_gt_rpow : (X : ℝ) ^ (3 / 4 : ℝ) < (n₀ : ℝ) :=
          (Nat.lt_floor_add_one ((X : ℝ) ^ (3 / 4 : ℝ))).trans_le (by exact_mod_cast hn₀_S3.2.2.1)
        have hbal0' := (balanced_iff_ratio ha0 n₀).mp hn₀_bal.2.1
        have hn0_le_p1 : (n₀ : ℝ) ≤ (p₁ : ℝ) ^ 28 := by
          have h1 := cast_le_ratio_pow_card hn₀_bal.2.1.1
            (fun q hq => hbal0'.2 n₀.minFac (minFac_mem_primeFactors hn02) q hq)
          rw [hn₀_fib.2.2, hn₀_fib.2.1] at h1
          have hp1_ge1 : (1 : ℝ) ≤ p₁ := by
            have : 3 ≤ p₁ := hN₀3.trans (hP₂_N₀.trans hp₁_icc.1)
            exact_mod_cast (by omega : 1 ≤ p₁)
          calc (n₀ : ℝ) ≤ (c * p₁) ^ r := h1
            _ ≤ ((p₁ : ℝ) ^ 2) ^ r := pow_le_pow_left₀ (by positivity) hM3 r
            _ = (p₁ : ℝ) ^ (2 * r) := (pow_mul _ 2 r).symm
            _ ≤ (p₁ : ℝ) ^ 28 := pow_le_pow_right₀ hp1_ge1 (by omega)
        have hlog_p1_lo : 3 / 112 * Real.log X ≤ Real.log p₁ := by
          have hlt := hn0_gt_rpow.trans_le hn0_le_p1
          have hlog_lt := Real.log_lt_log (by positivity) hlt
          rw [Real.log_rpow hX_pos, Real.log_pow] at hlog_lt
          linarith
        have hp1_le_Yr : (p₁ : ℝ) ≤ Y_r :=
          (by exact_mod_cast hp₁_icc.2 : (p₁ : ℝ) ≤ ⌊Y_r⌋₊).trans (Nat.floor_le (by positivity))
        have hbase_le : 2 * c * p₁ / Real.log p₁ ≤ (224 * c / 3) * Y_r / Real.log X := by
          have h1 : 2 * c * p₁ / Real.log p₁ ≤ 2 * c * Y_r / (3 / 112 * Real.log X) :=
            div_le_div₀ (by positivity) (by nlinarith) (by positivity) hlog_p1_lo
          calc 2 * c * p₁ / Real.log p₁
              ≤ 2 * c * Y_r / (3 / 112 * Real.log X) := h1
            _ = (224 * c / 3) * Y_r / Real.log X := by ring
        calc ((S₃.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ)
            ≤ (2 * c * p₁ / Real.log p₁) ^ (r - 1) :=
              hfib_le_M.trans (pow_le_pow_left₀ (by positivity) hM1 (r - 1))
          _ ≤ ((224 * c / 3) * Y_r / Real.log X) ^ (r - 1) :=
              pow_le_pow_left₀ (by positivity) hbase_le (r - 1)
          _ = (224 * c / 3) ^ (r - 1) * Y_r ^ (r - 1) / Real.log X ^ (r - 1) := by
              rw [div_pow, mul_pow]
    have h_p1_cnt : (((Finset.Icc P₂ ⌊Y_r⌋₊).filter Nat.Prime).card : ℝ) ≤
        4 * r * Y_r / Real.log X := by
      have hsub_p : (Finset.Icc P₂ ⌊Y_r⌋₊).filter Nat.Prime ⊆
          (Finset.range (⌊Y_r⌋₊ + 1)).filter Nat.Prime := by
        apply Finset.filter_subset_filter
        intro q hq
        rw [Finset.mem_Icc] at hq
        rw [Finset.mem_range]
        omega
      have hc_le : (((Finset.Icc P₂ ⌊Y_r⌋₊).filter Nat.Prime).card : ℝ) ≤ (piNat ⌊Y_r⌋₊ : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_p
      have hpi_yr := hpi_up ⌊Y_r⌋₊ hfl_Yr_N0
      have hfl_ge_sqrt : Y_r ^ (1 / 2 : ℝ) ≤ (⌊Y_r⌋₊ : ℝ) := by
        have h1 : Y_r - 1 < (⌊Y_r⌋₊ : ℝ) := by
          have := Nat.lt_floor_add_one Y_r; linarith
        have hsq : Y_r ^ (1 / 2 : ℝ) ≤ Y_r / 2 := by
          rw [← Real.sqrt_eq_rpow]
          have h_sq_eq : Real.sqrt Y_r * Real.sqrt Y_r = Y_r := Real.mul_self_sqrt (by positivity)
          have hsqrt_ge4 : 4 ≤ Real.sqrt Y_r := by
            rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
            exact Real.sqrt_le_sqrt hYr_ge16
          nlinarith
        linarith
      have hlog_fl_lo : (1 / (2 * (r : ℝ))) * Real.log X ≤ Real.log ⌊Y_r⌋₊ := by
        have h1 := Real.log_le_log (by positivity) hfl_ge_sqrt
        rw [Real.log_rpow (by positivity), Real.log_rpow hX_pos] at h1
        linarith [show (1 / 2 : ℝ) * (1 / (r : ℝ) * Real.log X) = 1 / (2 * (r : ℝ)) * Real.log X by ring]
      calc (((Finset.Icc P₂ ⌊Y_r⌋₊).filter Nat.Prime).card : ℝ)
          ≤ 2 * (⌊Y_r⌋₊ : ℝ) / Real.log ⌊Y_r⌋₊ := hc_le.trans hpi_yr
        _ ≤ 2 * Y_r / ((1 / (2 * (r : ℝ))) * Real.log X) :=
            div_le_div₀ (by positivity) (by linarith [Nat.floor_le (by positivity : 0 ≤ Y_r)])
              (by positivity) hlog_fl_lo
        _ = 4 * r * Y_r / Real.log X := by field_simp; ring
    have hYr_pow : Y_r * Y_r ^ (r - 1) = (X : ℝ) := by
      have h1 : Y_r * Y_r ^ (r - 1) = Y_r ^ r := by
        rw [← pow_succ']
        congr 1; omega
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le,
        one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    calc (∑ p₁ ∈ (Finset.Icc P₂ ⌊Y_r⌋₊).filter Nat.Prime,
            ((S₃.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ))
        ≤ ∑ _p₁ ∈ (Finset.Icc P₂ ⌊Y_r⌋₊).filter Nat.Prime,
            ((224 * c / 3) ^ (r - 1) * Y_r ^ (r - 1) / Real.log X ^ (r - 1)) :=
          Finset.sum_le_sum hp1_fiber
      _ = (((Finset.Icc P₂ ⌊Y_r⌋₊).filter Nat.Prime).card : ℝ) *
            ((224 * c / 3) ^ (r - 1) * Y_r ^ (r - 1) / Real.log X ^ (r - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * r * Y_r / Real.log X) *
            ((224 * c / 3) ^ (r - 1) * Y_r ^ (r - 1) / Real.log X ^ (r - 1)) := by gcongr
      _ = 4 * r * (224 * c / 3) ^ (r - 1) * (Y_r * Y_r ^ (r - 1)) /
            (Real.log X * Real.log X ^ (r - 1)) := by ring
      _ = 4 * r * (224 * c / 3) ^ (r - 1) * (X : ℝ) / Real.log X ^ r := by
          rw [hYr_pow, ← pow_succ']
          have hr_succ : r - 1 + 1 = r := by omega
          rw [hr_succ]
      _ ≤ 56 * (224 * c / 3) ^ 13 * ((X : ℝ) / Real.log X ^ R) := by
          have hr_cast : 4 * (r : ℝ) ≤ 56 := by
            have : (r : ℝ) ≤ 14 := by exact_mod_cast hr_le14
            linarith
          have hpow_c : (224 * c / 3) ^ (r - 1) ≤ (224 * c / 3) ^ 13 :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have hpow_log : Real.log X ^ R ≤ Real.log X ^ r :=
            pow_le_pow_right₀ (by linarith) hr_ge_R
          calc 4 * (r : ℝ) * (224 * c / 3) ^ (r - 1) * (X : ℝ) / Real.log X ^ r
              ≤ 56 * (224 * c / 3) ^ 13 * (X : ℝ) / Real.log X ^ R := by
                refine div_le_div₀ (by positivity) ?_ (pow_pos hlogX_pos R) hpow_log
                have : 4 * (r : ℝ) * (224 * c / 3) ^ (r - 1) ≤ 56 * (224 * c / 3) ^ 13 :=
                  mul_le_mul hr_cast hpow_c (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_right this hX_pos.le
            _ = 56 * (224 * c / 3) ^ 13 * ((X : ℝ) / Real.log X ^ R) := by ring
  calc (S₃.card : ℝ)
      ≤ ∑ _r ∈ Finset.Icc R 14, (56 * (224 * c / 3) ^ 13 * ((X : ℝ) / Real.log X ^ R)) :=
        hcard3_r.trans (Finset.sum_le_sum hr_term)
    _ = ((Finset.Icc R 14).card : ℝ) * (56 * (224 * c / 3) ^ 13 * ((X : ℝ) / Real.log X ^ R)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 15 * (56 * (224 * c / 3) ^ 13 * ((X : ℝ) / Real.log X ^ R)) := by
        have hc_icc : (Finset.Icc R 14).card ≤ 15 := by simp
        have hc_icc_r : ((Finset.Icc R 14).card : ℝ) ≤ 15 := by exact_mod_cast hc_icc
        exact mul_le_mul_of_nonneg_right hc_icc_r (by positivity)
    _ = 840 * (224 * c / 3) ^ 13 * ((X : ℝ) / Real.log X ^ R) := by ring

lemma bound_S4 {a b : ℝ} (ha0 : 0 < a) (hc1 : 1 < min b a⁻¹)
    {N₀ P₂ R X : ℕ} (hN₀3 : 3 ≤ N₀) (hP₂_N₀ : N₀ ≤ P₂) (hR2 : 2 ≤ R)
    (hX100 : 100 ≤ X) (hlogX_ge16 : (16 : ℝ) ≤ Real.log X)
    (h_s4_scale : (2 * Real.log X + 2) * Real.exp (0.1 * Real.sqrt (Real.log X)) *
      ((1 / 2 : ℝ) ^ ⌈3 * Real.sqrt (Real.log X)⌉₊) ≤ 1 / Real.log X ^ R)
    (hM_bound : ∀ p₁ : ℕ, P₂ ≤ p₁ →
      (((Finset.Ioc p₁ ⌊min b a⁻¹ * p₁⌋₊).filter Nat.Prime).card : ℝ) ≤
        2 * min b a⁻¹ * p₁ / Real.log p₁ ∧
      2 * min b a⁻¹ / Real.log p₁ ≤ 1 / 2 ∧
      min b a⁻¹ * p₁ ≤ (p₁ : ℝ) ^ 2) :
    (((balSet a b R X).filter (fun n =>
      P₂ ≤ n.minFac ∧ ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ < n ∧ 15 ≤ n.primeFactors.card ∧
        n.minFac ≤ ⌊Real.exp (0.1 * Real.sqrt (Real.log X))⌋₊)).card : ℝ) ≤
      (X : ℝ) / Real.log X ^ R := by
  set c := min b a⁻¹
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlogX_pos : 0 < Real.log X := by linarith
  set rmax := ⌊Real.log X / Real.log 2⌋₊
  have hrmax_bound : (rmax : ℝ) ≤ 2 * Real.log X := by
    have hfl : (rmax : ℝ) ≤ Real.log X / Real.log 2 := Nat.floor_le (by positivity)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log X / Real.log 2 ≤ 2 * Real.log X := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  set P4_hi := ⌊Real.exp (0.1 * Real.sqrt (Real.log X))⌋₊
  set S₄ := (balSet a b R X).filter (fun n =>
    P₂ ≤ n.minFac ∧ ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ < n ∧ 15 ≤ n.primeFactors.card ∧
      n.minFac ≤ P4_hi)
  have hsub4 : S₄ ⊆ (Finset.Icc 15 rmax).biUnion (fun r =>
      (Finset.Icc P₂ P4_hi).biUnion (fun p₁ =>
        S₄.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁))) := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hrm := (mem_balSet_two_and_rmax hR2 hnf.1).2
    rw [Finset.mem_biUnion]
    refine ⟨n.primeFactors.card, Finset.mem_Icc.mpr ⟨hnf.2.2.2.1, hrm⟩, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨n.minFac, Finset.mem_Icc.mpr ⟨hnf.2.1, hnf.2.2.2.2⟩, Finset.mem_filter.mpr ⟨hn, rfl, rfl⟩⟩
  have hcard4_nat : S₄.card ≤ ∑ r ∈ Finset.Icc 15 rmax,
      ∑ p₁ ∈ Finset.Icc P₂ P4_hi,
        (S₄.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card := by
    calc S₄.card ≤ ((Finset.Icc 15 rmax).biUnion _).card := Finset.card_le_card hsub4
      _ ≤ ∑ r ∈ Finset.Icc 15 rmax, _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  have hcard4_r : (S₄.card : ℝ) ≤ ∑ r ∈ Finset.Icc 15 rmax,
      ∑ p₁ ∈ Finset.Icc P₂ P4_hi,
        ((S₄.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ) := by
    exact_mod_cast hcard4_nat
  set t := Real.sqrt (Real.log X)
  have hfib4 : ∀ r ∈ Finset.Icc 15 rmax, ∀ p₁ ∈ Finset.Icc P₂ P4_hi,
      ((S₄.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ) ≤
        ((1 / 2 : ℝ) ^ ⌈3 * t⌉₊) * (X : ℝ) := by
    intro r hr_m p₁ hp₁_m
    rcases Finset.eq_empty_or_nonempty
      (S₄.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)) with hemp | ⟨n₀, hn₀⟩
    · rw [hemp]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have hp₁_icc := Finset.mem_Icc.mp hp₁_m
      have hr_icc := Finset.mem_Icc.mp hr_m
      have hn₀_fib := Finset.mem_filter.mp hn₀
      have hn₀_S4 := Finset.mem_filter.mp hn₀_fib.1
      have hn₀_bal := Finset.mem_filter.mp hn₀_S4.1
      have hn₀_icc := Finset.mem_Icc.mp hn₀_bal.1
      have hn02 := (mem_balSet_two_and_rmax hR2 hn₀_S4.1).1
      have hsub_fib : S₄.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁) ⊆
          (Finset.Icc 2 X).filter (fun n => Balanced a b n ∧ n.primeFactors.card = r ∧ n.minFac = p₁) := by
        intro n hn
        have hnf := Finset.mem_filter.mp hn
        have hns4 := Finset.mem_filter.mp hnf.1
        have hnb := Finset.mem_filter.mp hns4.1
        have hnicc := Finset.mem_Icc.mp hnb.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(mem_balSet_two_and_rmax hR2 hns4.1).1, hnicc.2⟩,
          hnb.2.1, hnf.2.1, hnf.2.2⟩
      have hfib_le : ((S₄.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ) ≤
          (((Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime).card : ℝ) ^ (r - 1) := by
        exact_mod_cast (Finset.card_le_card hsub_fib).trans (card_balanced_fixed_minFac_card ha0 X p₁ r)
      obtain ⟨hM1, hM2, hM3⟩ := hM_bound p₁ hp₁_icc.1
      have hn0_gt_rpow : (X : ℝ) ^ (3 / 4 : ℝ) < (n₀ : ℝ) :=
        (Nat.lt_floor_add_one ((X : ℝ) ^ (3 / 4 : ℝ))).trans_le (by exact_mod_cast hn₀_S4.2.2.1)
      have hbal0' := (balanced_iff_ratio ha0 n₀).mp hn₀_bal.2.1
      have hn0_le_p1 : (n₀ : ℝ) ≤ (p₁ : ℝ) ^ (2 * r) := by
        have h1 := cast_le_ratio_pow_card hn₀_bal.2.1.1
          (fun q hq => hbal0'.2 n₀.minFac (minFac_mem_primeFactors hn02) q hq)
        rw [hn₀_fib.2.2, hn₀_fib.2.1] at h1
        calc (n₀ : ℝ) ≤ (c * p₁) ^ r := h1
          _ ≤ ((p₁ : ℝ) ^ 2) ^ r := pow_le_pow_left₀ (by positivity) hM3 r
          _ = (p₁ : ℝ) ^ (2 * r) := (pow_mul _ 2 r).symm
      have hlog_p1_hi : Real.log p₁ ≤ 0.1 * t := by
        have hp_r : (p₁ : ℝ) ≤ Real.exp (0.1 * t) :=
          (by exact_mod_cast hp₁_icc.2 : (p₁ : ℝ) ≤ P4_hi).trans (Nat.floor_le (Real.exp_pos _).le)
        have hp_pos : (0 : ℝ) < p₁ := by
          have : 3 ≤ p₁ := hN₀3.trans (hP₂_N₀.trans hp₁_icc.1); positivity
        exact (Real.log_le_log hp_pos hp_r).trans_eq (Real.log_exp _)
      have hr_gt_375 : 3.75 * t < (r : ℝ) := by
        have hlt := hn0_gt_rpow.trans_le hn0_le_p1
        have hlog_lt := Real.log_lt_log (by positivity) hlt
        rw [Real.log_rpow hX_pos, Real.log_pow] at hlog_lt
        push_cast at hlog_lt
        have ht_sq : t * t = Real.log X := Real.mul_self_sqrt hlogX_pos.le
        have hmul_le : 2 * (r : ℝ) * Real.log p₁ ≤ 2 * (r : ℝ) * (0.1 * t) :=
          mul_le_mul_of_nonneg_left hlog_p1_hi (by positivity)
        nlinarith
      have hceil_le : ⌈3 * t⌉₊ ≤ r - 1 := by
        have ht_ge4 : 4 ≤ t := by
          rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
          exact Real.sqrt_le_sqrt hlogX_ge16
        have hceil_lt : (⌈3 * t⌉₊ : ℝ) < 3 * t + 1 := Nat.ceil_lt_add_one (by positivity)
        have : (⌈3 * t⌉₊ : ℝ) < (r - 1 : ℕ) + 1 := by
          rw [Nat.cast_sub (by have := hr_icc.1; omega : 1 ≤ r)]
          push_cast
          linarith
        have h_nat : ⌈3 * t⌉₊ < (r - 1) + 1 := by exact_mod_cast this
        omega
      have hp1_pow_le_X : ((p₁ : ℝ) ^ (r - 1)) ≤ (X : ℝ) := by
        have hp_nat : p₁ ^ (r - 1) ≤ X := by
          calc p₁ ^ (r - 1) ≤ p₁ ^ r := Nat.pow_le_pow_right (by
                have := hN₀3.trans (hP₂_N₀.trans hp₁_icc.1); omega) (by omega)
            _ = n₀.minFac ^ n₀.primeFactors.card := by rw [hn₀_fib.2.2, hn₀_fib.2.1]
            _ ≤ n₀ := minFac_pow_card_le hn₀_bal.2.1.1
            _ ≤ X := hn₀_icc.2
        exact_mod_cast hp_nat
      have hM_half : (((Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime).card : ℝ) ≤ (1 / 2 : ℝ) * p₁ := by
        calc (((Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime).card : ℝ)
            ≤ (2 * c / Real.log p₁) * p₁ := by linarith [show 2 * c * p₁ / Real.log p₁ = (2 * c / Real.log p₁) * p₁ by ring]
          _ ≤ (1 / 2 : ℝ) * p₁ := mul_le_mul_of_nonneg_right hM2 (by positivity)
      calc ((S₄.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ)
          ≤ ((1 / 2 : ℝ) * p₁) ^ (r - 1) :=
            hfib_le.trans (pow_le_pow_left₀ (by positivity) hM_half _)
        _ = ((1 / 2 : ℝ) ^ (r - 1)) * ((p₁ : ℝ) ^ (r - 1)) := mul_pow _ _ _
        _ ≤ ((1 / 2 : ℝ) ^ ⌈3 * t⌉₊) * (X : ℝ) :=
            mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hceil_le)
              hp1_pow_le_X (by positivity) (by positivity)
  have h_rcnt : ((Finset.Icc 15 rmax).card : ℝ) ≤ 2 * Real.log X + 2 := by
    have hc : (Finset.Icc 15 rmax).card ≤ rmax + 1 := by simp; omega
    have hc_r : ((Finset.Icc 15 rmax).card : ℝ) ≤ (rmax : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have h_pcnt : ((Finset.Icc P₂ P4_hi).card : ℝ) ≤ Real.exp (0.1 * t) := by
    have hc : (Finset.Icc P₂ P4_hi).card ≤ P4_hi := by
      simp; have : 3 ≤ P₂ := hN₀3.trans hP₂_N₀; omega
    exact (by exact_mod_cast hc : ((Finset.Icc P₂ P4_hi).card : ℝ) ≤ P4_hi).trans
      (Nat.floor_le (Real.exp_pos _).le)
  calc (S₄.card : ℝ)
      ≤ ∑ _r ∈ Finset.Icc 15 rmax, ∑ _p₁ ∈ Finset.Icc P₂ P4_hi,
          (((1 / 2 : ℝ) ^ ⌈3 * t⌉₊) * (X : ℝ)) :=
        hcard4_r.trans (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun p₁ hp₁ => hfib4 r hr p₁ hp₁)
    _ = ((Finset.Icc 15 rmax).card : ℝ) * ((Finset.Icc P₂ P4_hi).card : ℝ) *
          (((1 / 2 : ℝ) ^ ⌈3 * t⌉₊) * (X : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (2 * Real.log X + 2) * Real.exp (0.1 * t) *
          (((1 / 2 : ℝ) ^ ⌈3 * t⌉₊) * (X : ℝ)) := by
        have hm1 : ((Finset.Icc 15 rmax).card : ℝ) * ((Finset.Icc P₂ P4_hi).card : ℝ) ≤
            (2 * Real.log X + 2) * Real.exp (0.1 * t) :=
          mul_le_mul h_rcnt h_pcnt (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hm1 (by positivity)
    _ = ((2 * Real.log X + 2) * Real.exp (0.1 * t) * ((1 / 2 : ℝ) ^ ⌈3 * t⌉₊)) * (X : ℝ) := by ring
    _ ≤ (1 / Real.log X ^ R) * (X : ℝ) := mul_le_mul_of_nonneg_right h_s4_scale hX_pos.le
    _ = (X : ℝ) / Real.log X ^ R := by ring

lemma bound_S5 {a b : ℝ} (ha0 : 0 < a) (hc1 : 1 < min b a⁻¹)
    {N₀ P₂ R X : ℕ} (hN₀3 : 3 ≤ N₀) (hP₂_N₀ : N₀ ≤ P₂) (hR2 : 2 ≤ R) (hR4 : R ≤ 4)
    (hX100 : 100 ≤ X) (hlogX_ge16 : (16 : ℝ) ≤ Real.log X)
    (hlogX_ge_K5 : 6 * (20 * min b a⁻¹) ^ 14 ≤ Real.log X)
    (hM_bound : ∀ p₁ : ℕ, P₂ ≤ p₁ →
      (((Finset.Ioc p₁ ⌊min b a⁻¹ * p₁⌋₊).filter Nat.Prime).card : ℝ) ≤
        2 * min b a⁻¹ * p₁ / Real.log p₁ ∧
      2 * min b a⁻¹ / Real.log p₁ ≤ 1 / 2 ∧
      min b a⁻¹ * p₁ ≤ (p₁ : ℝ) ^ 2) :
    (((balSet a b R X).filter (fun n =>
      P₂ ≤ n.minFac ∧ 15 ≤ n.primeFactors.card ∧
        ⌊Real.exp (0.1 * Real.sqrt (Real.log X))⌋₊ < n.minFac)).card : ℝ) ≤
      (X : ℝ) / Real.log X ^ R := by
  set c := min b a⁻¹
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlogX_pos : 0 < Real.log X := by linarith
  set rmax := ⌊Real.log X / Real.log 2⌋₊
  have hrmax_bound : (rmax : ℝ) ≤ 2 * Real.log X := by
    have hfl : (rmax : ℝ) ≤ Real.log X / Real.log 2 := Nat.floor_le (by positivity)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log X / Real.log 2 ≤ 2 * Real.log X := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  set S₅ := (balSet a b R X).filter (fun n =>
    P₂ ≤ n.minFac ∧ 15 ≤ n.primeFactors.card ∧
      ⌊Real.exp (0.1 * Real.sqrt (Real.log X))⌋₊ < n.minFac)
  have hsub5 : S₅ ⊆ (Finset.Icc 15 rmax).biUnion (fun r =>
      (Finset.Icc 1 X).biUnion (fun p₁ =>
        S₅.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁))) := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hnb := Finset.mem_filter.mp hnf.1
    have hnicc := Finset.mem_Icc.mp hnb.1
    have hn2 := (mem_balSet_two_and_rmax hR2 hnf.1).1
    have hrm := (mem_balSet_two_and_rmax hR2 hnf.1).2
    rw [Finset.mem_biUnion]
    refine ⟨n.primeFactors.card, Finset.mem_Icc.mpr ⟨hnf.2.2.1, hrm⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨n.minFac, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨hn, rfl, rfl⟩⟩
    · have := (Nat.minFac_prime (by omega : n ≠ 1)).two_le; omega
    · exact (Nat.minFac_le (by omega)).trans hnicc.2
  have hcard5_nat : S₅.card ≤ ∑ r ∈ Finset.Icc 15 rmax,
      ∑ p₁ ∈ Finset.Icc 1 X,
        (S₅.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card := by
    calc S₅.card ≤ ((Finset.Icc 15 rmax).biUnion _).card := Finset.card_le_card hsub5
      _ ≤ ∑ r ∈ Finset.Icc 15 rmax, _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  have hcard5_r : (S₅.card : ℝ) ≤ ∑ r ∈ Finset.Icc 15 rmax,
      ∑ p₁ ∈ Finset.Icc 1 X,
        ((S₅.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ) := by
    exact_mod_cast hcard5_nat
  set t := Real.sqrt (Real.log X)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hlogX_pos
  have hfib5 : ∀ r ∈ Finset.Icc 15 rmax, ∀ p₁ ∈ Finset.Icc 1 X,
      ((S₅.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ) ≤
        ((20 * c) ^ 14 / Real.log X ^ 7) * (X : ℝ) * ((1 : ℝ) / p₁) := by
    intro r hr_m p₁ _
    rcases Finset.eq_empty_or_nonempty
      (S₅.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)) with hemp | ⟨n₀, hn₀⟩
    · rw [hemp]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have hr_icc := Finset.mem_Icc.mp hr_m
      have hn₀_fib := Finset.mem_filter.mp hn₀
      have hn₀_S5 := Finset.mem_filter.mp hn₀_fib.1
      have hn₀_bal := Finset.mem_filter.mp hn₀_S5.1
      have hn₀_icc := Finset.mem_Icc.mp hn₀_bal.1
      have hsub_fib : S₅.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁) ⊆
          (Finset.Icc 2 X).filter (fun n => Balanced a b n ∧ n.primeFactors.card = r ∧ n.minFac = p₁) := by
        intro n hn
        have hnf := Finset.mem_filter.mp hn
        have hns5 := Finset.mem_filter.mp hnf.1
        have hnb := Finset.mem_filter.mp hns5.1
        have hnicc := Finset.mem_Icc.mp hnb.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(mem_balSet_two_and_rmax hR2 hns5.1).1, hnicc.2⟩,
          hnb.2.1, hnf.2.1, hnf.2.2⟩
      have hfib_le : ((S₅.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ) ≤
          (((Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime).card : ℝ) ^ (r - 1) := by
        exact_mod_cast (Finset.card_le_card hsub_fib).trans (card_balanced_fixed_minFac_card ha0 X p₁ r)
      have hp₁_P2 : P₂ ≤ p₁ := hn₀_fib.2.2 ▸ hn₀_S5.2.1
      obtain ⟨hM1, hM2, _⟩ := hM_bound p₁ hp₁_P2
      have hlog_p1_gt : 0.1 * t < Real.log p₁ := by
        have hp_gt : Real.exp (0.1 * t) < (p₁ : ℝ) := by
          have h1 := Nat.lt_floor_add_one (Real.exp (0.1 * t))
          have h2 : ⌊Real.exp (0.1 * t)⌋₊ + 1 ≤ p₁ := by
            have hh := hn₀_S5.2.2.2
            dsimp [t]
            rw [← hn₀_fib.2.2]
            omega
          have h3 : (⌊Real.exp (0.1 * t)⌋₊ : ℝ) + 1 ≤ p₁ := by exact_mod_cast h2
          linarith
        rw [← Real.log_exp (0.1 * t)]
        exact Real.log_lt_log (Real.exp_pos _) hp_gt
      have h_rat_14 : (2 * c / Real.log p₁) ^ (r - 1) ≤ (20 * c) ^ 14 / Real.log X ^ 7 := by
        have h_split : (2 * c / Real.log p₁) ^ (r - 1) =
            (2 * c / Real.log p₁) ^ 14 * (2 * c / Real.log p₁) ^ (r - 15) := by
          rw [← pow_add]; congr 1; have := hr_icc.1; omega
        have h_tail_le1 : (2 * c / Real.log p₁) ^ (r - 15) ≤ 1 :=
          pow_le_one₀ (by positivity) (hM2.trans (by norm_num))
        have h_base : 2 * c / Real.log p₁ ≤ 20 * c / t := by
          calc 2 * c / Real.log p₁ ≤ 2 * c / (0.1 * t) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_p1_gt.le
            _ = 20 * c / t := by ring
        have ht_pow14 : t ^ 14 = Real.log X ^ 7 := by
          rw [show 14 = 2 * 7 by rfl, pow_mul, Real.sq_sqrt hlogX_pos.le]
        calc (2 * c / Real.log p₁) ^ (r - 1)
            ≤ (2 * c / Real.log p₁) ^ 14 * 1 := by
              rw [h_split]; exact mul_le_mul_of_nonneg_left h_tail_le1 (by positivity)
          _ = (2 * c / Real.log p₁) ^ 14 := mul_one _
          _ ≤ (20 * c / t) ^ 14 := pow_le_pow_left₀ (by positivity) h_base 14
          _ = (20 * c) ^ 14 / Real.log X ^ 7 := by rw [div_pow, ht_pow14]
      have hp1_pow_le : ((p₁ : ℝ) ^ (r - 1)) ≤ (X : ℝ) * ((1 : ℝ) / p₁) := by
        have hp_pos : (0 : ℝ) < p₁ := by
          have := hN₀3.trans (hP₂_N₀.trans hp₁_P2); positivity
        rw [mul_one_div, le_div_iff₀ hp_pos]
        have hp_nat : p₁ ^ (r - 1) * p₁ ≤ X := by
          calc p₁ ^ (r - 1) * p₁ = p₁ ^ r := by
                rw [← pow_succ]; congr 1; have := hr_icc.1; omega
            _ = n₀.minFac ^ n₀.primeFactors.card := by rw [hn₀_fib.2.2, hn₀_fib.2.1]
            _ ≤ n₀ := minFac_pow_card_le hn₀_bal.2.1.1
            _ ≤ X := hn₀_icc.2
        exact_mod_cast hp_nat
      calc ((S₅.filter (fun n => n.primeFactors.card = r ∧ n.minFac = p₁)).card : ℝ)
          ≤ (2 * c * p₁ / Real.log p₁) ^ (r - 1) :=
            hfib_le.trans (pow_le_pow_left₀ (by positivity) hM1 _)
        _ = (2 * c / Real.log p₁) ^ (r - 1) * ((p₁ : ℝ) ^ (r - 1)) := by
            rw [show 2 * c * p₁ / Real.log p₁ = (2 * c / Real.log p₁) * p₁ by ring, mul_pow]
        _ ≤ ((20 * c) ^ 14 / Real.log X ^ 7) * ((X : ℝ) * ((1 : ℝ) / p₁)) :=
            mul_le_mul h_rat_14 hp1_pow_le (by positivity) (by positivity)
        _ = ((20 * c) ^ 14 / Real.log X ^ 7) * (X : ℝ) * ((1 : ℝ) / p₁) := by ring
  have h_rcnt : ((Finset.Icc 15 rmax).card : ℝ) ≤ 3 * Real.log X := by
    have hc : (Finset.Icc 15 rmax).card ≤ rmax + 1 := by simp; omega
    have hc_r : ((Finset.Icc 15 rmax).card : ℝ) ≤ (rmax : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have h_harm : (∑ p₁ ∈ Finset.Icc 1 X, (1 : ℝ) / p₁) ≤ 2 * Real.log X := by
    have := harmonic_sum_le_log X (by omega); linarith
  calc (S₅.card : ℝ)
      ≤ ∑ _r ∈ Finset.Icc 15 rmax, ∑ p₁ ∈ Finset.Icc 1 X,
          (((20 * c) ^ 14 / Real.log X ^ 7) * (X : ℝ) * ((1 : ℝ) / p₁)) :=
        hcard5_r.trans (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun p₁ hp₁ => hfib5 r hr p₁ hp₁)
    _ = ((Finset.Icc 15 rmax).card : ℝ) *
          (((20 * c) ^ 14 / Real.log X ^ 7) * (X : ℝ) * (∑ p₁ ∈ Finset.Icc 1 X, (1 : ℝ) / p₁)) := by
        simp [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (3 * Real.log X) *
          (((20 * c) ^ 14 / Real.log X ^ 7) * (X : ℝ) * (2 * Real.log X)) := by
        refine mul_le_mul h_rcnt ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h_harm (by positivity)
    _ = (6 * (20 * c) ^ 14) * (X : ℝ) / Real.log X ^ 5 := by
        have hne : Real.log X ≠ 0 := hlogX_pos.ne'
        field_simp; ring
    _ ≤ (X : ℝ) / Real.log X ^ 4 := by
        rw [div_le_div_iff₀ (pow_pos hlogX_pos 5) (pow_pos hlogX_pos 4)]
        calc (6 * (20 * c) ^ 14) * (X : ℝ) * Real.log X ^ 4
            = (X : ℝ) * Real.log X ^ 4 * (6 * (20 * c) ^ 14) := by ring
          _ ≤ (X : ℝ) * Real.log X ^ 4 * Real.log X :=
              mul_le_mul_of_nonneg_left hlogX_ge_K5 (by positivity)
          _ = (X : ℝ) * Real.log X ^ 5 := by ring
    _ ≤ (X : ℝ) / Real.log X ^ R :=
        div_le_div_of_nonneg_left hX_pos.le (pow_pos hlogX_pos R)
          (pow_le_pow_right₀ (by linarith) hR4)

lemma count_balanced_card_ge (hPNT : PNT_Hyp) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (R : ℕ) (hR2 : 2 ≤ R) (hR4 : R ≤ 4) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ X : ℕ in atTop,
      ((balSet a b R X).card : ℝ) ≤ U * (X : ℝ) / Real.log X ^ R := by
  set c := min b a⁻¹
  have hc1 : 1 < c := lt_min hb1 ((one_lt_inv₀ ha0).mpr ha1)
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  obtain ⟨N₀, hN₀3, hpi_up⟩ := pnt_upper_eventually hPNT
  set P₂ : ℕ := max N₀ (max (⌊c⌋₊ + 3) (⌊Real.exp (4 * c)⌋₊ + 3))
  have hP₂_N₀ : N₀ ≤ P₂ := le_max_left _ _
  have hP₂_c : c + 1 < (P₂ : ℝ) := by
    have h1 : ⌊c⌋₊ + 3 ≤ P₂ := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Nat.lt_floor_add_one c
    have h3 : (⌊c⌋₊ : ℝ) + 3 ≤ P₂ := by exact_mod_cast h1
    linarith
  have hP₂_exp : Real.exp (4 * c) + 1 < (P₂ : ℝ) := by
    have h1 : ⌊Real.exp (4 * c)⌋₊ + 3 ≤ P₂ := (le_max_right _ _).trans (le_max_right _ _)
    have h2 := Nat.lt_floor_add_one (Real.exp (4 * c))
    have h3 : (⌊Real.exp (4 * c)⌋₊ : ℝ) + 3 ≤ P₂ := by exact_mod_cast h1
    linarith
  have hM_bound : ∀ p₁ : ℕ, P₂ ≤ p₁ →
      (((Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime).card : ℝ) ≤ 2 * c * p₁ / Real.log p₁ ∧
      2 * c / Real.log p₁ ≤ 1 / 2 ∧
      c * p₁ ≤ (p₁ : ℝ) ^ 2 := by
    intro p₁ hp₁
    have hp₁_ge3 : 3 ≤ p₁ := hN₀3.trans (hP₂_N₀.trans hp₁)
    have hp₁_r : (P₂ : ℝ) ≤ p₁ := by exact_mod_cast hp₁
    have hp₁_pos : (0 : ℝ) < p₁ := by positivity
    have hfl_ge_p₁ : p₁ ≤ ⌊c * p₁⌋₊ := Nat.le_floor (le_mul_of_one_le_left hp₁_pos.le hc1.le)
    have hfl_ge_N₀ : N₀ ≤ ⌊c * p₁⌋₊ := (hP₂_N₀.trans hp₁).trans hfl_ge_p₁
    have hsub : (Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime ⊆
        (Finset.range (⌊c * p₁⌋₊ + 1)).filter Nat.Prime := by
      apply Finset.filter_subset_filter
      intro q hq; rw [Finset.mem_Ioc] at hq; rw [Finset.mem_range]; omega
    have hcard_le : (((Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime).card : ℝ) ≤ (piNat ⌊c * p₁⌋₊ : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hlog_p₁_pos : 0 < Real.log p₁ := Real.log_pos (by exact_mod_cast (show 1 < p₁ by omega))
    have hlog_le : Real.log p₁ ≤ Real.log ⌊c * p₁⌋₊ :=
      Real.log_le_log hp₁_pos (by exact_mod_cast hfl_ge_p₁)
    have hfl_le : (⌊c * p₁⌋₊ : ℝ) ≤ c * p₁ := Nat.floor_le (by positivity)
    have hb1_m : (((Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime).card : ℝ) ≤ 2 * c * p₁ / Real.log p₁ := by
      calc (((Finset.Ioc p₁ ⌊c * p₁⌋₊).filter Nat.Prime).card : ℝ)
          ≤ 2 * (⌊c * p₁⌋₊ : ℝ) / Real.log ⌊c * p₁⌋₊ := hcard_le.trans (hpi_up ⌊c * p₁⌋₊ hfl_ge_N₀)
        _ ≤ 2 * (c * p₁) / Real.log p₁ := div_le_div₀ (by positivity) (by linarith) hlog_p₁_pos hlog_le
        _ = 2 * c * p₁ / Real.log p₁ := by ring
    have h4c_lt : 4 * c < Real.log p₁ := by
      rw [← Real.log_exp (4 * c)]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith)
    have hb2_m : 2 * c / Real.log p₁ ≤ 1 / 2 := (div_le_iff₀ hlog_p₁_pos).mpr (by linarith)
    have hb3_m : c * p₁ ≤ (p₁ : ℝ) ^ 2 := by nlinarith
    exact ⟨hb1_m, hb2_m, hb3_m⟩
  set K₁ : ℝ := ((2 ^ (⌊c * P₂⌋₊ + 1) : ℕ) : ℝ)
  set K₃ : ℝ := 840 * (224 * c / 3) ^ 13
  set K₅ : ℝ := 6 * (20 * c) ^ 14
  set U : ℝ := K₁ + K₃ + 4
  have hU_pos : 0 < U := by positivity
  refine ⟨U, hU_pos, ?_⟩
  have h_log_big : ∀ᶠ X : ℕ in atTop, max (16 : ℝ) K₅ ≤ Real.log X :=
    Filter.tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) (max 16 K₅)
  have h_rpow14_big : ∀ᶠ X : ℕ in atTop, max (P₂ : ℝ) 16 ≤ (X : ℝ) ^ (1 / 14 : ℝ) :=
    Filter.tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 14)).comp
      tendsto_natCast_atTop_atTop) (max (P₂ : ℝ) 16)
  filter_upwards [eventually_ge_atTop 100, rpow_three_fourths_le_scale R,
    subexp_tail_le_inv_log_pow R, one_le_scale_eventually R, h_log_big, h_rpow14_big] with
    X hX100 h_s2_scale h_s4_scale h_one_scale hlog_big hrpow14_big
  have hlogX_ge16 : (16 : ℝ) ≤ Real.log X := (le_max_left _ _).trans hlog_big
  have hlogX_ge_K5 : K₅ ≤ Real.log X := (le_max_right _ _).trans hlog_big
  set scale := (X : ℝ) / Real.log X ^ R
  have hscale_nonneg : 0 ≤ scale := by positivity
  set S₁ := (balSet a b R X).filter (fun n => n.minFac < P₂)
  set S₂ := (balSet a b R X).filter (fun n => n ≤ ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊)
  set S₃ := (balSet a b R X).filter (fun n =>
    P₂ ≤ n.minFac ∧ ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ < n ∧ n.primeFactors.card ≤ 14)
  set S₄ := (balSet a b R X).filter (fun n =>
    P₂ ≤ n.minFac ∧ ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ < n ∧ 15 ≤ n.primeFactors.card ∧
      n.minFac ≤ ⌊Real.exp (0.1 * Real.sqrt (Real.log X))⌋₊)
  set S₅ := (balSet a b R X).filter (fun n =>
    P₂ ≤ n.minFac ∧ 15 ≤ n.primeFactors.card ∧
      ⌊Real.exp (0.1 * Real.sqrt (Real.log X))⌋₊ < n.minFac)
  have h_cover : balSet a b R X ⊆ S₁ ∪ (S₂ ∪ (S₃ ∪ (S₄ ∪ S₅))) := by
    intro n hn
    simp only [Finset.mem_union]
    by_cases hp : n.minFac < P₂
    · exact Or.inl (Finset.mem_filter.mpr ⟨hn, hp⟩)
    · have hp' : P₂ ≤ n.minFac := not_lt.mp hp
      by_cases hn_sm : n ≤ ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hn, hn_sm⟩))
      · have hn_sm' : ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ < n := not_le.mp hn_sm
        by_cases hr14 : n.primeFactors.card ≤ 14
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hn, hp', hn_sm', hr14⟩)))
        · have hr15 : 15 ≤ n.primeFactors.card := by omega
          by_cases hp_med : n.minFac ≤ ⌊Real.exp (0.1 * Real.sqrt (Real.log X))⌋₊
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hn, hp', hn_sm', hr15, hp_med⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hn, hp', hr15, not_le.mp hp_med⟩))))
  have hS₁ : (S₁.card : ℝ) ≤ K₁ * scale := bound_S1 ha0 hR2 h_one_scale
  have hS₂ : (S₂.card : ℝ) ≤ scale := by
    have hsub : S₂ ⊆ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ := by
      intro n hn
      have hnf := Finset.mem_filter.mp hn
      have hnb := Finset.mem_filter.mp hnf.1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnb.1).1, hnf.2⟩
    have hc_nat : S₂.card ≤ ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ := (Finset.card_le_card hsub).trans (by simp)
    exact (by exact_mod_cast hc_nat : (S₂.card : ℝ) ≤ _).trans
      ((Nat.floor_le (by positivity)).trans h_s2_scale)
  have hS₃ : (S₃.card : ℝ) ≤ K₃ * scale :=
    bound_S3 ha0 hc1 hN₀3 hP₂_N₀ hR2 hX100 hlogX_ge16 hrpow14_big hpi_up hM_bound
  have hS₄ : (S₄.card : ℝ) ≤ scale :=
    bound_S4 ha0 hc1 hN₀3 hP₂_N₀ hR2 hX100 hlogX_ge16 h_s4_scale hM_bound
  have hS₅ : (S₅.card : ℝ) ≤ scale :=
    bound_S5 ha0 hc1 hN₀3 hP₂_N₀ hR2 hR4 hX100 hlogX_ge16 hlogX_ge_K5 hM_bound
  have h_union_nat : (balSet a b R X).card ≤ S₁.card + S₂.card + S₃.card + S₄.card + S₅.card := by
    calc (balSet a b R X).card ≤ (S₁ ∪ (S₂ ∪ (S₃ ∪ (S₄ ∪ S₅)))).card := Finset.card_le_card h_cover
      _ ≤ S₁.card + (S₂ ∪ (S₃ ∪ (S₄ ∪ S₅))).card := Finset.card_union_le _ _
      _ ≤ S₁.card + (S₂.card + (S₃ ∪ (S₄ ∪ S₅)).card) := by gcongr; exact Finset.card_union_le _ _
      _ ≤ S₁.card + (S₂.card + (S₃.card + (S₄ ∪ S₅).card)) := by gcongr; exact Finset.card_union_le _ _
      _ ≤ S₁.card + (S₂.card + (S₃.card + (S₄.card + S₅.card))) := by gcongr; exact Finset.card_union_le _ _
      _ = S₁.card + S₂.card + S₃.card + S₄.card + S₅.card := by omega
  have h_union_r : ((balSet a b R X).card : ℝ) ≤
      (S₁.card : ℝ) + S₂.card + S₃.card + S₄.card + S₅.card := by exact_mod_cast h_union_nat
  calc ((balSet a b R X).card : ℝ)
      ≤ K₁ * scale + scale + K₃ * scale + scale + scale := by linarith
    _ ≤ U * scale := by dsimp [U]; nlinarith
    _ = U * (X : ℝ) / Real.log X ^ R := by dsimp [scale]; ring

-- Conjunct 1: count (Balanced a b) X * log X / X → 1
lemma conjunct1_proof (hPNT : PNT_Hyp) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) :
    Tendsto (fun X : ℕ => count (Balanced a b) X * Real.log X / X) atTop (𝓝 1) := by
  obtain ⟨U, hU_pos, h_comp⟩ := count_balanced_card_ge hPNT ha0 ha1 hb1 2 le_rfl (by omega)
  have h_prime_bal : ∀ p : ℕ, p.Prime → Balanced a b p := by
    intro p hp
    refine ⟨hp.squarefree, fun q₁ hq₁ q₂ hq₂ => ?_⟩
    rw [hp.primeFactors, Finset.mem_singleton] at hq₁ hq₂
    rw [hq₁, hq₂]
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact ⟨by nlinarith, by nlinarith⟩
  have h_lo : (fun X : ℕ => (piNat X : ℝ) * Real.log X / X) ≤ᶠ[atTop]
      (fun X : ℕ => count (Balanced a b) X * Real.log X / X) := by
    filter_upwards [eventually_ge_atTop 3] with X hX3
    have hlog_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hX_pos : (0 : ℝ) < X := by positivity
    have hsub : (Finset.range (X + 1)).filter Nat.Prime ⊆ (Finset.Icc 1 X).filter (Balanced a b) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.one_lt.le, by omega⟩, h_prime_bal p hp.2⟩
    have hcard : (piNat X : ℝ) ≤ count (Balanced a b) X := by
      rw [count_eq_card_filter]; dsimp [piNat]
      exact_mod_cast Finset.card_le_card hsub
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hlog_pos.le) hX_pos.le
  have h_hi : (fun X : ℕ => count (Balanced a b) X * Real.log X / X) ≤ᶠ[atTop]
      (fun X : ℕ => (piNat X : ℝ) * Real.log X / X + Real.log X / X + U / Real.log X) := by
    filter_upwards [eventually_ge_atTop 3, h_comp] with X hX3 hcompX
    have hlog_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hX_pos : (0 : ℝ) < X := by positivity
    have hcover : (Finset.Icc 1 X).filter (Balanced a b) ⊆
        ({1} : Finset ℕ) ∪ ((Finset.range (X + 1)).filter Nat.Prime ∪ balSet a b 2 X) := by
      intro n hn
      rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_union, balSet]
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢
      rcases eq_or_lt_of_le hn.1.1 with rfl | hn_gt1
      · exact Or.inl rfl
      · by_cases hnp : n.Prime
        · exact Or.inr (Or.inl ⟨by omega, hnp⟩)
        · refine Or.inr (Or.inr ⟨hn.1, hn.2, ?_⟩)
          by_contra hlt2
          have hp_mem : n.minFac ∈ n.primeFactors := minFac_mem_primeFactors (by omega)
          have hcard_eq1 : n.primeFactors.card = 1 := by
            have := Finset.card_pos.mpr ⟨n.minFac, hp_mem⟩; omega
          obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
          have hn_eq_q : n = q := by
            rw [← Nat.prod_primeFactors_of_squarefree hn.2.1, hq_eq, Finset.prod_singleton]
          have hq_mem : q ∈ n.primeFactors := by rw [hq_eq]; simp
          exact hnp (hn_eq_q ▸ Nat.prime_of_mem_primeFactors hq_mem)
    have hcard_nat : ((Finset.Icc 1 X).filter (Balanced a b)).card ≤
        1 + piNat X + (balSet a b 2 X).card := by
      calc ((Finset.Icc 1 X).filter (Balanced a b)).card
          ≤ ({1} ∪ ((Finset.range (X + 1)).filter Nat.Prime ∪ balSet a b 2 X)).card :=
            Finset.card_le_card hcover
        _ ≤ ({1} : Finset ℕ).card + ((Finset.range (X + 1)).filter Nat.Prime ∪ balSet a b 2 X).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + (piNat X + (balSet a b 2 X).card) := by
            simp only [Finset.card_singleton]; gcongr; exact Finset.card_union_le _ _
        _ = 1 + piNat X + (balSet a b 2 X).card := by omega
    have hcard_r : count (Balanced a b) X ≤ 1 + (piNat X : ℝ) + ((balSet a b 2 X).card : ℝ) := by
      rw [count_eq_card_filter]
      exact_mod_cast hcard_nat
    have hcomp_mul : ((balSet a b 2 X).card : ℝ) * Real.log X / X ≤ U / Real.log X := by
      calc ((balSet a b 2 X).card : ℝ) * Real.log X / X
          ≤ (U * (X : ℝ) / Real.log X ^ 2) * Real.log X / X := by gcongr
        _ = U / Real.log X := by
            have h1 := hX_pos.ne'; have h2 := hlog_pos.ne'; field_simp
    calc count (Balanced a b) X * Real.log X / X
        ≤ (1 + (piNat X : ℝ) + ((balSet a b 2 X).card : ℝ)) * Real.log X / X := by gcongr
      _ = (piNat X : ℝ) * Real.log X / X + Real.log X / X +
            ((balSet a b 2 X).card : ℝ) * Real.log X / X := by ring
      _ ≤ (piNat X : ℝ) * Real.log X / X + Real.log X / X + U / Real.log X := by linarith
  have h_pnt_eq : Tendsto (fun X : ℕ => (piNat X : ℝ) * Real.log X / X) atTop (𝓝 1) := by
    refine hPNT.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with X hX3
    dsimp [piNat]
    have hlog_ne : Real.log X ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < X by omega))).ne'
    have hX_ne : (X : ℝ) ≠ 0 := by positivity
    field_simp
  have h_log_div_X : Tendsto (fun X : ℕ => Real.log X / X) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x ^ (1 : ℝ) / x ^ (1 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop 1 zero_lt_one).tendsto_div_nhds_zero
    refine (h0.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with X _
    dsimp [Function.comp]
    rw [Real.rpow_one, Real.rpow_one]
  have h_U_div_log : Tendsto (fun X : ℕ => U / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_hi_lim : Tendsto
      (fun X : ℕ => (piNat X : ℝ) * Real.log X / X + Real.log X / X + U / Real.log X)
      atTop (𝓝 1) := by
    simpa using (h_pnt_eq.add h_log_div_X).add h_U_div_log
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_pnt_eq h_hi_lim h_lo h_hi

lemma prod_primes_sqfree_and_primeFactors (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp [Squarefree]
  | @insert p S hpS ih =>
    have hp : p.Prime := hT p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨hsfS, hpfS⟩ := ih hS
    rw [Finset.prod_insert hpS]
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hqS, hp_dvd_q⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
      have hq_pr := hS q hqS
      have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hp_dvd_q
      exact hpS (hp_eq_q ▸ hqS)
    have hprod_pos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS q hq).pos
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hsfS⟩, ?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero hprod_pos.ne', hp.primeFactors, hpfS,
      Finset.singleton_union]

lemma pow_sub_le_choose_mul_fact (m k : ℕ) :
    (m - k) ^ k ≤ m.choose k * k.factorial := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    calc (m - (k + 1)) ^ (k + 1)
        = (m - (k + 1)) * (m - (k + 1)) ^ k := by ring
      _ ≤ (m - k) * (m - k) ^ k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k)
      _ ≤ (m - k) * m.descFactorial k := Nat.mul_le_mul_left _ ih

lemma balanced_hasDivisor_lt_k_bounded {a b ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hε0 : 0 < ε) (hε14 : ε < 1 / 4) :
    ∃ N_bd : ℕ, ∀ n : ℕ, 1 ≤ n → Balanced a b n → HasDivisor ε n →
      n.primeFactors.card < (if ε < (1 : ℝ) / 12 then 4 else 3) → n ≤ N_bd := by
  set c := min b a⁻¹
  have hc1 : 1 < c := lt_min hb1 ((one_lt_inv₀ ha0).mpr ha1)
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  set δ₁ : ℝ := 1 / 4 - ε
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; linarith
  set δ₂ : ℝ := if ε < (1 : ℝ) / 12 then 1 / 12 - ε else 1
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; split_ifs <;> linarith
  set B_real : ℝ := max 5 (max (c ^ (1 / δ₁)) (max (c ^ (1 / δ₂)) (c ^ (3 : ℝ))))
  refine ⟨⌊B_real⌋₊ + 1, fun n hn1 hbal hdiv hlt_k => ?_⟩
  by_contra hn_gt_not
  have hn_gt : ⌊B_real⌋₊ + 1 < n := not_le.mp hn_gt_not
  have hn_gt_B : B_real < (n : ℝ) :=
    (Nat.lt_floor_add_one B_real).trans_le (by exact_mod_cast hn_gt.le)
  have hn_gt5 : (5 : ℝ) < n := (le_max_left _ _).trans_lt hn_gt_B
  have hn_rpos : (0 : ℝ) < n := by linarith
  have hn_gt_c1 : c ^ (1 / δ₁) < (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn_gt_B
  have hn_gt_c2 : c ^ (1 / δ₂) < (n : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hn_gt_B
  have hn_gt_c3 : c ^ (3 : ℝ) < (n : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hn_gt_B
  obtain ⟨d, hd_mem, hd_lo, hd_hi⟩ := hdiv
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
  have hsf_d : Squarefree d := hbal.1.squarefree_of_dvd hd_dvd
  have hpf_sub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd_dvd (by
    have : (2 : ℝ) < n := by linarith
    have : 2 < n := by exact_mod_cast this
    omega)
  set r := n.primeFactors.card
  set s := d.primeFactors.card
  have hs_le_r : s ≤ r := Finset.card_le_card hpf_sub
  have hr_lt4 : r < 4 := by split_ifs at hlt_k <;> omega
  rcases eq_or_lt_of_le (Nat.zero_le s) with hs0 | hs_pos
  · have hd_eq1 : d = 1 := by
      have hemp : d.primeFactors = ∅ := Finset.card_eq_zero.mp hs0.symm
      rw [← Nat.prod_primeFactors_of_squarefree hsf_d, hemp, Finset.prod_empty]
    rw [hd_eq1, Nat.cast_one] at hd_lo
    have : (1 : ℝ) < (n : ℝ) ^ (1 / 4 - ε) := Real.one_lt_rpow (by linarith) hδ₁
    linarith
  rcases eq_or_lt_of_le hs_le_r with hsr | hs_lt_r
  · have hpf_eq : d.primeFactors = n.primeFactors := Finset.eq_of_subset_of_card_le hpf_sub hsr.ge
    have hd_eq_n : d = n := by
      rw [← Nat.prod_primeFactors_of_squarefree hsf_d,
          ← Nat.prod_primeFactors_of_squarefree hbal.1, hpf_eq]
    rw [hd_eq_n] at hd_hi
    have : (n : ℝ) ^ (1 / 4 + ε) < (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    rw [Real.rpow_one] at this
    linarith
  obtain ⟨p₀, hp₀_d⟩ := Finset.card_pos.mp hs_pos
  have hp₀_n : p₀ ∈ n.primeFactors := hpf_sub hp₀_d
  have hbal' := (balanced_iff_ratio ha0 n).mp hbal
  rcases eq_or_lt_of_le (show 1 ≤ s by omega) with hs1 | hs_ge2
  · have hd_eq_p0 : d = p₀ := by
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hs1.symm
      have hp0_eq_q : p₀ = q := by rw [hq, Finset.mem_singleton] at hp₀_d; exact hp₀_d
      rw [← Nat.prod_primeFactors_of_squarefree hsf_d, hq, Finset.prod_singleton, hp0_eq_q]
    have hn_le_cd : (n : ℝ) ≤ (c * d) ^ r := by
      have hprod : (n : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) := by
        have h_eq_n := (Nat.prod_primeFactors_of_squarefree hbal.1).symm
        exact (congr_arg ((↑) : ℕ → ℝ) h_eq_n).trans (by push_cast; rfl)
      rw [hprod, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun q _ => Nat.cast_nonneg q) fun q hq => ?_
      rw [hd_eq_p0]
      exact (hbal'.2 p₀ hp₀_n q hq).le
    have hdr_lt : (c * d) ^ r < c ^ r * ((n : ℝ) ^ (1 / 4 + ε)) ^ r := by
      rw [mul_pow]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hd_hi (by positivity) (by omega)) (pow_pos hc_pos r)
    have hn_lt_rpow : (n : ℝ) < c ^ r * ((n : ℝ) ^ (1 / 4 + ε)) ^ r := hn_le_cd.trans_lt hdr_lt
    have hlog_lt := Real.log_lt_log hn_rpos hn_lt_rpow
    rw [Real.log_mul (pow_pos hc_pos r).ne' (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hn_rpos] at hlog_lt
    have hr_cases : r = 2 ∨ r = 3 := by omega
    rcases hr_cases with hr2 | hr3
    · rw [hr2] at hlog_lt
      push_cast at hlog_lt
      have hlog_c1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hn_gt_c1
      rw [Real.log_rpow hc_pos, one_div_mul_eq_div] at hlog_c1
      have hmul1 : δ₁ * Real.log n < Real.log c := by dsimp [δ₁]; linarith
      have hmul2 : Real.log c < δ₁ * Real.log n := (div_lt_iff₀' hδ₁).mp hlog_c1
      linarith
    · have hk4 : ε < 1 / 12 := by
        by_contra hge; rw [if_neg hge] at hlt_k; omega
      have hδ₂_eq : δ₂ = 1 / 12 - ε := if_pos hk4
      rw [hr3] at hlog_lt
      push_cast at hlog_lt
      have hlog_c2 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hn_gt_c2
      rw [Real.log_rpow hc_pos, hδ₂_eq, one_div_mul_eq_div] at hlog_c2
      have hmul1 : (1 / 12 - ε) * Real.log n < Real.log c := by linarith
      have hmul2 : Real.log c < (1 / 12 - ε) * Real.log n :=
        (div_lt_iff₀' (by linarith)).mp hlog_c2
      linarith
  · have hs2 : s = 2 := by omega
    have hr3 : r = 3 := by omega
    have hk4 : ε < 1 / 12 := by
      by_contra hge; rw [if_neg hge] at hlt_k; omega
    have hsdiff_card : (n.primeFactors \ d.primeFactors).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpf_sub]; omega
    obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hq₁_mem_sdiff : q₁ ∈ n.primeFactors \ d.primeFactors := by rw [hq₁_eq]; simp
    rw [Finset.mem_sdiff] at hq₁_mem_sdiff
    have hpf_ins : n.primeFactors = insert q₁ d.primeFactors := by
      ext x; simp only [Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxd : x ∈ d.primeFactors
        · exact Or.inr hxd
        · have : x ∈ n.primeFactors \ d.primeFactors := Finset.mem_sdiff.mpr ⟨hx, hxd⟩
          rw [hq₁_eq, Finset.mem_singleton] at this; exact Or.inl this
      · rintro (rfl | hxd)
        · exact hq₁_mem_sdiff.1
        · exact hpf_sub hxd
    have hn_eq_qd : n = q₁ * d := by
      rw [← Nat.prod_primeFactors_of_squarefree hbal.1, hpf_ins,
          Finset.prod_insert hq₁_mem_sdiff.2, Nat.prod_primeFactors_of_squarefree hsf_d]
    have hp₀_le_d : p₀ ≤ d := Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hp₀_d)
    have hq₁_lt : (q₁ : ℝ) < c * d := by
      calc (q₁ : ℝ) < c * p₀ := hbal'.2 p₀ hp₀_n q₁ hq₁_mem_sdiff.1
        _ ≤ c * d := mul_le_mul_of_nonneg_left (by exact_mod_cast hp₀_le_d) hc_pos.le
    have hn_lt_cd2 : (n : ℝ) < c * (d : ℝ) ^ 2 := by
      have hn_cast : (n : ℝ) = (q₁ : ℝ) * d := by exact_mod_cast hn_eq_qd
      have hd_rpos : (0 : ℝ) < d := by positivity
      calc (n : ℝ) = (q₁ : ℝ) * d := hn_cast
        _ < (c * d) * d := mul_lt_mul_of_pos_right hq₁_lt hd_rpos
        _ = c * (d : ℝ) ^ 2 := by ring
    have hd_lt_13 : (d : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) :=
      hd_hi.trans (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith))
    have hn_lt_c_n23 : (n : ℝ) < c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
      hn_lt_cd2.trans (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hd_lt_13 (by positivity) (by omega)) hc_pos)
    have hlog_lt := Real.log_lt_log hn_rpos hn_lt_c_n23
    rw [Real.log_mul hc_pos.ne' (by positivity), Real.log_pow, Real.log_rpow hn_rpos] at hlog_lt
    have hlog_c3 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hn_gt_c3
    rw [Real.log_rpow hc_pos] at hlog_c3
    linarith

lemma bothOrders_proof (hPNT : PNT_Hyp) {a b ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hε0 : 0 < ε) (hε14 : ε < 1 / 4) :
    bothOrders a b ε := by
  dsimp [bothOrders]
  set k : ℕ := if ε < (1 : ℝ) / 12 then 4 else 3
  have hk3 : 3 ≤ k := by dsimp [k]; split_ifs <;> omega
  have hk4 : k ≤ 4 := by dsimp [k]; split_ifs <;> omega
  have hk_pos : (0 : ℝ) < k := by positivity
  obtain ⟨U₁, hU₁_pos, h_ge_k⟩ := count_balanced_card_ge hPNT ha0 ha1 hb1 k (by omega) hk4
  obtain ⟨N_bd, hN_bd⟩ := balanced_hasDivisor_lt_k_bounded ha0 ha1 hb1 hε0 hε14
  set U : ℝ := U₁ + (N_bd : ℝ) + 1
  have hU_pos : 0 < U := by positivity
  have h_upper_ev : ∀ᶠ X : ℕ in atTop,
      count (fun n => Balanced a b n ∧ HasDivisor ε n) X ≤ U * ((X : ℝ) / Real.log X ^ k) := by
    filter_upwards [h_ge_k, one_le_scale_eventually k] with X hX_ge h1_scale
    set scale := (X : ℝ) / Real.log X ^ k
    have hsub : (Finset.Icc 1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n) ⊆
        Finset.Icc 1 N_bd ∪ balSet a b k X := by
      intro n hn
      rw [Finset.mem_union, balSet]
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      by_cases hlt : n.primeFactors.card < k
      · exact Or.inl ⟨hn.1.1, hN_bd n hn.1.1 hn.2.1 hn.2.2 hlt⟩
      · exact Or.inr ⟨hn.1, hn.2.1, by omega⟩
    have hc_nat : ((Finset.Icc 1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n)).card ≤
        N_bd + (balSet a b k X).card := by
      calc ((Finset.Icc 1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n)).card
          ≤ (Finset.Icc 1 N_bd ∪ balSet a b k X).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 N_bd).card + (balSet a b k X).card := Finset.card_union_le _ _
        _ ≤ N_bd + (balSet a b k X).card := by simp
    have hc_r : count (fun n => Balanced a b n ∧ HasDivisor ε n) X ≤
        (N_bd : ℝ) + ((balSet a b k X).card : ℝ) := by
      rw [count_eq_card_filter]
      exact_mod_cast hc_nat
    have hN_scale : (N_bd : ℝ) ≤ (N_bd : ℝ) * scale :=
      le_mul_of_one_le_right (by positivity) h1_scale
    have hge_scale : ((balSet a b k X).card : ℝ) ≤ U₁ * scale := by
      calc ((balSet a b k X).card : ℝ) ≤ U₁ * (X : ℝ) / Real.log X ^ k := hX_ge
        _ = U₁ * scale := by dsimp [scale]; ring
    calc count (fun n => Balanced a b n ∧ HasDivisor ε n) X
        ≤ (N_bd : ℝ) * scale + U₁ * scale := by linarith
      _ ≤ U * scale := by dsimp [U]; nlinarith [show 0 ≤ scale by linarith]
  set c := min b a⁻¹
  have hc1 : 1 < c := lt_min hb1 ((one_lt_inv₀ ha0).mpr ha1)
  set γ : ℝ := (1 + c) / 2
  have hγ1 : 1 < γ := by dsimp [γ]; linarith
  have hγ_lt_c : γ < c := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  set c_int : ℝ := ((1 - γ⁻¹) / 2) * k
  have hc_int_pos : 0 < c_int := by
    dsimp [c_int]
    have : 0 < 1 - γ⁻¹ := by rw [sub_pos, inv_lt_one₀ hγ_pos]; exact hγ1
    positivity
  set L : ℝ := (c_int / 2) ^ k / (k.factorial : ℝ)
  have hL_pos : 0 < L := by
    have : 0 < k.factorial := Nat.factorial_pos k
    positivity
  set η_lo : ℝ := 1 / (k : ℝ) - (1 / 4 - ε)
  have hη_lo_pos : 0 < η_lo := by
    dsimp [η_lo, k]; split_ifs <;> push_cast <;> linarith
  have h_1k_le_hi : 1 / (k : ℝ) ≤ 1 / 4 + ε := by
    dsimp [k]; split_ifs <;> push_cast <;> linarith
  have h_rpow_atTop : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / (k : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have h_win_ev := h_rpow_atTop.eventually (pnt_interval_lower hPNT hγ1)
  have h_scale_big : ∀ᶠ X : ℕ in atTop,
      ((2 * k : ℕ) : ℝ) ≤ c_int * (X : ℝ) ^ (1 / (k : ℝ)) / Real.log X := by
    have h_lim : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / (k : ℝ))) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop 1 (by positivity : (0 : ℝ) < 1 / k)).tendsto_div_nhds_zero
    have h_ev := (tendsto_order.mp (h_lim.comp tendsto_natCast_atTop_atTop)).2
      (c_int / ((2 * k + 1 : ℕ) : ℝ)) (by positivity)
    filter_upwards [h_ev, eventually_ge_atTop 3] with X hlt hX3
    dsimp [Function.comp] at hlt
    have hlog_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hy_pos : 0 < (X : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have h1 : Real.log X < (c_int / ((2 * k + 1 : ℕ) : ℝ)) * (X : ℝ) ^ (1 / (k : ℝ)) :=
      (div_lt_iff₀ hy_pos).mp hlt
    have h2 : ((2 * k : ℕ) : ℝ) * Real.log X ≤ c_int * (X : ℝ) ^ (1 / (k : ℝ)) := by
      have hpos_2k1 : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
      have hmul := (lt_div_iff₀' hpos_2k1).mp (by
        rwa [div_mul_eq_mul_div] at h1)
      have hcast_le : ((2 * k : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    exact (le_div_iff₀ hlog_pos).mpr h2
  have h_Yk_big : ∀ᶠ X : ℕ in atTop,
      max (2 * γ) (γ ^ ((1 / η_lo) + 4)) ≤ ((X : ℝ) ^ (1 / (k : ℝ)) / γ) ^ k := by
    have h_eq : (fun X : ℕ => (X : ℝ) / γ ^ k) =ᶠ[atTop]
        (fun X : ℕ => ((X : ℝ) ^ (1 / (k : ℝ)) / γ) ^ k) := by
      filter_upwards [eventually_ge_atTop 1] with X _
      have hX_nonneg : (0 : ℝ) ≤ X := by positivity
      symm
      rw [div_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_nonneg,
        one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    have h_tend : Tendsto (fun X : ℕ => (X : ℝ) / γ ^ k) atTop atTop :=
      Tendsto.atTop_div_const (pow_pos hγ_pos k) tendsto_natCast_atTop_atTop
    exact Filter.tendsto_atTop.mp (Tendsto.congr' h_eq h_tend)
      (max (2 * γ) (γ ^ ((1 / η_lo) + 4)))
  refine ⟨L, U, hL_pos, hU_pos, ?_⟩
  filter_upwards [h_upper_ev, h_win_ev, h_scale_big, h_Yk_big, eventually_ge_atTop 10] with
    X hupX hwinX hscX hYkX hX10
  refine ⟨?_, hupX⟩
  set Y := (X : ℝ) ^ (1 / (k : ℝ))
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hX_pos _
  set Pwin := (Finset.Ioc ⌊Y / γ⌋₊ ⌊Y⌋₊).filter Nat.Prime
  have hinj_good : ∀ T ∈ Pwin.powersetCard k,
      ∏ p ∈ T, p ∈ (Finset.Icc 1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rcases hT with ⟨hT_sub, hT_card⟩
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hT_sub hp)).2
    have hT_bounds : ∀ p ∈ T, Y / γ < (p : ℝ) ∧ (p : ℝ) ≤ Y := by
      intro p hp
      have hp_ioc := (Finset.mem_filter.mp (hT_sub hp)).1
      rw [Finset.mem_Ioc] at hp_ioc
      exact ⟨Nat.lt_of_floor_lt hp_ioc.1,
        (by exact_mod_cast hp_ioc.2 : (p : ℝ) ≤ ⌊Y⌋₊).trans (Nat.floor_le hY_pos.le)⟩
    set n := ∏ p ∈ T, p
    obtain ⟨hsf_n, hpf_n⟩ := prod_primes_sqfree_and_primeFactors T hT_pr
    have hn_pos : 0 < n := Finset.prod_pos fun p hp => (hT_pr p hp).pos
    have hn_cast : (n : ℝ) = ∏ p ∈ T, (p : ℝ) := by dsimp [n]; push_cast; rfl
    have hYk_eq_X : Y ^ k = (X : ℝ) := by
      dsimp [Y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    have hn_le_X_r : (n : ℝ) ≤ (X : ℝ) := by
      calc (n : ℝ) = ∏ p ∈ T, (p : ℝ) := hn_cast
        _ ≤ ∏ _ ∈ T, Y := Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hp => (hT_bounds p hp).2)
        _ = Y ^ k := by rw [Finset.prod_const, hT_card]
        _ = (X : ℝ) := hYk_eq_X
    have hn_le_X : n ≤ X := by exact_mod_cast hn_le_X_r
    have hn_gt_Ykγ : (Y / γ) ^ k < (n : ℝ) := by
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      rw [hn_cast, ← hT_card, ← Finset.prod_const]
      exact Finset.prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun p hp => (hT_bounds p hp).1) hT_ne
    have hbal_n : Balanced a b n := by
      rw [balanced_iff_ratio ha0]
      refine ⟨hsf_n, fun p hp q hq => ?_⟩
      rw [hpf_n] at hp hq
      have hp_lo := (hT_bounds p hp).1
      have hq_hi := (hT_bounds q hq).2
      have h1 : Y < γ * p := (div_lt_iff₀' hγ_pos).mp hp_lo
      have h2 : γ * p < c * p := mul_lt_mul_of_pos_right hγ_lt_c (by exact_mod_cast (hT_pr p hp).pos)
      linarith
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    set d := T.min' hT_ne
    have hd_T : d ∈ T := Finset.min'_mem T hT_ne
    have hd_div : d ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨Finset.dvd_prod_of_mem _ hd_T, hn_pos.ne'⟩
    have hd_pow_lt_n : d ^ k < n := by
      have herase_ne : (T.erase d).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem hd_T, hT_card]; omega
      have hlt_er : ∀ q ∈ T.erase d, d < q := by
        intro q hq
        rw [Finset.mem_erase] at hq
        exact lt_of_le_of_ne (Finset.min'_le T q hq.2) hq.1.symm
      have hprod_er : d ^ (k - 1) < ∏ q ∈ T.erase d, q := by
        have hc_er : (T.erase d).card = k - 1 := (Finset.card_erase_of_mem hd_T).trans (by rw [hT_card])
        rw [← hc_er, ← Finset.prod_const]
        exact Finset.prod_lt_prod_of_nonempty (fun _ _ => (hT_pr d hd_T).pos) hlt_er herase_ne
      have hk_split : d ^ k = d * d ^ (k - 1) := by
        rw [← pow_succ']
        congr 1; omega
      rw [hk_split]
      have hn_split : n = d * ∏ q ∈ T.erase d, q := (Finset.mul_prod_erase T id hd_T).symm
      rw [hn_split]
      exact Nat.mul_lt_mul_of_pos_left hprod_er (hT_pr d hd_T).pos
    have hn_ge2 : (2 : ℝ) ≤ n := by
      have : 2 * γ ≤ (Y / γ) ^ k := (le_max_left _ _).trans hYkX
      linarith
    have hd_hi_ok : (d : ℝ) < (n : ℝ) ^ (1 / 4 + ε) := by
      have hd_rlt : ((d : ℝ) ^ k) < (n : ℝ) := by exact_mod_cast hd_pow_lt_n
      have h1 : (d : ℝ) < (n : ℝ) ^ (1 / (k : ℝ)) := by
        have hlt_rpow := Real.rpow_lt_rpow (by positivity) hd_rlt (div_pos zero_lt_one hk_pos)
        rwa [← Real.rpow_natCast (d : ℝ), ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hlt_rpow
      exact h1.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) h_1k_le_hi)
    have hd_lo_ok : (n : ℝ) ^ (1 / 4 - ε) < (d : ℝ) := by
      have hn_le_γd : (n : ℝ) ≤ (γ * d) ^ k := by
        rw [hn_cast, ← hT_card, ← Finset.prod_const]
        refine Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) fun p hp => ?_
        have hd_lo_b := (hT_bounds d hd_T).1
        have hp_hi_b := (hT_bounds p hp).2
        have : Y < γ * d := (div_lt_iff₀' hγ_pos).mp hd_lo_b
        linarith
      have hγd_ge : (n : ℝ) ^ (1 / (k : ℝ)) ≤ γ * d := by
        have hle := Real.rpow_le_rpow (by positivity) hn_le_γd (div_nonneg zero_le_one hk_pos.le)
        rwa [← Real.rpow_natCast (γ * d), ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hle
      have hn_gt_γpow : γ ^ (1 / η_lo) < (n : ℝ) := by
        have h1 : γ ^ ((1 / η_lo) + 4) ≤ (Y / γ) ^ k := (le_max_right _ _).trans hYkX
        have h2 : γ ^ (1 / η_lo) < γ ^ ((1 / η_lo) + 4) :=
          Real.rpow_lt_rpow_of_exponent_lt hγ1 (by linarith)
        exact (h2.trans_le h1).trans hn_gt_Ykγ
      have hγ_lt_nη : γ < (n : ℝ) ^ η_lo := by
        have hlt := Real.rpow_lt_rpow (by positivity) hn_gt_γpow hη_lo_pos
        rwa [← Real.rpow_mul hγ_pos.le, one_div_mul_cancel hη_lo_pos.ne', Real.rpow_one] at hlt
      have hmul_lt : (n : ℝ) ^ (1 / 4 - ε) * γ < (n : ℝ) ^ (1 / (k : ℝ)) := by
        calc (n : ℝ) ^ (1 / 4 - ε) * γ
            < (n : ℝ) ^ (1 / 4 - ε) * (n : ℝ) ^ η_lo :=
              mul_lt_mul_of_pos_left hγ_lt_nη (Real.rpow_pos_of_pos (by linarith) _)
          _ = (n : ℝ) ^ ((1 / 4 - ε) + η_lo) := (Real.rpow_add (by linarith) _ _).symm
          _ = (n : ℝ) ^ (1 / (k : ℝ)) := by dsimp [η_lo]; ring_nf
      nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hn_le_X⟩, hbal_n, ⟨d, hd_div, hd_lo_ok, hd_hi_ok⟩⟩
  have hprod_inj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (Pwin.powersetCard k) := by
    intro T₁ hT₁ T₂ hT₂ h_eq
    dsimp at h_eq
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
    have h1 := (prod_primes_sqfree_and_primeFactors T₁ (fun p hp => (Finset.mem_filter.mp (hT₁.1 hp)).2)).2
    have h2 := (prod_primes_sqfree_and_primeFactors T₂ (fun p hp => (Finset.mem_filter.mp (hT₂.1 hp)).2)).2
    rw [← h1, ← h2, h_eq]
  have hcard_ge_choose : Pwin.card.choose k ≤
      ((Finset.Icc 1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n)).card := by
    rw [← Finset.card_powersetCard k Pwin]
    exact Finset.card_le_card_of_injOn _ hinj_good hprod_inj
  have hPwin_lo : c_int * Y / Real.log X ≤ (Pwin.card : ℝ) := by
    have hlogY : Real.log Y = (1 / (k : ℝ)) * Real.log X := Real.log_rpow hX_pos _
    calc c_int * Y / Real.log X
        = ((1 - γ⁻¹) / 2) * Y / Real.log Y := by
          dsimp [c_int]; rw [hlogY]; field_simp
      _ ≤ (Pwin.card : ℝ) := hwinX
  have hPwin_ge_2k : 2 * k ≤ Pwin.card := by
    have : ((2 * k : ℕ) : ℝ) ≤ (Pwin.card : ℝ) := hscX.trans hPwin_lo
    exact_mod_cast this
  have hsub_ge_half : (c_int / 2) * Y / Real.log X ≤ ((Pwin.card - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ Pwin.card)]
    have h_half_eq : (c_int / 2) * Y / Real.log X = (1 / 2) * (c_int * Y / Real.log X) := by ring
    have hk_le_half : (k : ℝ) ≤ (c_int / 2) * Y / Real.log X := by
      have : 2 * (k : ℝ) ≤ c_int * Y / Real.log X := by
        simpa [Nat.cast_mul] using hscX
      linarith
    linarith
  have hchoose_r : ((Pwin.card - k : ℕ) : ℝ) ^ k ≤ (Pwin.card.choose k : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast pow_sub_le_choose_mul_fact Pwin.card k
  have hYk_eq_X : Y ^ k = (X : ℝ) := by
    dsimp [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hfact_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  calc L * ((X : ℝ) / Real.log X ^ k)
      = ((c_int / 2) ^ k / (k.factorial : ℝ)) * (Y ^ k / Real.log X ^ k) := by
        rw [hYk_eq_X]
    _ = ((c_int / 2) * Y / Real.log X) ^ k / (k.factorial : ℝ) := by
        rw [div_pow ((c_int / 2) * Y), mul_pow (c_int / 2) Y]
        ring
    _ ≤ ((Pwin.card - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsub_ge_half k) hfact_pos.le
    _ ≤ (Pwin.card.choose k : ℝ) := (div_le_iff₀ hfact_pos).mpr hchoose_r
    _ ≤ count (fun n => Balanced a b n ∧ HasDivisor ε n) X := by
        rw [count_eq_card_filter]
        exact_mod_cast hcard_ge_choose

theorem main_from_pnt (hPNT : PNT_Hyp) :
    ∀ a b : ℝ, 0 < a → a < 1 → 1 < b →
      Tendsto (fun X : ℕ => count (Balanced a b) X * Real.log X / X) atTop (𝓝 1) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → bothOrders a b ε := by
  intro a b ha0 ha1 hb1
  exact ⟨conjunct1_proof hPNT ha0 ha1 hb1, fun ε hε0 hε14 => bothOrders_proof hPNT ha0 ha1 hb1 hε0 hε14⟩

end Gem2Mo334161Core


namespace Gem2Mo334161Final

open Filter Topology Finset BigOperators

private lemma wienerIkehara_impl : Gem2Mo334161PNT.WienerIkeharaHyp := by
  intro f A G hpos hf hcheby hG hG'
  obtain ⟨C, hC⟩ := hcheby
  exact h7_WI.WienerIkeharaTheorem' hpos
    (fun σ' hσ => (hf σ' hσ).congr fun n => h7_WI.nterm_eq_norm_term.symm)
    ⟨C, fun N => by simpa [h7_WI.cumsum, abs_of_nonneg (hpos _)] using hC N⟩ hG hG'

private lemma pnt_impl : Gem2Mo334161Core.PNT_Hyp := by
  have hu1 : IsUnit (0 : ZMod 1) := ⟨1, Subsingleton.elim _ _⟩
  have h_den0 := Gem2Mo334161PNT.pi_from_theta (fun p : ℕ => (p : ZMod 1) = 0) (by positivity)
    (Gem2Mo334161PNT.theta_ap wienerIkehara_impl (q := 1) (r := 0) hu1)
  simpa [Gem2Mo334161Core.PNT_Hyp, Subsingleton.elim _ (0 : ZMod 1)] using h_den0

end Gem2Mo334161Final

theorem OMA.solution : type_of% @OMA.S_mo_334161.main :=
  Gem2Mo334161Core.main_from_pnt Gem2Mo334161Final.pnt_impl
