import OMAStatements.S_oeis_a001101

-- Problem: A001101, the asymptotic growth of the Moran numbers.
-- Credit: @wzwzwz9394
/- The counting function is asymptotic to (2 log 10 / 3) X / (log X)^2.
   Inversion gives the constant 3 / (2 log 10). The proof stratifies by
   digit sum, treats the nine central frequencies by matching to complete
   digit blocks, and bounds the minor arcs using Vaughan's identity,
   weighted Fourier estimates, differencing and a carry count.

   Adapted dependency sections, licensed under Apache 2.0:
   https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5
   https://github.com/jyh/salt/tree/520c2ac8a6653427d746434001517b0e0d9d84f9
   Only the required parts are included. Imports, attributes and notation
   have been adjusted, with explicit arguments for the current toolchain.
   The AP estimate uses the ordinary Chebyshev bound.
   Background on digit sums: Drmota, Mauduit and Rivat, https://www.dmg.tuwien.ac.at/drmota/DMRcomp2.pdf
   The grouping of frequencies for the minor arcs was informed by
   https://github.com/lefttosolve2/open-math-agents/blob/691bc30d77ca1c749fffe7d0c127daec6f23e8a6/proofs/oeis-a397047.R1.H1.lean
   The variable-phase contraction and the estimates here are proved below. -/

-- PNT/PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean
section
open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']

theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics
end

-- PNT/PrimeNumberTheoremAnd/Sobolev.lean
section
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

lemma CS.field_ext {a b : CS n E} (h : ∀ t, a.toFun t = b.toFun t) : a = b := by
  cases a
  cases b
  congr
  exact funext h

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
  apply CS.field_ext; intro x ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  apply CS.field_ext; intro v ; by_cases hR : R = 0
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
end

-- PNT/PrimeNumberTheoremAnd/Fourier.lean
section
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

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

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

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end

-- PNT/PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
section
namespace Function

variable {α : Type*} [Zero α]

end Function
end

-- PNT/PrimeNumberTheoremAnd/SmoothExistence.lean
section
-- Adapted from AlexKontorovich/PrimeNumberTheoremAnd at 55270df807213fc3584523d09e0311d7dc073ff5.
-- This copy omits LeanArchitect documentation and unrelated incomplete decay lemmas.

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

end

-- PNT/PrimeNumberTheoremAnd/Wiener.lean
section
-- Adapted from AlexKontorovich/PrimeNumberTheoremAnd at 55270df807213fc3584523d09e0311d7dc073ff5.
-- This copy omits LeanArchitect documentation and unrelated incomplete decay lemmas.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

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

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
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
  dsimp [Real.fourierChar, Circle.exp]

  simp_rw [mul_smul_comm, ← smul_mul_assoc, integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  conv =>
    lhs
    enter [2]
    ext a
    erw [AddChar.coe_mk, Submonoid.mk_smul, smul_eq_mul]
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I + -↑u * (↑σ' - 1) = (1 - σ' - t * I) * u := calc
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
    exact ((continuous_FourierIntegral ψ).comp (continuous_id.div_const c)).aestronglyMeasurable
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
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma Finset.sum_shift_back' {E : Type*} [Ring E] {u : ℕ → E} :
    shift (cumsum u) = cumsum u + u := by
  ext n ; apply Finset.sum_shift_back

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

lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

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

lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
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

lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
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
  have l3 := (log_add_div_isBigO_log 1 hb).sq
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
    exact norm_lt_norm_of_nonneg _ _ (by positivity) (by simpa only [one_div] using one_div_le_one_div_of_le e1 e3)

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
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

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
  · ext x ; congr ; ext t
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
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
    · exact ((continuous_FourierIntegral ψ).comp (continuous_id.div_const (2 * π))).norm.aestronglyMeasurable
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

theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith

theorem WeakPNT_AP_prelim {q : ℕ} {a : ℕ} (hq : q ≥ 1) (ha : Nat.Coprime a q) (ha' : a < q) :
    ∃ G: ℂ → ℂ, (ContinuousOn G {s | 1 ≤ s.re}) ∧
    (Set.EqOn G (fun s ↦ LSeries (fun n ↦ if n % q = a then Λ n else 0) s - 1 /
      ((Nat.totient q) * (s - 1))) {s | 1 < s.re}) := by
  have : NeZero q := NeZero.of_pos hq
  have hG : ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧ Set.EqOn G
      (fun s ↦ LSeries (fun n ↦ if (n : ZMod q) = a then Λ n else 0) s - (q.totient : ℂ)⁻¹ / (s - 1)) {s | 1 < s.re} := by
    use vonMangoldt.LFunctionResidueClassAux (a : ZMod q), vonMangoldt.continuousOn_LFunctionResidueClassAux (q := q) (a := a)
    have := vonMangoldt.eqOn_LFunctionResidueClassAux ((ZMod.isUnit_iff_coprime a q).mpr ha)
    convert this using 6; split <;> simp_all
  convert hG using 6
  · simp [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha']
  · rw [inv_eq_one_div, div_div]

lemma summable_vonMangoldt_div_rpow {s : ℝ} (hs : 1 < s) : Summable (fun n ↦ Λ n / n ^ s) := by
  have h_log_bound : ∀ n : ℕ, (Λ n : ℝ) ≤ Real.log n := fun n ↦ vonMangoldt_le_log
  suffices h_log_sum : Summable fun n : ℕ ↦ Real.log n / (n : ℝ) ^ s by
    exact .of_nonneg_of_le (fun n ↦ div_nonneg vonMangoldt_nonneg (by positivity))
      (fun n ↦ div_le_div_of_nonneg_right (h_log_bound n) (by positivity)) h_log_sum
  have h_log_le_n_eps : ∀ ε > 0, ∃ C > 0, ∀ n : ℕ, n ≥ 2 → Real.log n / (n : ℝ) ^ s ≤ C * (n : ℝ) ^ (ε - s) := by
    intro ε hε_pos
    obtain ⟨C, hC_pos, hC⟩ : ∃ C > 0, ∀ n : ℕ, n ≥ 2 → Real.log n ≤ C * (n : ℝ) ^ ε := by
      refine ⟨1 / ε, by positivity, fun n hn ↦ ?_⟩
      have := log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) ^ ε)
      rw [log_rpow (by positivity)] at this
      nlinarith [rpow_pos_of_pos (by positivity : 0 < (n : ℝ)) ε, mul_div_cancel₀ 1 hε_pos.ne']
    refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
    rw [rpow_sub (by positivity)]
    exact le_trans (div_le_div_of_nonneg_right (hC n hn) (by positivity)) (by rw [div_eq_mul_inv]; ring_nf; norm_num)
  obtain ⟨C, _, hC⟩ : ∃ C > 0, ∀ n : ℕ, n ≥ 2 → Real.log n / (n : ℝ) ^ s ≤ C * (n : ℝ) ^ ((s - 1) / 2 - s) :=
    h_log_le_n_eps ((s - 1) / 2) (by linarith)
  rw [← summable_nat_add_iff 2]
  exact Summable.of_nonneg_of_le (fun n ↦ div_nonneg (log_nonneg (by norm_cast; omega))
    (rpow_nonneg (by positivity) _)) (fun n ↦ hC _ (by omega)) (Summable.mul_left _ <| by
      simpa using summable_nat_add_iff 2 |>.2 <| summable_nat_rpow.2 <| by linarith)

theorem WeakPNT_AP {q : ℕ} {a : ℕ} (hq : q ≥ 1) (ha : a.Coprime q) (ha' : a < q) :
    Tendsto (fun N ↦ cumsum (fun n ↦ if n % q = a then Λ n else 0) N / N) atTop (𝓝 (1 / q.totient)) := by
  have h_summable : ∀ s : ℝ, 1 < s → Summable (fun n ↦ (if n % q = a then Λ n else 0) / n ^ s) := by
    intro s hs
    refine .of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (summable_vonMangoldt_div_rpow hs)
    · split_ifs <;> positivity
    · split_ifs <;> norm_num; exact div_nonneg vonMangoldt_nonneg (by positivity)
  obtain ⟨G, hG₁, hG₂⟩ := WeakPNT_AP_prelim hq ha ha'
  convert WienerIkeharaTheorem' _ _ _ _ _ using 1
  · use G
  · intro n
    simp_all only [ge_iff_le, one_div, mul_inv_rev, Pi.ofNat_apply]
    split
    next h => subst h; simp_all only [vonMangoldt_nonneg]
    next h => simp_all only [le_refl]
  · intro σ' hσ'
    specialize h_summable σ' hσ'
    simp_all only [ge_iff_le, one_div, mul_inv_rev]
    convert h_summable using 1
    ext
    simp only [nterm, norm_real, norm_eq_abs]
    ring_nf
    split_ifs <;> simp [*, mul_comm]
  · obtain ⟨C,hC⟩ := vonMangoldt_cheby
    refine ⟨C, fun n => le_trans ?_ (hC n)⟩
    unfold cumsum
    apply Finset.sum_le_sum
    intro k hk
    by_cases h : k % q = a <;> simp [h]
  · assumption
  · convert hG₂ using 3
    · exact tsum_congr fun n ↦ by cases n <;> aesop
    · norm_num [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
end

-- Salt/Salt/LS/Vaughan.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.LS

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem sum_le_add_lt (P : ℕ) (s : Finset ℕ) (g : ℕ → ℝ) :
    (∑ c ∈ s.filter (· ≤ P), g c) + (∑ c ∈ s.filter (P < ·), g c) = ∑ c ∈ s, g c := by
  have h : s.filter (P < ·) = s.filter (fun c => ¬ c ≤ P) :=
    Finset.filter_congr (fun c _ => by rw [not_le])
  rw [h, Finset.sum_filter_add_sum_filter_not]

private noncomputable def vmLE (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun c => if c ≤ V then Λ c else 0, by simp⟩

@[simp] private theorem vmLE_apply (V c : ℕ) : vmLE V c = if c ≤ V then Λ c else 0 := rfl

private theorem mu_mul_vmLE_mul_zeta (V : ℕ) :
    (μ : ArithmeticFunction ℝ) * (vmLE V * ζ) = vmLE V := by
  rw [← mul_assoc, mul_comm (μ : ArithmeticFunction ℝ) (vmLE V), mul_assoc,
      coe_moebius_mul_coe_zeta, mul_one]

private theorem Tall_eq_zero {n : ℕ} (V : ℕ) (hn : V < n) :
    (∑ d ∈ n.divisors, (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c) = 0 := by
  have hconv : (∑ d ∈ n.divisors, (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c)
      = ((μ : ArithmeticFunction ℝ) * (vmLE V * ζ)) n := by
    rw [mul_apply,
        Nat.sum_divisorsAntidiagonal
          (fun a b => (μ : ArithmeticFunction ℝ) a * (vmLE V * ζ) b)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [coe_mul_zeta_apply, intCoe_apply, Finset.sum_filter]
    simp only [vmLE_apply]
  rw [hconv, mu_mul_vmLE_mul_zeta, vmLE_apply, if_neg (by omega)]

theorem vaughan {U V : ℕ} (_hU : 1 ≤ U) (_hV : 1 ≤ V) {n : ℕ} (hn : V < n) :
    Λ n
      = (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      - (∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
            (μ d : ℝ) * Λ c)
      + (∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
            (μ d : ℝ) * Λ c) := by

  have hfull : Λ n = ∑ d ∈ n.divisors, (μ d : ℝ) * ∑ c ∈ (n / d).divisors, Λ c := by
    conv_lhs => rw [← moebius_mul_log_eq_vonMangoldt, mul_apply]
    rw [Nat.sum_divisorsAntidiagonal
          (fun a b => (μ : ArithmeticFunction ℝ) a * ArithmeticFunction.log b)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [intCoe_apply, ArithmeticFunction.log_apply, ← ArithmeticFunction.vonMangoldt_sum]

  have hTall : (∑ d ∈ n.divisors, (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c) = 0 :=
    Tall_eq_zero V hn

  have hP1 : (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      = ∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * ∑ c ∈ (n / d).divisors, Λ c := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← ArithmeticFunction.vonMangoldt_sum]

  have hP2 : (∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
              (μ d : ℝ) * Λ c)
      = ∑ d ∈ n.divisors.filter (· ≤ U),
          (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
  have hP3 : (∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
              (μ d : ℝ) * Λ c)
      = ∑ d ∈ n.divisors.filter (U < ·),
          (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (V < ·), Λ c := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
  rw [hP1, hP2, hP3]

  have hbody : ∀ d ∈ n.divisors.filter (· ≤ U),
      (μ d : ℝ) * (∑ c ∈ (n / d).divisors, Λ c)
        - (μ d : ℝ) * (∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c)
      = (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (V < ·), Λ c := by
    intro d _
    rw [← mul_sub]
    congr 1
    rw [← sum_le_add_lt V ((n / d).divisors) (fun c => Λ c)]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hbody,
      sum_le_add_lt U n.divisors
        (fun d => (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (V < ·), Λ c)]

  rw [hfull]
  have hsplit : ∀ d ∈ n.divisors,
      (μ d : ℝ) * ∑ c ∈ (n / d).divisors, Λ c
      = (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c
        + (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (V < ·), Λ c := by
    intro d _
    rw [← mul_add, sum_le_add_lt V ((n / d).divisors) (fun c => Λ c)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hTall, zero_add]

theorem vaughan_sum {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (x : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x, (Λ n : ℂ) * f n)
      = (∑ n ∈ Finset.Ioc V x,
          ((∑ d ∈ n.divisors.filter (· ≤ U),
              (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n)
      - (∑ n ∈ Finset.Ioc V x,
          ((∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
              (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      + (∑ n ∈ Finset.Ioc V x,
          ((∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
              (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn' : V < n := (Finset.mem_Ioc.mp hn).1
  rw [vaughan hU hV hn']
  push_cast
  ring

end Salt.LS
end

-- Salt/Salt/LS/PsiDefs.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.LS

open ArithmeticFunction

end Salt.LS
end

-- Salt/Salt/LS/TypeSums.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.LS

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem reindex_core {V x : ℕ} (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x, ∑ d ∈ n.divisors.filter P, F n d)
      = ∑ d ∈ (Finset.Icc 1 x).filter P,
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x), F (d * m) d := by
  have hcomm : (∑ n ∈ Finset.Ioc V x, ∑ d ∈ n.divisors.filter P, F n d)
      = ∑ d ∈ (Finset.Icc 1 x).filter P,
          ∑ n ∈ (Finset.Ioc V x).filter (d ∣ ·), F n d := by
    apply Finset.sum_comm'
    intro n d
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hVn, hnx⟩, ⟨hdvd, _hn0⟩, hP⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdx : d ≤ x := le_trans (Nat.le_of_dvd (by omega) hdvd) hnx
      exact ⟨⟨⟨hVn, hnx⟩, hdvd⟩, ⟨⟨hdpos, hdx⟩, hP⟩⟩
    · rintro ⟨⟨⟨hVn, hnx⟩, hdvd⟩, ⟨_hd, hP⟩⟩
      exact ⟨⟨hVn, hnx⟩, ⟨hdvd, by omega⟩, hP⟩
  rw [hcomm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : 0 < d := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
  refine Finset.sum_nbij' (fun n => n / d) (fun m => d * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨hVn, hnx⟩, hdvd⟩ := hn
    have hdn : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1; omega
    · exact le_trans (Nat.div_le_self n d) hnx
    · rw [hdn]; exact hVn
    · rw [hdn]; exact hnx
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨_hm1, _hmx⟩, hV, hx⟩ := hm
    exact ⟨⟨hV, hx⟩, Dvd.intro m rfl⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro m _hm
    exact Nat.mul_div_cancel_left m hd1
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

private theorem reindex_core_all {V x : ℕ} (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x, ∑ d ∈ n.divisors, F n d)
      = ∑ d ∈ Finset.Icc 1 x,
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x), F (d * m) d := by
  simpa only [Finset.filter_true] using reindex_core (fun _ => True) F

private theorem abs_moebius_real_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast abs_moebius_le_one

noncomputable def typeICoeff (U V t : ℕ) : ℝ :=
  ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V), (μ d : ℝ) * Λ (t / d)

noncomputable def typeIIData (V m : ℕ) : ℝ :=
  ∑ c ∈ m.divisors.filter (V < ·), Λ c

theorem abs_typeICoeff_le (U V t : ℕ) : |typeICoeff U V t| ≤ Real.log t := by
  rw [typeICoeff]
  calc |∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V), (μ d : ℝ) * Λ (t / d)|
      ≤ ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V), |(μ d : ℝ) * Λ (t / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V), Λ (t / d) := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
        calc |(μ d : ℝ)| * Λ (t / d) ≤ 1 * Λ (t / d) :=
              mul_le_mul_of_nonneg_right (abs_moebius_real_le_one d) vonMangoldt_nonneg
          _ = Λ (t / d) := one_mul _
    _ ≤ ∑ d ∈ t.divisors, Λ (t / d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => vonMangoldt_nonneg)
    _ = ∑ c ∈ t.divisors, Λ c := Nat.sum_div_divisors t Λ
    _ = Real.log t := vonMangoldt_sum

theorem typeICoeff_eq_zero {U V t : ℕ} (h : U * V < t) : typeICoeff U V t = 0 := by
  rw [typeICoeff]
  apply Finset.sum_eq_zero
  intro d hd
  exfalso
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdvd, _⟩, hdU, htV⟩ := hd
  have ht : d * (t / d) = t := Nat.mul_div_cancel' hdvd
  have : t ≤ U * V := by
    calc t = d * (t / d) := ht.symm
      _ ≤ U * V := Nat.mul_le_mul hdU htV
  omega

theorem typeIIData_nonneg (V m : ℕ) : 0 ≤ typeIIData V m :=
  Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)

theorem typeIIData_le_log (V m : ℕ) : typeIIData V m ≤ Real.log m := by
  rw [typeIIData]
  calc ∑ c ∈ m.divisors.filter (V < ·), Λ c
      ≤ ∑ c ∈ m.divisors, Λ c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => vonMangoldt_nonneg)
    _ = Real.log m := vonMangoldt_sum

private noncomputable def muTr (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ≤ U then (μ d : ℝ) else 0, by simp⟩

@[simp] private theorem muTr_apply (U d : ℕ) : muTr U d = if d ≤ U then (μ d : ℝ) else 0 := rfl

private noncomputable def vmTr (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun c => if c ≤ V then Λ c else 0, by simp⟩

@[simp] private theorem vmTr_apply (V c : ℕ) : vmTr V c = if c ≤ V then Λ c else 0 := rfl

private theorem vmTr_mul_zeta_apply (V m : ℕ) :
    (vmTr V * ζ) m = ∑ c ∈ m.divisors.filter (· ≤ V), Λ c := by
  rw [coe_mul_zeta_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun c _ => rfl)

private theorem typeICoeff_eq (U V t : ℕ) : typeICoeff U V t = (muTr U * vmTr V) t := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => muTr U a * vmTr V b),
    typeICoeff, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [muTr_apply, vmTr_apply]
  split_ifs with h1 h2 h2 <;> simp_all

private theorem muTr_vmTr_zeta_apply (U V n : ℕ) :
    (muTr U * (vmTr V * ζ)) n
      = ∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
          (μ d : ℝ) * Λ c := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => muTr U a * (vmTr V * ζ) b),
    Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [muTr_apply, vmTr_mul_zeta_apply]
  split_ifs with h
  · rw [Finset.mul_sum]
  · rw [zero_mul]

private theorem sigma2_inner (U V n : ℕ) :
    (∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V), (μ d : ℝ) * Λ c)
      = ∑ t ∈ n.divisors, typeICoeff U V t := by
  rw [← muTr_vmTr_zeta_apply, ← mul_assoc, coe_mul_zeta_apply]
  exact Finset.sum_congr rfl (fun t _ => (typeICoeff_eq U V t).symm)

theorem typeI_one_eq {U V x : ℕ} (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (· ≤ U),
            (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n)
      = ∑ d ∈ (Finset.Icc 1 x).filter (· ≤ U), (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (Real.log ((m : ℕ) : ℝ) : ℂ) * f (d * m) := by
  have step : (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (· ≤ U),
            (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n)
      = ∑ n ∈ Finset.Ioc V x, ∑ d ∈ n.divisors.filter (· ≤ U),
          (((μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [step, reindex_core (· ≤ U)
      (fun n d => (((μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hd1 : 0 < d := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
  rw [Nat.mul_div_cancel_left m hd1]
  push_cast
  ring

theorem typeI_two_eq {U V x : ℕ} (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
            (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      = ∑ t ∈ Finset.Icc 1 x, (typeICoeff U V t : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < t * m ∧ t * m ≤ x), f (t * m) := by
  have step : (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
            (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      = ∑ n ∈ Finset.Ioc V x, ∑ t ∈ n.divisors, (typeICoeff U V t : ℂ) * f n := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [sigma2_inner, Complex.ofReal_sum, Finset.sum_mul]
  rw [step, reindex_core_all (fun n t => (typeICoeff U V t : ℂ) * f n)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.mul_sum]

theorem typeII_eq {U V x : ℕ} (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
            (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      = ∑ d ∈ Finset.Ioc U x, (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (typeIIData V m : ℂ) * f (d * m) := by
  have step : (∑ n ∈ Finset.Ioc V x,
        ((∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
            (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      = ∑ n ∈ Finset.Ioc V x, ∑ d ∈ n.divisors.filter (U < ·),
          (((μ d : ℝ) * typeIIData V (n / d) : ℝ) : ℂ) * f n := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hc : (∑ c ∈ (n / d).divisors.filter (V < ·), (μ d : ℝ) * Λ c)
        = (μ d : ℝ) * typeIIData V (n / d) := by
      rw [typeIIData, Finset.mul_sum]
    rw [hc]
  rw [step, reindex_core (U < ·) (fun n d => (((μ d : ℝ) * typeIIData V (n / d) : ℝ) : ℂ) * f n)]
  have hrange : (Finset.Icc 1 x).filter (U < ·) = Finset.Ioc U x := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hrange]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hd1 : 0 < d := by
    have := (Finset.mem_Ioc.mp hd).1; omega
  rw [Nat.mul_div_cancel_left m hd1]
  push_cast
  ring

theorem tail_decomp {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (x : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x, (Λ n : ℂ) * f n)
      = (∑ d ∈ (Finset.Icc 1 x).filter (· ≤ U), (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (Real.log ((m : ℕ) : ℝ) : ℂ) * f (d * m))
      - (∑ t ∈ Finset.Icc 1 x, (typeICoeff U V t : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < t * m ∧ t * m ≤ x), f (t * m))
      + (∑ d ∈ Finset.Ioc U x, (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (typeIIData V m : ℂ) * f (d * m)) := by
  rw [vaughan_sum hU hV x f, typeI_one_eq, typeI_two_eq, typeII_eq]

end Salt.LS
end

-- Salt/Salt/LS/Dist.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.LS

noncomputable def dist₁ (x y : ℝ) : ℝ := |x - y - round (x - y)|

@[simp]
theorem dist₁_self (x : ℝ) : dist₁ x x = 0 := by simp [dist₁]

theorem dist₁_nonneg (x y : ℝ) : 0 ≤ dist₁ x y := abs_nonneg _

theorem dist₁_le_half (x y : ℝ) : dist₁ x y ≤ 1 / 2 := abs_sub_round (x - y)

theorem dist₁_le_abs (x y : ℝ) : dist₁ x y ≤ |x - y| := by
  unfold dist₁
  simpa using round_le (x - y) 0

theorem dist₁_comm (x y : ℝ) : dist₁ x y = dist₁ y x := by
  have h1 : dist₁ x y ≤ dist₁ y x := by
    have := round_le (x - y) (-round (y - x))
    have he : x - y - ((-round (y - x) : ℤ) : ℝ) = -(y - x - round (y - x)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  have h2 : dist₁ y x ≤ dist₁ x y := by
    have := round_le (y - x) (-round (x - y))
    have he : y - x - ((-round (x - y) : ℤ) : ℝ) = -(x - y - round (x - y)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  exact le_antisymm h1 h2

theorem dist₁_triangle (x y z : ℝ) : dist₁ x z ≤ dist₁ x y + dist₁ y z := by
  unfold dist₁
  have h1 : |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| :=
    round_le (x - z) (round (x - y) + round (y - z))
  have h2 : x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)
      = (x - y - round (x - y)) + (y - z - round (y - z)) := by push_cast; ring
  calc |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| := h1
    _ = |(x - y - round (x - y)) + (y - z - round (y - z))| := by rw [h2]
    _ ≤ |x - y - round (x - y)| + |y - z - round (y - z)| := abs_add_le _ _

end Salt.LS
end

-- Salt/Salt/LS/Spacing.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.LS

open scoped BigOperators
open MeasureTheory intervalIntegral Set

theorem dist₁_le_sub_int (x y : ℝ) (k : ℤ) : dist₁ x y ≤ |x - y - (k : ℝ)| := by
  unfold dist₁
  exact round_le (x - y) k

end Salt.LS
end

-- Salt/Salt/ExpSum/Basic.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.ExpSum

open Finset
open scoped ComplexConjugate

noncomputable def eR (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

@[simp] lemma norm_eR (x : ℝ) : ‖eR x‖ = 1 := by
  have h : eR x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    rw [eR]; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eR_add (x y : ℝ) : eR (x + y) = eR x * eR y := by
  rw [eR, eR, eR, ← Complex.exp_add]; congr 1; push_cast; ring

lemma eR_neg (x : ℝ) : eR (-x) = (eR x)⁻¹ := by
  rw [eR, eR, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma conj_eR (x : ℝ) : conj (eR x) = eR (-x) := by
  rw [eR_neg]; exact (Complex.inv_eq_conj (norm_eR x)).symm

lemma eR_mul_conj (x y : ℝ) : eR x * conj (eR y) = eR (x - y) := by
  rw [conj_eR, ← eR_add, ← sub_eq_add_neg]

end Salt.ExpSum
end

-- Salt/Salt/ExpSum/Kusmin.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.ExpSum

open Real Finset

noncomputable def eK (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

@[simp] lemma eK_norm (x : ℝ) : ‖eK x‖ = 1 := by
  simp only [eK]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eK_add_intCast (x : ℝ) (k : ℤ) : eK (x + (k : ℝ)) = eK x := by
  have h : (((2 * π * (x + (k : ℝ))) : ℝ) : ℂ) * Complex.I
      = (((2 * π * x : ℝ)) : ℂ) * Complex.I + (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast; ring
  simp only [eK, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eK_eq (s : ℝ) :
    eK s = (Real.cos (2 * π * s) : ℂ) + (Real.sin (2 * π * s) : ℂ) * Complex.I := by
  simp only [eK, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma eK_re (s : ℝ) : (eK s).re = Real.cos (2 * π * s) := by
  rw [eK_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

lemma eK_im (s : ℝ) : (eK s).im = Real.sin (2 * π * s) := by
  rw [eK_eq]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

lemma one_sub_eK_re (s : ℝ) : (1 - eK s).re = 2 * Real.sin (π * s) ^ 2 := by
  have h1 : (1 - eK s).re = 1 - Real.cos (2 * π * s) := by simp [eK_re]
  rw [h1, show (2 : ℝ) * π * s = 2 * (π * s) by ring, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (π * s)]

lemma one_sub_eK_im (s : ℝ) : (1 - eK s).im = -(2 * Real.sin (π * s) * Real.cos (π * s)) := by
  have h1 : (1 - eK s).im = -Real.sin (2 * π * s) := by simp [eK_im]
  rw [h1, show (2 : ℝ) * π * s = 2 * (π * s) by ring, Real.sin_two_mul]

lemma normSq_one_sub_eK (s : ℝ) : Complex.normSq (1 - eK s) = 4 * Real.sin (π * s) ^ 2 := by
  rw [Complex.normSq_apply, one_sub_eK_re, one_sub_eK_im]
  nlinarith [Real.sin_sq_add_cos_sq (π * s)]

lemma norm_one_sub_eK (s : ℝ) : ‖1 - eK s‖ = 2 * |Real.sin (π * s)| := by
  rw [Complex.norm_def, normSq_one_sub_eK]
  rw [show (4 : ℝ) * Real.sin (π * s) ^ 2 = (2 * |Real.sin (π * s)|) ^ 2 by
        rw [mul_pow]; rw [sq_abs]; ring]
  exact Real.sqrt_sq (by positivity)

end Salt.ExpSum
end

-- Salt/Salt/MR/MinorArcVaughan.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.MR

open Finset ArithmeticFunction Salt.LS Salt.ExpSum
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem eK_eq_eR (x : ℝ) : eK x = eR x := by
  rw [eK, eR]
  congr 1
  push_cast
  ring

theorem norm_one_sub_eR (s : ℝ) : ‖1 - eR s‖ = 2 * |Real.sin (Real.pi * s)| := by
  rw [← eK_eq_eR]; exact norm_one_sub_eK s

theorem eR_add_intCast (x : ℝ) (k : ℤ) : eR (x + (k : ℝ)) = eR x := by
  rw [← eK_eq_eR, ← eK_eq_eR]; exact eK_add_intCast x k

theorem eR_mul_natCast (θ : ℝ) (m : ℕ) : eR (θ * m) = eR θ ^ m := by
  induction m with
  | zero => simp [eR]
  | succ n ih =>
      have hcast : θ * ((n + 1 : ℕ) : ℝ) = θ * n + θ := by push_cast; ring
      rw [hcast, eR_add, ih, pow_succ]

theorem dist₁_eq_sub_zero (x y : ℝ) : dist₁ x y = dist₁ (x - y) 0 := by
  simp only [dist₁, sub_zero]

theorem abs_sin_pi_mul_add_intCast (x : ℝ) (k : ℤ) :
    |Real.sin (Real.pi * (x + (k : ℝ)))| = |Real.sin (Real.pi * x)| := by
  have h1 := norm_one_sub_eR (x + (k : ℝ))
  have h2 := norm_one_sub_eR x
  rw [eR_add_intCast, h2] at h1
  linarith

theorem two_mul_dist₁_le_abs_sin (θ : ℝ) : 2 * dist₁ θ 0 ≤ |Real.sin (Real.pi * θ)| := by
  have hkey : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 2 * t ≤ Real.sin (Real.pi * t) := by
    intro t ht0 ht1
    have hjordan := Real.mul_le_sin (x := Real.pi * t) (by positivity)
      (by nlinarith only [ht1, Real.pi_pos])
    have hid : 2 / Real.pi * (Real.pi * t) = 2 * t := by
      field_simp
    linarith
  have hd : dist₁ θ 0 = |θ - (round θ : ℝ)| := by simp only [dist₁, sub_zero]
  have habs : |θ - (round θ : ℝ)| ≤ 1 / 2 := abs_sub_round θ
  have h1 : 2 * |θ - (round θ : ℝ)| ≤ Real.sin (Real.pi * |θ - (round θ : ℝ)|) :=
    hkey _ (abs_nonneg _) habs
  have h2 : Real.sin (Real.pi * |θ - (round θ : ℝ)|)
      ≤ |Real.sin (Real.pi * (θ - (round θ : ℝ)))| := by
    rcases abs_cases (θ - (round θ : ℝ)) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]; exact le_abs_self _
    · rw [he, show Real.pi * (-(θ - (round θ : ℝ))) = -(Real.pi * (θ - (round θ : ℝ))) by ring,
        Real.sin_neg]
      exact neg_le_abs _
  have h3 : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * (θ - (round θ : ℝ)))| := by
    have := abs_sin_pi_mul_add_intCast (θ - (round θ : ℝ)) (round θ)
    rwa [show θ - (round θ : ℝ) + (round θ : ℝ) = θ by ring] at this
  rw [hd, h3]
  linarith

theorem inv_le_dist₁_intCast_div {t : ℤ} {q : ℕ} (hq : 0 < q) (h : ¬ ((q : ℤ) ∣ t)) :
    1 / (q : ℝ) ≤ dist₁ ((t : ℝ) / (q : ℝ)) 0 := by
  have hQ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hd : dist₁ ((t : ℝ) / (q : ℝ)) 0
      = |(t : ℝ) / (q : ℝ) - (round ((t : ℝ) / (q : ℝ)) : ℝ)| := by
    simp only [dist₁, sub_zero]
  set j : ℤ := round ((t : ℝ) / (q : ℝ)) with hj
  have hne : t - j * (q : ℤ) ≠ 0 := by
    intro hz
    exact h ⟨j, by linear_combination hz⟩
  have h1 : (1 : ℝ) ≤ |(t : ℝ) - (j : ℝ) * (q : ℝ)| := by
    have hz := Int.one_le_abs hne
    have hz' : ((1 : ℤ) : ℝ) ≤ ((|t - j * (q : ℤ)| : ℤ) : ℝ) := by exact_mod_cast hz
    rw [Int.cast_abs] at hz'
    push_cast at hz'
    exact hz'
  rw [hd, show (t : ℝ) / (q : ℝ) - (j : ℝ) = ((t : ℝ) - (j : ℝ) * (q : ℝ)) / (q : ℝ) by
    field_simp, abs_div, abs_of_pos hQ]
  gcongr

theorem vaughan_expSum {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (x : ℕ) (α : ℝ) :
    (∑ n ∈ Finset.Ioc V x, (Λ n : ℂ) * eR (α * (n : ℝ)))
      = (∑ d ∈ (Finset.Icc 1 x).filter (· ≤ U), (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (Real.log ((m : ℕ) : ℝ) : ℂ) * eR (α * ((d * m : ℕ) : ℝ)))
      - (∑ t ∈ Finset.Icc 1 x, (typeICoeff U V t : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < t * m ∧ t * m ≤ x),
            eR (α * ((t * m : ℕ) : ℝ)))
      + (∑ d ∈ Finset.Ioc U x, (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (typeIIData V m : ℂ) * eR (α * ((d * m : ℕ) : ℝ))) :=
  Salt.LS.tail_decomp hU hV x (fun n => eR (α * (n : ℝ)))

theorem norm_moebius_le (d : ℕ) : ‖((μ d : ℤ) : ℂ)‖ ≤ 1 := by
  have hcast : ((μ d : ℤ) : ℂ) = ((((μ d : ℤ) : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  calc |((μ d : ℤ) : ℝ)| = ((|(μ d : ℤ)| : ℤ) : ℝ) := by rw [Int.cast_abs]
    _ ≤ ((1 : ℤ) : ℝ) := by exact_mod_cast abs_moebius_le_one
    _ = 1 := by norm_num

theorem norm_typeICoeff_le (U V t : ℕ) : ‖((typeICoeff U V t : ℝ) : ℂ)‖ ≤ Real.log t := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_typeICoeff_le U V t

theorem norm_typeIIData_le (V m : ℕ) : ‖((typeIIData V m : ℝ) : ℂ)‖ ≤ Real.log m := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (typeIIData_nonneg V m)]
  exact typeIIData_le_log V m

theorem geom_phase_card_bound (θ : ℝ) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    ‖∑ m ∈ Finset.Ioc M₁ M₂, eR (θ * (m : ℝ))‖ ≤ (M₂ : ℝ) - (M₁ : ℝ) := by
  calc ‖∑ m ∈ Finset.Ioc M₁ M₂, eR (θ * (m : ℝ))‖
      ≤ ∑ m ∈ Finset.Ioc M₁ M₂, ‖eR (θ * (m : ℝ))‖ := norm_sum_le _ _
    _ = (M₂ : ℝ) - (M₁ : ℝ) := by
        simp only [norm_eR, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub h]

theorem geom_phase_dist_bound (θ : ℝ) (M₁ M₂ : ℕ) (hθ : dist₁ θ 0 ≠ 0) :
    ‖∑ m ∈ Finset.Ioc M₁ M₂, eR (θ * (m : ℝ))‖ ≤ 1 / (2 * dist₁ θ 0) := by
  have hd0 : 0 < dist₁ θ 0 := lt_of_le_of_ne (dist₁_nonneg θ 0) (Ne.symm hθ)
  have hsin : 4 * dist₁ θ 0 ≤ ‖1 - eR θ‖ := by
    rw [norm_one_sub_eR]; linarith [two_mul_dist₁_le_abs_sin θ]
  have hz1 : eR θ ≠ 1 := by
    intro hz
    rw [hz] at hsin
    simp only [sub_self, norm_zero] at hsin
    linarith
  have hsum : ∑ m ∈ Finset.Ioc M₁ M₂, eR (θ * (m : ℝ))
      = eR θ ^ (M₁ + 1) * ∑ i ∈ Finset.range (M₂ - M₁), eR θ ^ i := by
    have hIoc : Finset.Ioc M₁ M₂ = Finset.Ico (M₁ + 1) (M₂ + 1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_Ico_eq_sum_range]
    rw [show M₂ + 1 - (M₁ + 1) = M₂ - M₁ by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [eR_mul_natCast, ← pow_add]
  rw [hsum, norm_mul, norm_pow, norm_eR, one_pow, one_mul, geom_sum_eq hz1, norm_div,
    norm_sub_rev (eR θ) 1]
  have h2 : ‖eR θ ^ (M₂ - M₁) - 1‖ ≤ 2 := by
    calc ‖eR θ ^ (M₂ - M₁) - 1‖ ≤ ‖eR θ ^ (M₂ - M₁)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eR, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  have hstep : ‖eR θ ^ (M₂ - M₁) - 1‖ * (2 * dist₁ θ 0) ≤ 2 * (2 * dist₁ θ 0) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith

noncomputable def minTerm (Y t : ℝ) : ℝ := if t = 0 then Y else min Y (1 / (2 * t))

theorem minTerm_le_left (Y t : ℝ) : minTerm Y t ≤ Y := by
  unfold minTerm; split
  · exact le_rfl
  · exact min_le_left _ _

theorem minTerm_le_inv {t : ℝ} (Y : ℝ) (ht : t ≠ 0) : minTerm Y t ≤ 1 / (2 * t) := by
  unfold minTerm; rw [if_neg ht]; exact min_le_right _ _

theorem minTerm_nonneg {Y t : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) : 0 ≤ minTerm Y t := by
  unfold minTerm; split
  · exact hY
  · rename_i h
    exact le_min hY (by positivity)

theorem minTerm_mono_left {Y Y' t : ℝ} (h : Y ≤ Y') : minTerm Y t ≤ minTerm Y' t := by
  unfold minTerm; split
  · exact h
  · exact min_le_min h le_rfl

theorem geom_phase_bound (θ : ℝ) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    ‖∑ m ∈ Finset.Ioc M₁ M₂, eR (θ * (m : ℝ))‖
      ≤ minTerm ((M₂ : ℝ) - (M₁ : ℝ)) (dist₁ θ 0) := by
  unfold minTerm
  by_cases ht : dist₁ θ 0 = 0
  · rw [if_pos ht]; exact geom_phase_card_bound θ h
  · rw [if_neg ht]
    exact le_min (geom_phase_card_bound θ h) (geom_phase_dist_bound θ M₁ M₂ ht)

noncomputable def blockExc (α : ℝ) (q M : ℕ) (u : ℝ) : Finset ℕ :=
  (Finset.Ioc M (M + q)).filter (fun n => dist₁ ((n : ℝ) * α) u ≤ 1 / (2 * (q : ℝ)))

theorem sum_range_inv_succ_le (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  have hcast : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) := by
    rw [harmonic]
    push_cast
    simp [one_div]
  rwa [hcast] at h

theorem minsum_residue_count {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q)
    (hc : c ≤ 2) (hcop : Int.gcd a (q : ℤ) = 1)
    (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2) (M : ℕ) (u : ℝ) :
    (blockExc α q M u).card ≤ 6 := by
  have hQ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hc0 : 0 ≤ c := by
    by_contra hcon
    push Not at hcon
    have hneg : c / (q : ℝ) ^ 2 < 0 := div_neg_of_neg_of_pos hcon (by positivity)
    linarith [abs_nonneg (α - (a : ℝ) / (q : ℝ)), happ]
  set v : ℝ := u - (M : ℝ) * α with hv
  set L : ℤ := ⌈(q : ℝ) * v - 5 / 2⌉ with hL

  set W : ℕ → ℤ := fun n =>
    a * ((n - M : ℕ) : ℤ)
      - (q : ℤ) * round (((a * ((n - M : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ) - v) with hW
  have hcard : (Finset.Icc L (L + 5)).card = 6 := by
    rw [Int.card_Icc, show L + 5 + 1 - L = 6 by ring]
    rfl

  have hkey : ∀ n ∈ blockExc α q M u, |((W n : ℤ) : ℝ) - (q : ℝ) * v| ≤ 5 / 2 := by
    intro n hn
    simp only [blockExc, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
    have hmn : (n : ℝ) = (M : ℝ) + ((n - M : ℕ) : ℝ) := by
      have hsplit : (n - M : ℕ) + M = n := by omega
      calc (n : ℝ) = (((n - M : ℕ) + M : ℕ) : ℝ) := by rw [hsplit]
        _ = (M : ℝ) + ((n - M : ℕ) : ℝ) := by push_cast; ring
    have hmq : ((n - M : ℕ) : ℝ) ≤ (q : ℝ) := by
      have : (n - M : ℕ) ≤ q := by omega
      exact_mod_cast this
    have hmnn : (0 : ℝ) ≤ ((n - M : ℕ) : ℝ) := by positivity

    have hphase : (n : ℝ) * α - u = ((n - M : ℕ) : ℝ) * α - v := by rw [hmn, hv]; ring
    have hdelta : |((n - M : ℕ) : ℝ) * (α - (a : ℝ) / (q : ℝ))| ≤ c / (q : ℝ) := by
      rw [abs_mul, abs_of_nonneg hmnn]
      calc ((n - M : ℕ) : ℝ) * |α - (a : ℝ) / (q : ℝ)| ≤ (q : ℝ) * (c / (q : ℝ) ^ 2) :=
            mul_le_mul hmq happ (abs_nonneg _) (le_of_lt hQ)
        _ = c / (q : ℝ) := by field_simp

    have hx : dist₁ ((((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v) 0
        ≤ 5 / (2 * (q : ℝ)) := by
      have hstep1 := dist₁_triangle ((((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v)
        (((n - M : ℕ) : ℝ) * α - v) 0
      have hstep2 : dist₁ ((((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v)
          (((n - M : ℕ) : ℝ) * α - v) ≤ c / (q : ℝ) := by
        refine le_trans (dist₁_le_abs _ _) ?_
        have hrw : (((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v
            - (((n - M : ℕ) : ℝ) * α - v)
            = -(((n - M : ℕ) : ℝ) * (α - (a : ℝ) / (q : ℝ))) := by
          push_cast
          field_simp
          ring
        rw [hrw, abs_neg]
        exact hdelta
      have hstep3 : dist₁ (((n - M : ℕ) : ℝ) * α - v) 0 ≤ 1 / (2 * (q : ℝ)) := by
        rw [← hphase, ← dist₁_eq_sub_zero]
        exact hn3
      have hcq : c / (q : ℝ) ≤ 2 / (q : ℝ) := by gcongr
      have harith : 2 / (q : ℝ) + 1 / (2 * (q : ℝ)) = 5 / (2 * (q : ℝ)) := by
        field_simp; ring
      linarith
    simp only [dist₁, sub_zero] at hx
    have hmul : |(((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ)
        - (q : ℝ) * ((round ((((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v) : ℤ) : ℝ)
        - (q : ℝ) * v| ≤ 5 / 2 := by
      have hexp : (((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ)
          - (q : ℝ) * ((round ((((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v) : ℤ) : ℝ)
          - (q : ℝ) * v
          = (q : ℝ) * ((((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v
              - ((round ((((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v) : ℤ) : ℝ)) := by
        field_simp
        ring
      rw [hexp, abs_mul, abs_of_pos hQ]
      calc (q : ℝ) * |(((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v
              - ((round ((((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v) : ℤ) : ℝ)|
          ≤ (q : ℝ) * (5 / (2 * (q : ℝ))) := by
            exact mul_le_mul_of_nonneg_left hx (le_of_lt hQ)
        _ = 5 / 2 := by field_simp
    have hgoal : ((W n : ℤ) : ℝ)
        = (((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ)
          - (q : ℝ) * ((round ((((a * ((n - M : ℕ) : ℤ) : ℤ)) : ℝ) / (q : ℝ) - v) : ℤ) : ℝ) := by
      simp only [hW]
      push_cast
      ring
    rw [hgoal]
    exact hmul
  refine le_trans (Finset.card_le_card_of_injOn W ?_ ?_) (le_of_eq hcard)
  ·
    intro n hn
    rw [Finset.mem_coe] at hn
    have hb := hkey n hn
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hlow : (q : ℝ) * v - 5 / 2 ≤ ((W n : ℤ) : ℝ) := by
      rw [abs_le] at hb; linarith [hb.1]
    have hhigh : ((W n : ℤ) : ℝ) ≤ (q : ℝ) * v + 5 / 2 := by
      rw [abs_le] at hb; linarith [hb.2]
    constructor
    · exact Int.ceil_le.mpr hlow
    · have hLge : (q : ℝ) * v - 5 / 2 ≤ (L : ℝ) := Int.le_ceil _
      have : ((W n : ℤ) : ℝ) ≤ ((L + 5 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  ·
    intro n hn n' hn' heq
    rw [Finset.mem_coe] at hn hn'
    simp only [blockExc, Finset.mem_filter, Finset.mem_Ioc] at hn hn'
    obtain ⟨⟨hn1, hn2⟩, -⟩ := hn
    obtain ⟨⟨hn1', hn2'⟩, -⟩ := hn'

    have hdvd : (q : ℤ) ∣ a * (((n - M : ℕ) : ℤ) - ((n' - M : ℕ) : ℤ)) := by
      simp only [hW] at heq
      refine ⟨round (((a * ((n - M : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ) - v)
        - round (((a * ((n' - M : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ) - v), ?_⟩
      linear_combination heq
    have hcop' : IsCoprime ((q : ℤ)) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
    have hdvd' : (q : ℤ) ∣ (((n - M : ℕ) : ℤ) - ((n' - M : ℕ) : ℤ)) := by
      exact hcop'.dvd_of_dvd_mul_left hdvd
    have hlt : |(((n - M : ℕ) : ℤ) - ((n' - M : ℕ) : ℤ))| < (q : ℤ) := by
      rw [abs_lt]
      omega
    have hzero := Int.eq_zero_of_abs_lt_dvd hdvd' hlt
    omega

theorem minsum_block_core {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q)
    (hc : c ≤ 2) (hcop : Int.gcd a (q : ℤ) = 1)
    (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2) (M : ℕ)
    (Y : ℕ → ℝ) (hY : ∀ n, 0 ≤ Y n) :
    ∑ n ∈ Finset.Ioc M (M + q), minTerm (Y n) (dist₁ ((n : ℝ) * α) 0)
      ≤ (∑ n ∈ blockExc α q M 0, Y n) + 12 * (q : ℝ) * (1 + Real.log q) := by
  have hQ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set f : ℕ → ℝ := fun n => minTerm (Y n) (dist₁ ((n : ℝ) * α) 0) with hf
  set g : ℕ → ℕ := fun n => (round ((q : ℝ) * dist₁ ((n : ℝ) * α) 0)).toNat with hg

  have hgmaps : ∀ n ∈ Finset.Ioc M (M + q), g n ∈ Finset.range (q + 1) := by
    intro n _
    simp only [hg, Finset.mem_range]
    have hle : dist₁ ((n : ℝ) * α) 0 ≤ 1 / 2 := dist₁_le_half _ _
    have hnn : (0 : ℝ) ≤ dist₁ ((n : ℝ) * α) 0 := dist₁_nonneg _ _
    have hbound : round ((q : ℝ) * dist₁ ((n : ℝ) * α) 0) ≤ (q : ℤ) := by
      rw [round_eq]
      refine Int.lt_add_one_iff.mp (Int.floor_lt.mpr ?_)
      push_cast
      nlinarith only [hle, hQ, (Nat.cast_nonneg _ : 0 ≤ ↑q)]
    have hcast := Int.toNat_le.mpr hbound
    omega

  have hband : ∀ n j : ℕ, g n = j →
      |(q : ℝ) * dist₁ ((n : ℝ) * α) 0 - (j : ℝ)| ≤ 1 / 2 := by
    intro n j hj
    have hnn : (0 : ℝ) ≤ (q : ℝ) * dist₁ ((n : ℝ) * α) 0 := by
      have := dist₁_nonneg ((n : ℝ) * α) 0; positivity
    have hround0 : 0 ≤ round ((q : ℝ) * dist₁ ((n : ℝ) * α) 0) := by
      rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith)
    have hjeq : round ((q : ℝ) * dist₁ ((n : ℝ) * α) 0) = (j : ℤ) := by
      simp only [hg] at hj
      omega
    have hab := abs_sub_round ((q : ℝ) * dist₁ ((n : ℝ) * α) 0)
    rw [hjeq] at hab
    push_cast at hab
    exact hab

  have hzero : ∑ n ∈ (Finset.Ioc M (M + q)).filter (fun n => g n = 0), f n
      ≤ ∑ n ∈ blockExc α q M 0, Y n := by
    refine le_trans (Finset.sum_le_sum (fun n _ => minTerm_le_left (Y n) _)) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hY n)
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨hnI, hn0⟩ := hn
    have hb := hband n 0 hn0
    simp only [Nat.cast_zero, sub_zero] at hb
    simp only [blockExc, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨hnI, ?_⟩
    have hnn : (0 : ℝ) ≤ dist₁ ((n : ℝ) * α) 0 := dist₁_nonneg _ _
    rw [abs_of_nonneg (by positivity)] at hb
    rw [le_div_iff₀ (by positivity)]
    linarith

  have hfibcard : ∀ i : ℕ,
      ((Finset.Ioc M (M + q)).filter (fun n => g n = i + 1)).card ≤ 12 := by
    intro i
    have hsub : (Finset.Ioc M (M + q)).filter (fun n => g n = i + 1)
        ⊆ blockExc α q M (((i : ℝ) + 1) / (q : ℝ))
          ∪ blockExc α q M (-(((i : ℝ) + 1) / (q : ℝ))) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨hnI, hj⟩ := hn
      have hb := hband n (i + 1) hj
      push_cast at hb
      have hdist : |dist₁ ((n : ℝ) * α) 0 - ((i : ℝ) + 1) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
        have hrw : dist₁ ((n : ℝ) * α) 0 - ((i : ℝ) + 1) / (q : ℝ)
            = ((q : ℝ) * dist₁ ((n : ℝ) * α) 0 - ((i : ℝ) + 1)) / (q : ℝ) := by
          field_simp
        rw [hrw, abs_div, abs_of_pos hQ, div_le_div_iff₀ hQ (by positivity)]
        nlinarith only [hb, (Nat.cast_nonneg _ : 0 ≤ ↑q)]
      have hdr : dist₁ ((n : ℝ) * α) 0 = |(n : ℝ) * α - (round ((n : ℝ) * α) : ℝ)| := by
        simp only [dist₁, sub_zero]
      rcases le_or_gt 0 ((n : ℝ) * α - (round ((n : ℝ) * α) : ℝ)) with hpos | hneg
      · refine Finset.mem_union_left _ ?_
        simp only [blockExc, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨hnI, ?_⟩
        refine le_trans
          (dist₁_le_sub_int ((n : ℝ) * α) (((i : ℝ) + 1) / (q : ℝ)) (round ((n : ℝ) * α))) ?_
        rw [show (n : ℝ) * α - ((i : ℝ) + 1) / (q : ℝ) - (round ((n : ℝ) * α) : ℝ)
            = ((n : ℝ) * α - (round ((n : ℝ) * α) : ℝ)) - ((i : ℝ) + 1) / (q : ℝ) by ring]
        rwa [hdr, abs_of_nonneg hpos] at hdist
      · refine Finset.mem_union_right _ ?_
        simp only [blockExc, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨hnI, ?_⟩
        refine le_trans
          (dist₁_le_sub_int ((n : ℝ) * α) (-(((i : ℝ) + 1) / (q : ℝ))) (round ((n : ℝ) * α))) ?_
        rw [show (n : ℝ) * α - -(((i : ℝ) + 1) / (q : ℝ)) - (round ((n : ℝ) * α) : ℝ)
            = -((-((n : ℝ) * α - (round ((n : ℝ) * α) : ℝ))) - ((i : ℝ) + 1) / (q : ℝ)) by ring,
          abs_neg]
        rwa [hdr, abs_of_neg hneg] at hdist
    calc ((Finset.Ioc M (M + q)).filter (fun n => g n = i + 1)).card
        ≤ (blockExc α q M (((i : ℝ) + 1) / (q : ℝ))
            ∪ blockExc α q M (-(((i : ℝ) + 1) / (q : ℝ)))).card := Finset.card_le_card hsub
      _ ≤ (blockExc α q M (((i : ℝ) + 1) / (q : ℝ))).card
            + (blockExc α q M (-(((i : ℝ) + 1) / (q : ℝ)))).card := Finset.card_union_le _ _
      _ ≤ 6 + 6 := add_le_add (minsum_residue_count hq hc hcop happ M _)
            (minsum_residue_count hq hc hcop happ M _)
  have hfibsum : ∀ i : ℕ,
      ∑ n ∈ (Finset.Ioc M (M + q)).filter (fun n => g n = i + 1), f n
        ≤ 12 * ((q : ℝ) / ((i : ℝ) + 1)) := by
    intro i
    have hterm : ∀ n ∈ (Finset.Ioc M (M + q)).filter (fun n => g n = i + 1),
        f n ≤ (q : ℝ) / ((i : ℝ) + 1) := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      have hb := hband n (i + 1) hn.2
      push_cast at hb
      rw [abs_le] at hb
      have hdlow : ((i : ℝ) + 1) / (2 * (q : ℝ)) ≤ dist₁ ((n : ℝ) * α) 0 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hb, (Nat.cast_nonneg _ : 0 ≤ ↑i)]
      have hdpos : 0 < dist₁ ((n : ℝ) * α) 0 :=
        lt_of_lt_of_le (by positivity) hdlow
      calc f n ≤ 1 / (2 * dist₁ ((n : ℝ) * α) 0) := minTerm_le_inv _ (ne_of_gt hdpos)
        _ ≤ (q : ℝ) / ((i : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith only [hb, (Nat.cast_nonneg _ : 0 ≤ ↑i)]
    have hcnt : (((Finset.Ioc M (M + q)).filter (fun n => g n = i + 1)).card : ℝ) ≤ 12 := by
      exact_mod_cast hfibcard i
    calc ∑ n ∈ (Finset.Ioc M (M + q)).filter (fun n => g n = i + 1), f n
        ≤ ((Finset.Ioc M (M + q)).filter (fun n => g n = i + 1)).card
            • ((q : ℝ) / ((i : ℝ) + 1)) := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = (((Finset.Ioc M (M + q)).filter (fun n => g n = i + 1)).card : ℝ)
            * ((q : ℝ) / ((i : ℝ) + 1)) := by rw [nsmul_eq_mul]
      _ ≤ 12 * ((q : ℝ) / ((i : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
  rw [← Finset.sum_fiberwise_of_maps_to hgmaps f, Finset.sum_range_succ']
  have hsum1 : ∑ i ∈ Finset.range q,
      (∑ n ∈ (Finset.Ioc M (M + q)).filter (fun n => g n = i + 1), f n)
        ≤ 12 * (q : ℝ) * (1 + Real.log q) := by
    calc ∑ i ∈ Finset.range q,
          (∑ n ∈ (Finset.Ioc M (M + q)).filter (fun n => g n = i + 1), f n)
        ≤ ∑ i ∈ Finset.range q, 12 * ((q : ℝ) / ((i : ℝ) + 1)) :=
          Finset.sum_le_sum (fun i _ => hfibsum i)
      _ = 12 * (q : ℝ) * ∑ i ∈ Finset.range q, (1 : ℝ) / ((i : ℝ) + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
      _ ≤ 12 * (q : ℝ) * (1 + Real.log q) := by
          have hh := sum_range_inv_succ_le q
          nlinarith only [hh, (Nat.cast_nonneg _ : 0 ≤ ↑q)]
  linarith [hzero, hsum1]

theorem minsum_block {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q)
    (hc : c ≤ 2) (hcop : Int.gcd a (q : ℤ) = 1)
    (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2) (M : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ n ∈ Finset.Ioc M (M + q), minTerm Y (dist₁ ((n : ℝ) * α) 0)
      ≤ 6 * Y + 12 * (q : ℝ) * (1 + Real.log q) := by
  have hcore := minsum_block_core hq hc hcop happ M (fun _ => Y) (fun _ => hY)
  have hexc : ∑ _n ∈ blockExc α q M 0, Y ≤ 6 * Y := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc6 : ((blockExc α q M 0).card : ℝ) ≤ 6 := by
      exact_mod_cast minsum_residue_count hq hc hcop happ M (0 : ℝ)
    exact mul_le_mul_of_nonneg_right hc6 hY
  linarith

private theorem sum_Ioc_blocks (F : ℕ → ℝ) (D q K : ℕ) :
    ∑ n ∈ Finset.Ioc D (D + K * q), F n
      = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (D + k * q) (D + k * q + q), F n := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ← ih, show D + (K + 1) * q = D + K * q + q by ring]
      exact (Finset.sum_Ioc_consecutive F (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm

theorem minsum_shift {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q)
    (hc : c ≤ 2) (hcop : Int.gcd a (q : ℤ) = 1)
    (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2) (D H : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ n ∈ Finset.Ioc D (D + H), minTerm Y (dist₁ ((n : ℝ) * α) 0)
      ≤ ((H : ℝ) / (q : ℝ) + 1) * (6 * Y + 12 * (q : ℝ) * (1 + Real.log q)) := by
  have hQ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hHK : H ≤ (H / q + 1) * q := by
    rcases Nat.lt_or_ge H ((H / q + 1) * q) with h | h
    · omega
    · exfalso
      have hle : H / q + 1 ≤ H / q := (Nat.le_div_iff_mul_le hq).mpr h
      omega
  have hnn : ∀ n : ℕ, 0 ≤ minTerm Y (dist₁ ((n : ℝ) * α) 0) :=
    fun n => minTerm_nonneg hY (dist₁_nonneg _ _)
  have hbr : 0 ≤ 6 * Y + 12 * (q : ℝ) * (1 + Real.log q) := by positivity
  calc ∑ n ∈ Finset.Ioc D (D + H), minTerm Y (dist₁ ((n : ℝ) * α) 0)
      ≤ ∑ n ∈ Finset.Ioc D (D + (H / q + 1) * q), minTerm Y (dist₁ ((n : ℝ) * α) 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ioc_subset_Ioc_right (by omega)) (fun n _ _ => hnn n)
    _ = ∑ k ∈ Finset.range (H / q + 1),
          ∑ n ∈ Finset.Ioc (D + k * q) (D + k * q + q), minTerm Y (dist₁ ((n : ℝ) * α) 0) :=
        sum_Ioc_blocks _ D q _
    _ ≤ ∑ _k ∈ Finset.range (H / q + 1), (6 * Y + 12 * (q : ℝ) * (1 + Real.log q)) :=
        Finset.sum_le_sum (fun k _ => minsum_block hq hc hcop happ (D + k * q) hY)
    _ = ((H / q + 1 : ℕ) : ℝ) * (6 * Y + 12 * (q : ℝ) * (1 + Real.log q)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((H : ℝ) / (q : ℝ) + 1) * (6 * Y + 12 * (q : ℝ) * (1 + Real.log q)) := by
        refine mul_le_mul_of_nonneg_right ?_ hbr
        push_cast
        have := Nat.cast_div_le (α := ℝ) (m := H) (n := q)
        linarith

theorem four_mul_ge_of_mem_blockExc_zero {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q)
    (hc : c ≤ 2) (hcop : Int.gcd a (q : ℤ) = 1)
    (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2) {d : ℕ} (hd : d ∈ blockExc α q 0 0) :
    (q : ℝ) ≤ 4 * (d : ℝ) := by
  have hQ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  simp only [blockExc, Finset.mem_filter, Finset.mem_Ioc, zero_add] at hd
  obtain ⟨⟨hd1, hd2⟩, hd3⟩ := hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  rcases eq_or_lt_of_le hd2 with heq | hlt
  · rw [heq]; linarith
  · have hnotdvd : ¬ ((q : ℤ) ∣ ((d : ℤ) * a)) := by
      intro hdvd
      have hcop' : IsCoprime ((q : ℤ)) a := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
      have hqd : (q : ℤ) ∣ (d : ℤ) := hcop'.dvd_of_dvd_mul_right hdvd
      have : q ≤ d := Nat.le_of_dvd (by omega) (by exact_mod_cast hqd)
      omega
    have hlow := inv_le_dist₁_intCast_div (t := (d : ℤ) * a) (q := q) (by omega) hnotdvd
    have hstep : dist₁ ((((d : ℤ) * a : ℤ) : ℝ) / (q : ℝ)) ((d : ℝ) * α)
        ≤ (d : ℝ) * (c / (q : ℝ) ^ 2) := by
      refine le_trans (dist₁_le_abs _ _) ?_
      have hrw : (((d : ℤ) * a : ℤ) : ℝ) / (q : ℝ) - (d : ℝ) * α
          = -((d : ℝ) * (α - (a : ℝ) / (q : ℝ))) := by
        push_cast
        field_simp
        ring
      rw [hrw, abs_neg, abs_mul, abs_of_nonneg (le_of_lt hdR)]
      exact mul_le_mul_of_nonneg_left happ (le_of_lt hdR)
    have htri := dist₁_triangle ((((d : ℤ) * a : ℤ) : ℝ) / (q : ℝ)) ((d : ℝ) * α) 0
    have hkey : 1 / (q : ℝ) ≤ (d : ℝ) * (2 / (q : ℝ) ^ 2) + 1 / (2 * (q : ℝ)) := by
      have hmono : (d : ℝ) * (c / (q : ℝ) ^ 2) ≤ (d : ℝ) * (2 / (q : ℝ) ^ 2) := by
        gcongr
      linarith
    have h2q : (0 : ℝ) < 2 * (q : ℝ) ^ 2 := by positivity
    have e1 : 1 / (q : ℝ) * (2 * (q : ℝ) ^ 2) = 2 * (q : ℝ) := by field_simp
    have e2 : ((d : ℝ) * (2 / (q : ℝ) ^ 2) + 1 / (2 * (q : ℝ))) * (2 * (q : ℝ) ^ 2)
        = 4 * (d : ℝ) + (q : ℝ) := by field_simp; ring
    have hmul := mul_le_mul_of_nonneg_right hkey (le_of_lt h2q)
    rw [e1, e2] at hmul
    linarith

theorem minsum_d_dependent {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q)
    (hc : c ≤ 2) (hcop : Int.gcd a (q : ℤ) = 1)
    (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2) {X : ℝ} (hX : 0 ≤ X)
    {D : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc 1 D, minTerm (X / (d : ℝ)) (dist₁ ((d : ℝ) * α) 0)
      ≤ 30 * (X / (q : ℝ)) * (1 + Real.log (2 * (D : ℝ)))
        + 12 * ((D : ℝ) + (q : ℝ)) * (1 + Real.log q) := by
  have hQ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlogD : 0 ≤ Real.log (2 * (D : ℝ)) := Real.log_nonneg (by linarith)
  set Yw : ℕ → ℝ := fun n => X / (n : ℝ) with hYw
  have hYnn : ∀ n, 0 ≤ Yw n := fun n => by simp only [hYw]; positivity
  have hnn : ∀ n : ℕ, 0 ≤ minTerm (Yw n) (dist₁ ((n : ℝ) * α) 0) :=
    fun n => minTerm_nonneg (hYnn n) (dist₁_nonneg _ _)
  have hDK : D ≤ (D / q + 1) * q := by
    rcases Nat.lt_or_ge D ((D / q + 1) * q) with h | h
    · omega
    · exfalso
      have hle : D / q + 1 ≤ D / q := (Nat.le_div_iff_mul_le hq).mpr h
      omega

  have hS0 : ∑ d ∈ Finset.Ioc (0 : ℕ) (0 + q), minTerm (Yw d) (dist₁ ((d : ℝ) * α) 0)
      ≤ 24 * (X / (q : ℝ)) + 12 * (q : ℝ) * (1 + Real.log q) := by
    have hcore := minsum_block_core hq hc hcop happ 0 Yw hYnn
    have hterm : ∀ d ∈ blockExc α q 0 0, Yw d ≤ 4 * (X / (q : ℝ)) := by
      intro d hd
      have h4 := four_mul_ge_of_mem_blockExc_zero hq hc hcop happ hd
      have hd1 : 1 ≤ d := by
        simp only [blockExc, Finset.mem_filter, Finset.mem_Ioc] at hd; omega
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      simp only [hYw]
      rw [show 4 * (X / (q : ℝ)) = (4 * X) / (q : ℝ) by ring, div_le_div_iff₀ hdR hQ]
      nlinarith only [hX, h4]
    have hexc : ∑ d ∈ blockExc α q 0 0, Yw d ≤ 24 * (X / (q : ℝ)) := by
      calc ∑ d ∈ blockExc α q 0 0, Yw d
          ≤ (blockExc α q 0 0).card • (4 * (X / (q : ℝ))) :=
            Finset.sum_le_card_nsmul _ _ _ hterm
        _ = ((blockExc α q 0 0).card : ℝ) * (4 * (X / (q : ℝ))) := by rw [nsmul_eq_mul]
        _ ≤ 6 * (4 * (X / (q : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast minsum_residue_count hq hc hcop happ 0 (0 : ℝ))
              (by positivity)
        _ = 24 * (X / (q : ℝ)) := by ring
    linarith

  have hSi : ∀ i : ℕ,
      ∑ d ∈ Finset.Ioc ((i + 1) * q) ((i + 1) * q + q), minTerm (Yw d) (dist₁ ((d : ℝ) * α) 0)
        ≤ 6 * X / (((i : ℝ) + 1) * (q : ℝ)) + 12 * (q : ℝ) * (1 + Real.log q) := by
    intro i
    have hcore := minsum_block_core hq hc hcop happ ((i + 1) * q) Yw hYnn
    have hpos : (0 : ℝ) < ((i : ℝ) + 1) * (q : ℝ) := by positivity
    have hterm : ∀ d ∈ blockExc α q ((i + 1) * q) 0, Yw d ≤ X / (((i : ℝ) + 1) * (q : ℝ)) := by
      intro d hd
      simp only [blockExc, Finset.mem_filter, Finset.mem_Ioc] at hd
      have hdgt : ((i + 1) * q : ℕ) < d := hd.1.1
      have hdR : ((i : ℝ) + 1) * (q : ℝ) ≤ (d : ℝ) := by
        have : (((i + 1) * q : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hdgt
        push_cast at this
        linarith
      simp only [hYw]
      gcongr
    have hexc : ∑ d ∈ blockExc α q ((i + 1) * q) 0, Yw d
        ≤ 6 * X / (((i : ℝ) + 1) * (q : ℝ)) := by
      calc ∑ d ∈ blockExc α q ((i + 1) * q) 0, Yw d
          ≤ (blockExc α q ((i + 1) * q) 0).card • (X / (((i : ℝ) + 1) * (q : ℝ))) :=
            Finset.sum_le_card_nsmul _ _ _ hterm
        _ = ((blockExc α q ((i + 1) * q) 0).card : ℝ) * (X / (((i : ℝ) + 1) * (q : ℝ))) := by
            rw [nsmul_eq_mul]
        _ ≤ 6 * (X / (((i : ℝ) + 1) * (q : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast minsum_residue_count hq hc hcop happ ((i + 1) * q) (0 : ℝ))
              (by positivity)
        _ = 6 * X / (((i : ℝ) + 1) * (q : ℝ)) := by ring
    linarith

  have hharm : ∑ i ∈ Finset.range (D / q), (1 : ℝ) / ((i : ℝ) + 1)
      ≤ 1 + Real.log (2 * (D : ℝ)) := by
    refine le_trans (sum_range_inv_succ_le (D / q)) ?_
    have hle : ((D / q : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
      have h1 : ((D / q : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.div_le_self D q
      linarith
    rcases Nat.eq_zero_or_pos (D / q) with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have : Real.log ((D / q : ℕ) : ℝ) ≤ Real.log (2 * (D : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hpos) hle
      linarith

  have hIcc : Finset.Icc 1 D = Finset.Ioc 0 D := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hmain : ∑ d ∈ Finset.Icc 1 D, minTerm (Yw d) (dist₁ ((d : ℝ) * α) 0)
      ≤ (6 * (X / (q : ℝ)) * (1 + Real.log (2 * (D : ℝ))) + 24 * (X / (q : ℝ)))
        + ((D / q : ℕ) + 1 : ℝ) * (12 * (q : ℝ) * (1 + Real.log q)) := by
    calc ∑ d ∈ Finset.Icc 1 D, minTerm (Yw d) (dist₁ ((d : ℝ) * α) 0)
        = ∑ d ∈ Finset.Ioc 0 D, minTerm (Yw d) (dist₁ ((d : ℝ) * α) 0) := by rw [hIcc]
      _ ≤ ∑ d ∈ Finset.Ioc 0 (0 + (D / q + 1) * q),
            minTerm (Yw d) (dist₁ ((d : ℝ) * α) 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ioc_subset_Ioc_right (by omega)) (fun n _ _ => hnn n)
      _ = ∑ k ∈ Finset.range (D / q + 1),
            ∑ d ∈ Finset.Ioc (0 + k * q) (0 + k * q + q),
              minTerm (Yw d) (dist₁ ((d : ℝ) * α) 0) := sum_Ioc_blocks _ 0 q _
      _ = (∑ i ∈ Finset.range (D / q),
              ∑ d ∈ Finset.Ioc ((i + 1) * q) ((i + 1) * q + q),
                minTerm (Yw d) (dist₁ ((d : ℝ) * α) 0))
            + ∑ d ∈ Finset.Ioc (0 : ℕ) (0 + q), minTerm (Yw d) (dist₁ ((d : ℝ) * α) 0) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_add, Nat.zero_mul]
      _ ≤ (∑ i ∈ Finset.range (D / q),
              (6 * X / (((i : ℝ) + 1) * (q : ℝ)) + 12 * (q : ℝ) * (1 + Real.log q)))
            + (24 * (X / (q : ℝ)) + 12 * (q : ℝ) * (1 + Real.log q)) :=
          add_le_add (Finset.sum_le_sum (fun i _ => hSi i)) hS0
      _ = (6 * (X / (q : ℝ)) * (∑ i ∈ Finset.range (D / q), (1 : ℝ) / ((i : ℝ) + 1))
              + ((D / q : ℕ) : ℝ) * (12 * (q : ℝ) * (1 + Real.log q)))
            + (24 * (X / (q : ℝ)) + 12 * (q : ℝ) * (1 + Real.log q)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl (fun i _ => ?_)
          field_simp
      _ ≤ (6 * (X / (q : ℝ)) * (1 + Real.log (2 * (D : ℝ))) + 24 * (X / (q : ℝ)))
            + ((D / q : ℕ) + 1 : ℝ) * (12 * (q : ℝ) * (1 + Real.log q)) := by
          have hXq : 0 ≤ X / (q : ℝ) := by positivity
          nlinarith only [hharm, hXq]
  have hblocks : ((D / q : ℕ) + 1 : ℝ) * (q : ℝ) ≤ (D : ℝ) + (q : ℝ) := by
    have : ((D / q : ℕ) : ℝ) * (q : ℝ) ≤ (D : ℝ) := by
      have h1 : (D / q) * q ≤ D := Nat.div_mul_le_self D q
      exact_mod_cast h1
    linarith [this]
  have hXq : 0 ≤ X / (q : ℝ) := by positivity
  calc ∑ d ∈ Finset.Icc 1 D, minTerm (X / (d : ℝ)) (dist₁ ((d : ℝ) * α) 0)
      = ∑ d ∈ Finset.Icc 1 D, minTerm (Yw d) (dist₁ ((d : ℝ) * α) 0) := by
        simp only [hYw]
    _ ≤ (6 * (X / (q : ℝ)) * (1 + Real.log (2 * (D : ℝ))) + 24 * (X / (q : ℝ)))
          + ((D / q : ℕ) + 1 : ℝ) * (12 * (q : ℝ) * (1 + Real.log q)) := hmain
    _ ≤ 30 * (X / (q : ℝ)) * (1 + Real.log (2 * (D : ℝ)))
          + 12 * ((D : ℝ) + (q : ℝ)) * (1 + Real.log q) := by
        have h1 : ((D / q : ℕ) + 1 : ℝ) * (12 * (q : ℝ) * (1 + Real.log q))
            ≤ 12 * ((D : ℝ) + (q : ℝ)) * (1 + Real.log q) := by
          nlinarith only [hlogq, hblocks]
        nlinarith only [hlogD, hXq, h1]

end Salt.MR
end

-- Salt/Salt/MR/MinorArcCore.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.MR

open Finset ArithmeticFunction Salt.LS Salt.ExpSum
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta ComplexConjugate

theorem log_nat_mono {m n : ℕ} (h : m ≤ n) : Real.log m ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm]
    simpa using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem log_nat_monotone : Monotone (fun n : ℕ => Real.log n) := fun _ _ h => log_nat_mono h

theorem dist₁_neg_zero (y : ℝ) : dist₁ (-y) 0 = dist₁ y 0 := by
  rw [dist₁_comm y 0]
  simp only [dist₁, sub_zero, zero_sub]

theorem inner_range_eq {V x d : ℕ} (hd : 0 < d) :
    (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x) = Finset.Ioc (V / d) (x / d) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨-, hV, hx⟩
    refine ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
    · rw [mul_comm]; exact hV
    · rw [mul_comm]; exact hx
  · rintro ⟨h1, h2⟩
    have hV : V < d * m := by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp h1
    have hx : d * m ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h2
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hV; omega
      · exact h
    exact ⟨⟨hm1, le_trans (Nat.le_mul_of_pos_left m hd) hx⟩, hV, hx⟩

theorem eR_phase_reindex (α : ℝ) (d m : ℕ) :
    eR (α * ((d * m : ℕ) : ℝ)) = eR (((d : ℝ) * α) * (m : ℝ)) := by
  congr 1
  push_cast
  ring

theorem partial_phase_bound {V x d : ℕ} (hd : 0 < d) (α : ℝ) {K : ℕ} (hK : K ≤ x / d) :
    ‖∑ m ∈ Finset.Ioc (V / d) K, eR (((d : ℝ) * α) * (m : ℝ))‖
      ≤ minTerm ((x : ℝ) / (d : ℝ)) (dist₁ ((d : ℝ) * α) 0) := by
  have hnn : (0 : ℝ) ≤ (x : ℝ) / (d : ℝ) := by positivity
  rcases le_or_gt (V / d) K with h | h
  · refine le_trans (geom_phase_bound _ h) (minTerm_mono_left ?_)
    have h1 : ((K : ℕ) : ℝ) ≤ ((x / d : ℕ) : ℝ) := by exact_mod_cast hK
    have h2 : ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := Nat.cast_div_le
    have h3 : (0 : ℝ) ≤ ((V / d : ℕ) : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]
    simpa using minTerm_nonneg hnn (dist₁_nonneg ((d : ℝ) * α) 0)

theorem inner_phase_bound {V x d : ℕ} (hd : 0 < d) (α : ℝ) :
    ‖∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
        eR (α * ((d * m : ℕ) : ℝ))‖
      ≤ minTerm ((x : ℝ) / (d : ℝ)) (dist₁ ((d : ℝ) * α) 0) := by
  rw [inner_range_eq hd]
  simp only [eR_phase_reindex]
  exact partial_phase_bound hd α (le_refl (x / d))

private theorem sum_Ico_telescope (w : ℕ → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ i ∈ Finset.Ico M N, (w (i + 1) - w i) = w N - w M := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [Finset.sum_Ico_succ_top hN, ih]; ring

theorem sum_Ioc_abel (M : ℕ) (w : ℕ → ℝ) (A : ℕ → ℂ) {N : ℕ} (hMN : M ≤ N) :
    ∑ m ∈ Finset.Ioc M N, ((w m : ℝ) : ℂ) * A m
      = ((w N : ℝ) : ℂ) * (∑ m ∈ Finset.Ioc M N, A m)
        - ∑ i ∈ Finset.Ico M N, ((w (i + 1) - w i : ℝ) : ℂ) * (∑ m ∈ Finset.Ioc M i, A m) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
      rw [Finset.sum_Ioc_succ_top hN (fun m => ((w m : ℝ) : ℂ) * A m),
        Finset.sum_Ico_succ_top hN
          (fun i => ((w (i + 1) - w i : ℝ) : ℂ) * (∑ m ∈ Finset.Ioc M i, A m)),
        Finset.sum_Ioc_succ_top hN A, ih]
      push_cast
      ring

theorem norm_sum_Ioc_weighted_le {M N : ℕ} (hMN : M ≤ N) {w : ℕ → ℝ} {A : ℕ → ℂ} {B W : ℝ}
    (hB : 0 ≤ B) (hmono : Monotone w) (hw0 : 0 ≤ w M) (hwN : w N ≤ W)
    (hpart : ∀ K, M ≤ K → K ≤ N → ‖∑ m ∈ Finset.Ioc M K, A m‖ ≤ B) :
    ‖∑ m ∈ Finset.Ioc M N, ((w m : ℝ) : ℂ) * A m‖ ≤ 2 * W * B := by
  have hwMN : w M ≤ w N := hmono hMN
  have hWnn : (0 : ℝ) ≤ W := le_trans (le_trans hw0 hwMN) hwN
  rw [sum_Ioc_abel M w A hMN]
  refine le_trans (norm_sub_le _ _) ?_
  have h1 : ‖((w N : ℝ) : ℂ) * (∑ m ∈ Finset.Ioc M N, A m)‖ ≤ W * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans hw0 hwMN)]
    exact mul_le_mul hwN (hpart N hMN le_rfl) (norm_nonneg _) hWnn
  have h2 : ‖∑ i ∈ Finset.Ico M N, ((w (i + 1) - w i : ℝ) : ℂ) * (∑ m ∈ Finset.Ioc M i, A m)‖
      ≤ (w N - w M) * B := by
    calc ‖∑ i ∈ Finset.Ico M N, ((w (i + 1) - w i : ℝ) : ℂ) * (∑ m ∈ Finset.Ioc M i, A m)‖
        ≤ ∑ i ∈ Finset.Ico M N,
            ‖((w (i + 1) - w i : ℝ) : ℂ) * (∑ m ∈ Finset.Ioc M i, A m)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico M N, (w (i + 1) - w i) * B := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          simp only [Finset.mem_Ico] at hi
          have hdi : 0 ≤ w (i + 1) - w i := by
            have := hmono (Nat.le_succ i)
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdi]
          exact mul_le_mul_of_nonneg_left (hpart i hi.1 (le_of_lt hi.2)) hdi
      _ = (w N - w M) * B := by rw [← Finset.sum_mul, sum_Ico_telescope w hMN]
  have h3 : (w N - w M) * B ≤ W * B := mul_le_mul_of_nonneg_right (by linarith) hB
  linarith

theorem inner_log_phase_bound {V x d : ℕ} (hd : 0 < d) (α : ℝ) :
    ‖∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
        (Real.log ((m : ℕ) : ℝ) : ℂ) * eR (α * ((d * m : ℕ) : ℝ))‖
      ≤ 2 * Real.log x * minTerm ((x : ℝ) / (d : ℝ)) (dist₁ ((d : ℝ) * α) 0) := by
  have hmt : 0 ≤ minTerm ((x : ℝ) / (d : ℝ)) (dist₁ ((d : ℝ) * α) 0) :=
    minTerm_nonneg (by positivity) (dist₁_nonneg _ _)
  rw [inner_range_eq hd]
  simp only [eR_phase_reindex]
  rcases le_or_gt (V / d) (x / d) with h | h
  · exact norm_sum_Ioc_weighted_le (w := fun n : ℕ => Real.log n) h hmt log_nat_monotone
      (Real.log_natCast_nonneg _) (log_nat_mono (Nat.div_le_self x d))
      (fun _ _ hK2 => partial_phase_bound hd α hK2)
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp only [Finset.sum_empty, norm_zero]
    exact mul_nonneg (by linarith [Real.log_natCast_nonneg x]) hmt

private theorem typeI_skeleton {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q) (hc : c ≤ 2)
    (hcop : Int.gcd a (q : ℤ) = 1) (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2)
    {x D : ℕ} (hD : 1 ≤ D) {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 D)
    (F : ℕ → ℂ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hF : ∀ d ∈ s, ‖F d‖ ≤ κ * minTerm ((x : ℝ) / (d : ℝ)) (dist₁ ((d : ℝ) * α) 0)) :
    ‖∑ d ∈ s, F d‖ ≤ κ * (30 * ((x : ℝ) / (q : ℝ)) * (1 + Real.log (2 * (D : ℝ)))
        + 12 * ((D : ℝ) + (q : ℝ)) * (1 + Real.log q)) := by
  calc ‖∑ d ∈ s, F d‖ ≤ ∑ d ∈ s, ‖F d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ s, κ * minTerm ((x : ℝ) / (d : ℝ)) (dist₁ ((d : ℝ) * α) 0) :=
        Finset.sum_le_sum hF
    _ ≤ ∑ d ∈ Finset.Icc 1 D, κ * minTerm ((x : ℝ) / (d : ℝ)) (dist₁ ((d : ℝ) * α) 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs
          (fun d _ _ => mul_nonneg hκ (minTerm_nonneg (by positivity) (dist₁_nonneg _ _)))
    _ = κ * ∑ d ∈ Finset.Icc 1 D, minTerm ((x : ℝ) / (d : ℝ)) (dist₁ ((d : ℝ) * α) 0) := by
        rw [Finset.mul_sum]
    _ ≤ κ * (30 * ((x : ℝ) / (q : ℝ)) * (1 + Real.log (2 * (D : ℝ)))
          + 12 * ((D : ℝ) + (q : ℝ)) * (1 + Real.log q)) :=
        mul_le_mul_of_nonneg_left
          (minsum_d_dependent hq hc hcop happ (by positivity) hD) hκ

theorem typeI_one_bound {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q) (hc : c ≤ 2)
    (hcop : Int.gcd a (q : ℤ) = 1) (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2)
    {U V x : ℕ} (hU : 1 ≤ U) :
    ‖∑ d ∈ (Finset.Icc 1 x).filter (· ≤ U), (μ d : ℂ) *
        ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
          (Real.log ((m : ℕ) : ℝ) : ℂ) * eR (α * ((d * m : ℕ) : ℝ))‖
      ≤ 2 * Real.log x * (30 * ((x : ℝ) / (q : ℝ)) * (1 + Real.log (2 * (U : ℝ)))
          + 12 * ((U : ℝ) + (q : ℝ)) * (1 + Real.log q)) := by
  refine typeI_skeleton hq hc hcop happ hU ?_ _
    (by linarith [Real.log_natCast_nonneg x]) ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨hd.1.1, hd.2⟩
  · intro d hd
    have hd0 : 0 < d := by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      omega
    rw [norm_mul]
    exact le_trans
      (mul_le_mul (norm_moebius_le d) (inner_log_phase_bound hd0 α) (norm_nonneg _) zero_le_one)
      (le_of_eq (one_mul _))

theorem typeI_two_bound {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q) (hc : c ≤ 2)
    (hcop : Int.gcd a (q : ℤ) = 1) (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2)
    {U V x : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) :
    ‖∑ t ∈ Finset.Icc 1 x, (typeICoeff U V t : ℂ) *
        ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < t * m ∧ t * m ≤ x),
          eR (α * ((t * m : ℕ) : ℝ))‖
      ≤ Real.log ((U * V : ℕ) : ℝ) *
          (30 * ((x : ℝ) / (q : ℝ)) * (1 + Real.log (2 * ((U * V : ℕ) : ℝ)))
            + 12 * (((U * V : ℕ) : ℝ) + (q : ℝ)) * (1 + Real.log q)) := by
  have hUV : 1 ≤ U * V := Nat.mul_le_mul hU hV
  have hsupp : ∀ t ∈ Finset.Icc 1 x, t ∉ (Finset.Icc 1 x).filter (· ≤ U * V) →
      (typeICoeff U V t : ℂ) *
        (∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < t * m ∧ t * m ≤ x),
          eR (α * ((t * m : ℕ) : ℝ))) = 0 := by
    intro t ht htn
    simp only [Finset.mem_filter, not_and, not_le] at htn
    rw [typeICoeff_eq_zero (htn ht)]
    simp
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hsupp]
  refine typeI_skeleton hq hc hcop happ hUV ?_ _ (Real.log_natCast_nonneg _) ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    exact ⟨ht.1.1, ht.2⟩
  · intro t ht
    have ht0 : 0 < t := by
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      omega
    have htUV : t ≤ U * V := by
      simp only [Finset.mem_filter] at ht
      exact ht.2
    rw [norm_mul]
    exact mul_le_mul (le_trans (norm_typeICoeff_le U V t) (log_nat_mono htUV))
      (inner_phase_bound ht0 α) (norm_nonneg _) (Real.log_natCast_nonneg _)

theorem typeI_bound {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q) (hc : c ≤ 2)
    (hcop : Int.gcd a (q : ℤ) = 1) (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2)
    {U V x : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) :
    ‖(∑ d ∈ (Finset.Icc 1 x).filter (· ≤ U), (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (Real.log ((m : ℕ) : ℝ) : ℂ) * eR (α * ((d * m : ℕ) : ℝ)))
        - (∑ t ∈ Finset.Icc 1 x, (typeICoeff U V t : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < t * m ∧ t * m ≤ x),
            eR (α * ((t * m : ℕ) : ℝ)))‖
      ≤ 2 * Real.log x * (30 * ((x : ℝ) / (q : ℝ)) * (1 + Real.log (2 * (U : ℝ)))
            + 12 * ((U : ℝ) + (q : ℝ)) * (1 + Real.log q))
        + Real.log ((U * V : ℕ) : ℝ) *
            (30 * ((x : ℝ) / (q : ℝ)) * (1 + Real.log (2 * ((U * V : ℕ) : ℝ)))
              + 12 * (((U * V : ℕ) : ℝ) + (q : ℝ)) * (1 + Real.log q)) :=
  le_trans (norm_sub_le _ _)
    (add_le_add (typeI_one_bound hq hc hcop happ hU) (typeI_two_bound hq hc hcop happ hU hV))

private noncomputable def typeIIterm (V x : ℕ) (α : ℝ) (d m : ℕ) : ℂ :=
  if V < d * m ∧ d * m ≤ x then (typeIIData V m : ℂ) * eR (α * ((d * m : ℕ) : ℝ)) else 0

theorem typeIIData_eq_zero_of_le {V m : ℕ} (h : m ≤ V) : typeIIData V m = 0 := by
  rw [typeIIData]
  refine Finset.sum_eq_zero (fun c hc => ?_)
  exfalso
  simp only [Finset.mem_filter, Nat.mem_divisors] at hc
  obtain ⟨⟨hdvd, hm0⟩, hcV⟩ := hc
  have hcm : c ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  omega

theorem typeII_inner_vanishes {V x d : ℕ} (h : x < d * (V + 1)) (α : ℝ) :
    (∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
      (typeIIData V m : ℂ) * eR (α * ((d * m : ℕ) : ℝ))) = 0 := by
  refine Finset.sum_eq_zero (fun m hm => ?_)
  simp only [Finset.mem_filter] at hm
  rcases le_or_gt m V with hmV | hmV
  · rw [typeIIData_eq_zero_of_le hmV]
    simp
  · exfalso
    have h1 : d * (V + 1) ≤ d * m := Nat.mul_le_mul_left d (by omega)
    omega

theorem typeII_block_eq_zero {V x D E : ℕ} (h : x < (D + 1) * (V + 1)) (α : ℝ) :
    (∑ d ∈ Finset.Ioc D E, (μ d : ℂ) *
      ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
        (typeIIData V m : ℂ) * eR (α * ((d * m : ℕ) : ℝ))) = 0 := by
  refine Finset.sum_eq_zero (fun d hd => ?_)
  simp only [Finset.mem_Ioc] at hd
  have hlt : x < d * (V + 1) :=
    lt_of_lt_of_le h (Nat.mul_le_mul_right (V + 1) (by omega))
  rw [typeII_inner_vanishes hlt α, mul_zero]

theorem dpair_range_eq (V x : ℕ) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (D E : ℕ) :
    (Finset.Ioc D E).filter (fun d => (V < d * m ∧ d * m ≤ x) ∧ (V < d * m' ∧ d * m' ≤ x))
      = Finset.Ioc (max D (max (V / m) (V / m'))) (min E (min (x / m) (x / m'))) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Ioc, max_lt_iff, le_min_iff,
    Nat.div_lt_iff_lt_mul hm, Nat.div_lt_iff_lt_mul hm',
    Nat.le_div_iff_mul_le hm, Nat.le_div_iff_mul_le hm']
  tauto

private theorem phase_block_sum_bound {A B D E : ℕ} (hDA : D ≤ A) (hBE : B ≤ E) (hDE : D ≤ E)
    (θ : ℝ) :
    ‖∑ d ∈ Finset.Ioc A B, eR (θ * (d : ℝ))‖ ≤ minTerm ((E : ℝ) - (D : ℝ)) (dist₁ θ 0) := by
  have hL : (0 : ℝ) ≤ (E : ℝ) - (D : ℝ) := by
    have : (D : ℝ) ≤ (E : ℝ) := by exact_mod_cast hDE
    linarith
  rcases le_or_gt A B with h | h
  · refine le_trans (geom_phase_bound θ h) (minTerm_mono_left ?_)
    have h1 : (D : ℝ) ≤ (A : ℝ) := by exact_mod_cast hDA
    have h2 : (B : ℝ) ≤ (E : ℝ) := by exact_mod_cast hBE
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]
    simpa using minTerm_nonneg hL (dist₁_nonneg θ 0)

private theorem typeII_pair_sum_eq (V x : ℕ) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (α : ℝ) (D E : ℕ) :
    ∑ d ∈ Finset.Ioc D E, typeIIterm V x α d m * conj (typeIIterm V x α d m')
      = ((typeIIData V m * typeIIData V m' : ℝ) : ℂ) *
          ∑ d ∈ Finset.Ioc (max D (max (V / m) (V / m'))) (min E (min (x / m) (x / m'))),
            eR ((α * ((m : ℝ) - (m' : ℝ))) * (d : ℝ)) := by
  rw [Finset.mul_sum, ← dpair_range_eq V x hm hm' D E, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases h1 : V < d * m ∧ d * m ≤ x
  · by_cases h2 : V < d * m' ∧ d * m' ≤ x
    · rw [if_pos ⟨h1, h2⟩]
      simp only [typeIIterm, if_pos h1, if_pos h2, map_mul, Complex.conj_ofReal]
      rw [show ((typeIIData V m : ℂ) * eR (α * ((d * m : ℕ) : ℝ))) *
            ((typeIIData V m' : ℂ) * conj (eR (α * ((d * m' : ℕ) : ℝ))))
          = ((typeIIData V m : ℂ) * (typeIIData V m' : ℂ)) *
            (eR (α * ((d * m : ℕ) : ℝ)) * conj (eR (α * ((d * m' : ℕ) : ℝ)))) by ring,
        eR_mul_conj]
      have hph : α * ((d * m : ℕ) : ℝ) - α * ((d * m' : ℕ) : ℝ)
          = (α * ((m : ℝ) - (m' : ℝ))) * (d : ℝ) := by push_cast; ring
      rw [hph]
      push_cast
      ring
    · rw [if_neg (by tauto)]
      simp only [typeIIterm, if_neg h2]
      simp
  · rw [if_neg (by tauto)]
    simp only [typeIIterm, if_neg h1]
    simp

private theorem typeII_pair_bound (V : ℕ) {x m m' D E : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (hmx : m ≤ x) (hm'x : m' ≤ x) (hDE : D ≤ E) (α : ℝ) :
    ‖∑ d ∈ Finset.Ioc D E, typeIIterm V x α d m * conj (typeIIterm V x α d m')‖
      ≤ Real.log x * Real.log x *
          minTerm ((E : ℝ) - (D : ℝ)) (dist₁ (α * ((m : ℝ) - (m' : ℝ))) 0) := by
  rw [typeII_pair_sum_eq V x hm hm' α D E, norm_mul]
  have hcoef : ‖((typeIIData V m * typeIIData V m' : ℝ) : ℂ)‖ ≤ Real.log x * Real.log x := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (typeIIData_nonneg V m) (typeIIData_nonneg V m'))]
    exact mul_le_mul (le_trans (typeIIData_le_log V m) (log_nat_mono hmx))
      (le_trans (typeIIData_le_log V m') (log_nat_mono hm'x)) (typeIIData_nonneg V m')
      (Real.log_natCast_nonneg x)
  exact mul_le_mul hcoef
    (phase_block_sum_bound (le_max_left _ _) (min_le_left _ _) hDE (α * ((m : ℝ) - (m' : ℝ))))
    (norm_nonneg _) (mul_nonneg (Real.log_natCast_nonneg x) (Real.log_natCast_nonneg x))

private theorem cs_expand (s R : Finset ℕ) (G : ℕ → ℕ → ℂ) :
    (∑ d ∈ s, ‖∑ m ∈ R, G d m‖) ^ 2
      ≤ (s.card : ℝ) * ∑ m ∈ R, ∑ m' ∈ R, ‖∑ d ∈ s, G d m * conj (G d m')‖ := by
  have hCS : (∑ d ∈ s, ‖∑ m ∈ R, G d m‖) ^ 2
      ≤ (s.card : ℝ) * ∑ d ∈ s, ‖∑ m ∈ R, G d m‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun d => ‖∑ m ∈ R, G d m‖)
    simpa using h
  have hnn : (0 : ℝ) ≤ ∑ d ∈ s, ‖∑ m ∈ R, G d m‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by
    intro z
    rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.sq_norm]
  have hd : ∀ d : ℕ, ((‖∑ m ∈ R, G d m‖ : ℝ) : ℂ) ^ 2
      = ∑ m ∈ R, ∑ m' ∈ R, G d m * conj (G d m') := by
    intro d
    rw [hz, map_sum, Finset.sum_mul_sum]
  have hcast : ((∑ d ∈ s, ‖∑ m ∈ R, G d m‖ ^ 2 : ℝ) : ℂ)
      = ∑ m ∈ R, ∑ m' ∈ R, ∑ d ∈ s, G d m * conj (G d m') := by
    calc ((∑ d ∈ s, ‖∑ m ∈ R, G d m‖ ^ 2 : ℝ) : ℂ)
        = ∑ d ∈ s, ((‖∑ m ∈ R, G d m‖ : ℝ) : ℂ) ^ 2 := by push_cast; ring
      _ = ∑ d ∈ s, ∑ m ∈ R, ∑ m' ∈ R, G d m * conj (G d m') :=
          Finset.sum_congr rfl (fun d _ => hd d)
      _ = ∑ m ∈ R, ∑ d ∈ s, ∑ m' ∈ R, G d m * conj (G d m') := Finset.sum_comm
      _ = ∑ m ∈ R, ∑ m' ∈ R, ∑ d ∈ s, G d m * conj (G d m') :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have hexp : ∑ d ∈ s, ‖∑ m ∈ R, G d m‖ ^ 2
      ≤ ∑ m ∈ R, ∑ m' ∈ R, ‖∑ d ∈ s, G d m * conj (G d m')‖ := by
    calc ∑ d ∈ s, ‖∑ m ∈ R, G d m‖ ^ 2
        = ‖((∑ d ∈ s, ‖∑ m ∈ R, G d m‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ m ∈ R, ∑ m' ∈ R, ∑ d ∈ s, G d m * conj (G d m')‖ := by rw [hcast]
      _ ≤ ∑ m ∈ R, ‖∑ m' ∈ R, ∑ d ∈ s, G d m * conj (G d m')‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ R, ∑ m' ∈ R, ‖∑ d ∈ s, G d m * conj (G d m')‖ :=
          Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
  exact le_trans hCS (mul_le_mul_of_nonneg_left hexp (by positivity))

private theorem shift_row_bound (α : ℝ) {Mm k : ℕ} (hk : k ≤ Mm) {L : ℝ} (hL : 0 ≤ L) :
    ∑ n ∈ Finset.Icc 1 Mm, minTerm L (dist₁ (α * ((k : ℝ) - (n : ℝ))) 0)
      ≤ 2 * ∑ h ∈ Finset.range (Mm + 1), minTerm L (dist₁ ((h : ℝ) * α) 0) := by
  have hw : ∀ h : ℕ, 0 ≤ minTerm L (dist₁ ((h : ℝ) * α) 0) :=
    fun h => minTerm_nonneg hL (dist₁_nonneg _ _)
  have hlow : ∑ n ∈ (Finset.Icc 1 Mm).filter (fun n => n ≤ k),
        minTerm L (dist₁ (α * ((k : ℝ) - (n : ℝ))) 0)
      ≤ ∑ h ∈ Finset.range (Mm + 1), minTerm L (dist₁ ((h : ℝ) * α) 0) := by
    have hrw : ∀ n ∈ (Finset.Icc 1 Mm).filter (fun n => n ≤ k),
        minTerm L (dist₁ (α * ((k : ℝ) - (n : ℝ))) 0)
          = minTerm L (dist₁ (((k - n : ℕ) : ℝ) * α) 0) := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      have he : α * ((k : ℝ) - (n : ℝ)) = ((k - n : ℕ) : ℝ) * α := by
        rw [Nat.cast_sub hn.2]; ring
      rw [he]
    have hinj : ∀ i ∈ (Finset.Icc 1 Mm).filter (fun n => n ≤ k),
        ∀ j ∈ (Finset.Icc 1 Mm).filter (fun n => n ≤ k), k - i = k - j → i = j := by
      intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi hj
      omega
    calc ∑ n ∈ (Finset.Icc 1 Mm).filter (fun n => n ≤ k),
          minTerm L (dist₁ (α * ((k : ℝ) - (n : ℝ))) 0)
        = ∑ n ∈ (Finset.Icc 1 Mm).filter (fun n => n ≤ k),
            minTerm L (dist₁ (((k - n : ℕ) : ℝ) * α) 0) := Finset.sum_congr rfl hrw
      _ = ∑ h ∈ ((Finset.Icc 1 Mm).filter (fun n => n ≤ k)).image (fun n => k - n),
            minTerm L (dist₁ ((h : ℝ) * α) 0) :=
          (Finset.sum_image (f := fun h : ℕ => minTerm L (dist₁ ((h : ℝ) * α) 0)) hinj).symm
      _ ≤ ∑ h ∈ Finset.range (Mm + 1), minTerm L (dist₁ ((h : ℝ) * α) 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => hw h)
          intro h hh
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hh
          obtain ⟨i, ⟨⟨_, _⟩, _⟩, rfl⟩ := hh
          simp only [Finset.mem_range]
          omega
  have hhigh : ∑ n ∈ (Finset.Icc 1 Mm).filter (fun n => ¬ n ≤ k),
        minTerm L (dist₁ (α * ((k : ℝ) - (n : ℝ))) 0)
      ≤ ∑ h ∈ Finset.range (Mm + 1), minTerm L (dist₁ ((h : ℝ) * α) 0) := by
    have hrw : ∀ n ∈ (Finset.Icc 1 Mm).filter (fun n => ¬ n ≤ k),
        minTerm L (dist₁ (α * ((k : ℝ) - (n : ℝ))) 0)
          = minTerm L (dist₁ (((n - k : ℕ) : ℝ) * α) 0) := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      have he : α * ((k : ℝ) - (n : ℝ)) = -(((n - k : ℕ) : ℝ) * α) := by
        rw [Nat.cast_sub (by omega : k ≤ n)]; ring
      rw [he, dist₁_neg_zero]
    have hinj : ∀ i ∈ (Finset.Icc 1 Mm).filter (fun n => ¬ n ≤ k),
        ∀ j ∈ (Finset.Icc 1 Mm).filter (fun n => ¬ n ≤ k), i - k = j - k → i = j := by
      intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi hj
      omega
    calc ∑ n ∈ (Finset.Icc 1 Mm).filter (fun n => ¬ n ≤ k),
          minTerm L (dist₁ (α * ((k : ℝ) - (n : ℝ))) 0)
        = ∑ n ∈ (Finset.Icc 1 Mm).filter (fun n => ¬ n ≤ k),
            minTerm L (dist₁ (((n - k : ℕ) : ℝ) * α) 0) := Finset.sum_congr rfl hrw
      _ = ∑ h ∈ ((Finset.Icc 1 Mm).filter (fun n => ¬ n ≤ k)).image (fun n => n - k),
            minTerm L (dist₁ ((h : ℝ) * α) 0) :=
          (Finset.sum_image (f := fun h : ℕ => minTerm L (dist₁ ((h : ℝ) * α) 0)) hinj).symm
      _ ≤ ∑ h ∈ Finset.range (Mm + 1), minTerm L (dist₁ ((h : ℝ) * α) 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => hw h)
          intro h hh
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hh
          obtain ⟨i, ⟨⟨_, _⟩, _⟩, rfl⟩ := hh
          simp only [Finset.mem_range]
          omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Mm) (fun n => n ≤ k)
    (fun n => minTerm L (dist₁ (α * ((k : ℝ) - (n : ℝ))) 0))
  linarith

private theorem shift_double_sum_bound {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q) (hc : c ≤ 2)
    (hcop : Int.gcd a (q : ℤ) = 1) (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2)
    (Mm : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∑ m ∈ Finset.Icc 1 Mm, ∑ m' ∈ Finset.Icc 1 Mm,
        minTerm L (dist₁ (α * ((m : ℝ) - (m' : ℝ))) 0)
      ≤ 2 * (Mm : ℝ) *
          (L + ((Mm : ℝ) / (q : ℝ) + 1) * (6 * L + 12 * (q : ℝ) * (1 + Real.log q))) := by
  have hQ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hSr : ∑ h ∈ Finset.range (Mm + 1), minTerm L (dist₁ ((h : ℝ) * α) 0)
      ≤ L + ((Mm : ℝ) / (q : ℝ) + 1) * (6 * L + 12 * (q : ℝ) * (1 + Real.log q)) := by
    have hins : Finset.range (Mm + 1) = insert 0 (Finset.Ioc 0 Mm) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hms := minsum_shift hq hc hcop happ 0 Mm hL
    rw [Nat.zero_add] at hms
    rw [hins, Finset.sum_insert (by simp)]
    have h0 : minTerm L (dist₁ (((0 : ℕ) : ℝ) * α) 0) = L := by
      simp [minTerm]
    rw [h0]
    linarith
  have hrow : ∀ m ∈ Finset.Icc 1 Mm,
      ∑ m' ∈ Finset.Icc 1 Mm, minTerm L (dist₁ (α * ((m : ℝ) - (m' : ℝ))) 0)
        ≤ 2 * ∑ h ∈ Finset.range (Mm + 1), minTerm L (dist₁ ((h : ℝ) * α) 0) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    exact shift_row_bound α hm.2 hL
  calc ∑ m ∈ Finset.Icc 1 Mm, ∑ m' ∈ Finset.Icc 1 Mm,
        minTerm L (dist₁ (α * ((m : ℝ) - (m' : ℝ))) 0)
      ≤ ∑ _m ∈ Finset.Icc 1 Mm,
          2 * ∑ h ∈ Finset.range (Mm + 1), minTerm L (dist₁ ((h : ℝ) * α) 0) :=
        Finset.sum_le_sum hrow
    _ = (Mm : ℝ) * (2 * ∑ h ∈ Finset.range (Mm + 1), minTerm L (dist₁ ((h : ℝ) * α) 0)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast [Nat.add_sub_cancel]
        ring
    _ ≤ (Mm : ℝ) * (2 * (L + ((Mm : ℝ) / (q : ℝ) + 1)
          * (6 * L + 12 * (q : ℝ) * (1 + Real.log q)))) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (Mm : ℝ) * (L + ((Mm : ℝ) / (q : ℝ) + 1)
          * (6 * L + 12 * (q : ℝ) * (1 + Real.log q))) := by ring

private theorem typeII_inner_eq {V x D d : ℕ} (hd : D < d) (α : ℝ) :
    (∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
        (typeIIData V m : ℂ) * eR (α * ((d * m : ℕ) : ℝ)))
      = ∑ m ∈ Finset.Icc 1 (x / (D + 1)), typeIIterm V x α d m := by
  have hd0 : 0 < d := by omega
  have hsub : (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x)
      ⊆ Finset.Icc 1 (x / (D + 1)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    refine ⟨hm.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
    calc m * (D + 1) ≤ m * d := Nat.mul_le_mul le_rfl (by omega)
      _ = d * m := Nat.mul_comm m d
      _ ≤ x := hm.2.2
  calc (∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
        (typeIIData V m : ℂ) * eR (α * ((d * m : ℕ) : ℝ)))
      = ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
          typeIIterm V x α d m := by
        refine Finset.sum_congr rfl (fun m hm => ?_)
        simp only [Finset.mem_filter] at hm
        simp only [typeIIterm, if_pos hm.2]
    _ = ∑ m ∈ Finset.Icc 1 (x / (D + 1)), typeIIterm V x α d m := by
        refine Finset.sum_subset hsub (fun m _ hmn => ?_)
        simp only [typeIIterm]
        rw [if_neg]
        intro hP
        refine hmn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hP⟩)
        · rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hP; omega
          · exact h
        · exact le_trans (Nat.le_mul_of_pos_left m hd0) hP.2

noncomputable def typeIIBlockBd (q x D E : ℕ) : ℝ :=
  Real.sqrt (((E : ℝ) - (D : ℝ)) * (Real.log x * Real.log x *
    (2 * ((x / (D + 1) : ℕ) : ℝ) *
      (((E : ℝ) - (D : ℝ)) + (((x / (D + 1) : ℕ) : ℝ) / (q : ℝ) + 1) *
        (6 * ((E : ℝ) - (D : ℝ)) + 12 * (q : ℝ) * (1 + Real.log q))))))

theorem typeII_block_bound {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q) (hc : c ≤ 2)
    (hcop : Int.gcd a (q : ℤ) = 1) (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2)
    {V x D E : ℕ} (hDE : D ≤ E) :
    ‖∑ d ∈ Finset.Ioc D E, (μ d : ℂ) *
        ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
          (typeIIData V m : ℂ) * eR (α * ((d * m : ℕ) : ℝ))‖
      ≤ typeIIBlockBd q x D E := by
  rw [typeIIBlockBd]
  have hL : (0 : ℝ) ≤ (E : ℝ) - (D : ℝ) := by
    have : (D : ℝ) ≤ (E : ℝ) := by exact_mod_cast hDE
    linarith
  have hlogx : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have hSnn : (0 : ℝ) ≤ ∑ d ∈ Finset.Ioc D E,
      ‖∑ m ∈ Finset.Icc 1 (x / (D + 1)), typeIIterm V x α d m‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hcard : ((Finset.Ioc D E).card : ℝ) = (E : ℝ) - (D : ℝ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hDE]
  have hdouble : ∑ m ∈ Finset.Icc 1 (x / (D + 1)), ∑ m' ∈ Finset.Icc 1 (x / (D + 1)),
        ‖∑ d ∈ Finset.Ioc D E, typeIIterm V x α d m * conj (typeIIterm V x α d m')‖
      ≤ Real.log x * Real.log x *
          (2 * ((x / (D + 1) : ℕ) : ℝ) *
            (((E : ℝ) - (D : ℝ)) + (((x / (D + 1) : ℕ) : ℝ) / (q : ℝ) + 1) *
              (6 * ((E : ℝ) - (D : ℝ)) + 12 * (q : ℝ) * (1 + Real.log q)))) := by
    have hterm : ∀ m ∈ Finset.Icc 1 (x / (D + 1)), ∀ m' ∈ Finset.Icc 1 (x / (D + 1)),
        ‖∑ d ∈ Finset.Ioc D E, typeIIterm V x α d m * conj (typeIIterm V x α d m')‖
          ≤ Real.log x * Real.log x *
              minTerm ((E : ℝ) - (D : ℝ)) (dist₁ (α * ((m : ℝ) - (m' : ℝ))) 0) := by
      intro m hm m' hm'
      simp only [Finset.mem_Icc] at hm hm'
      exact typeII_pair_bound V (by omega) (by omega)
        (le_trans hm.2 (Nat.div_le_self x (D + 1)))
        (le_trans hm'.2 (Nat.div_le_self x (D + 1))) hDE α
    calc ∑ m ∈ Finset.Icc 1 (x / (D + 1)), ∑ m' ∈ Finset.Icc 1 (x / (D + 1)),
          ‖∑ d ∈ Finset.Ioc D E, typeIIterm V x α d m * conj (typeIIterm V x α d m')‖
        ≤ ∑ m ∈ Finset.Icc 1 (x / (D + 1)), ∑ m' ∈ Finset.Icc 1 (x / (D + 1)),
            Real.log x * Real.log x *
              minTerm ((E : ℝ) - (D : ℝ)) (dist₁ (α * ((m : ℝ) - (m' : ℝ))) 0) :=
          Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun m' hm' => hterm m hm m' hm'))
      _ = Real.log x * Real.log x * ∑ m ∈ Finset.Icc 1 (x / (D + 1)),
            ∑ m' ∈ Finset.Icc 1 (x / (D + 1)),
              minTerm ((E : ℝ) - (D : ℝ)) (dist₁ (α * ((m : ℝ) - (m' : ℝ))) 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ Real.log x * Real.log x *
            (2 * ((x / (D + 1) : ℕ) : ℝ) *
              (((E : ℝ) - (D : ℝ)) + (((x / (D + 1) : ℕ) : ℝ) / (q : ℝ) + 1) *
                (6 * ((E : ℝ) - (D : ℝ)) + 12 * (q : ℝ) * (1 + Real.log q)))) :=
          mul_le_mul_of_nonneg_left
            (shift_double_sum_bound hq hc hcop happ (x / (D + 1)) hL)
            (mul_nonneg hlogx hlogx)
  have hsq : (∑ d ∈ Finset.Ioc D E,
        ‖∑ m ∈ Finset.Icc 1 (x / (D + 1)), typeIIterm V x α d m‖) ^ 2
      ≤ ((E : ℝ) - (D : ℝ)) * (Real.log x * Real.log x *
          (2 * ((x / (D + 1) : ℕ) : ℝ) *
            (((E : ℝ) - (D : ℝ)) + (((x / (D + 1) : ℕ) : ℝ) / (q : ℝ) + 1) *
              (6 * ((E : ℝ) - (D : ℝ)) + 12 * (q : ℝ) * (1 + Real.log q))))) := by
    refine le_trans
      (cs_expand (Finset.Ioc D E) (Finset.Icc 1 (x / (D + 1))) (typeIIterm V x α)) ?_
    rw [hcard]
    exact mul_le_mul_of_nonneg_left hdouble hL
  calc ‖∑ d ∈ Finset.Ioc D E, (μ d : ℂ) *
          ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
            (typeIIData V m : ℂ) * eR (α * ((d * m : ℕ) : ℝ))‖
      ≤ ∑ d ∈ Finset.Ioc D E,
          ‖∑ m ∈ Finset.Icc 1 (x / (D + 1)), typeIIterm V x α d m‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun d hd => ?_))
        rw [typeII_inner_eq (Finset.mem_Ioc.mp hd).1 α, norm_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (norm_moebius_le d) (norm_nonneg _))
          (le_of_eq (one_mul _))
    _ = Real.sqrt ((∑ d ∈ Finset.Ioc D E,
          ‖∑ m ∈ Finset.Icc 1 (x / (D + 1)), typeIIterm V x α d m‖) ^ 2) :=
        (Real.sqrt_sq hSnn).symm
    _ ≤ Real.sqrt (((E : ℝ) - (D : ℝ)) * (Real.log x * Real.log x *
          (2 * ((x / (D + 1) : ℕ) : ℝ) *
            (((E : ℝ) - (D : ℝ)) + (((x / (D + 1) : ℕ) : ℝ) / (q : ℝ) + 1) *
              (6 * ((E : ℝ) - (D : ℝ)) + 12 * (q : ℝ) * (1 + Real.log q)))))) :=
        Real.sqrt_le_sqrt hsq

theorem norm_lambda_head_le (α : ℝ) (V : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * eR (α * (n : ℝ))‖ ≤ (V : ℝ) * Real.log V := by
  calc ‖∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * eR (α * (n : ℝ))‖
      ≤ ∑ n ∈ Finset.Icc 1 V, ‖(Λ n : ℂ) * eR (α * (n : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 V, Real.log V := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        simp only [Finset.mem_Icc] at hn
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
          norm_eR, mul_one]
        exact le_trans vonMangoldt_le_log (log_nat_mono hn.2)
    _ = (V : ℝ) * Real.log V := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast [Nat.add_sub_cancel]
        ring

theorem lambda_head_add_tail (α : ℝ) {V x : ℕ} (hVx : V ≤ x) :
    ∑ n ∈ Finset.Icc 1 x, (Λ n : ℂ) * eR (α * (n : ℝ))
      = (∑ n ∈ Finset.Icc 1 V, (Λ n : ℂ) * eR (α * (n : ℝ)))
        + ∑ n ∈ Finset.Ioc V x, (Λ n : ℂ) * eR (α * (n : ℝ)) := by
  have hIcc : Finset.Icc 1 x = Finset.Ioc 0 x := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hIccV : Finset.Icc 1 V = Finset.Ioc 0 V := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc, hIccV, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le V) hVx]

theorem vinogradov_lambda {α : ℝ} {a : ℤ} {q : ℕ} {c : ℝ} (hq : 1 ≤ q) (hc : c ≤ 2)
    (hcop : Int.gcd a (q : ℤ) = 1) (happ : |α - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ 2)
    {U V x : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hVx : V ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 x, (Λ n : ℂ) * eR (α * (n : ℝ))‖
      ≤ (V : ℝ) * Real.log V
        + (2 * Real.log x * (30 * ((x : ℝ) / (q : ℝ)) * (1 + Real.log (2 * (U : ℝ)))
              + 12 * ((U : ℝ) + (q : ℝ)) * (1 + Real.log q))
            + Real.log ((U * V : ℕ) : ℝ) *
              (30 * ((x : ℝ) / (q : ℝ)) * (1 + Real.log (2 * ((U * V : ℕ) : ℝ)))
                + 12 * (((U * V : ℕ) : ℝ) + (q : ℝ)) * (1 + Real.log q)))
        + ‖∑ d ∈ Finset.Ioc U x, (μ d : ℂ) *
            ∑ m ∈ (Finset.Icc 1 x).filter (fun m => V < d * m ∧ d * m ≤ x),
              (typeIIData V m : ℂ) * eR (α * ((d * m : ℕ) : ℝ))‖ := by
  rw [lambda_head_add_tail α hVx, vaughan_expSum hU hV x α]
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add (norm_lambda_head_le α V) (le_trans (norm_add_le _ _)
    (add_le_add (typeI_bound (x := x) hq hc hcop happ hU hV) (le_refl _)))) (le_of_eq (by ring))

end Salt.MR
end

-- A001101/Inversion.lean
section
open Filter Topology OMA.S_oeis_a001101
namespace MoranCount

noncomputable def M (x : ℕ) : ℕ := by
  classical
  exact Nat.count IsMoran (x+1)

theorem inverse (C : ℝ) (hC : 0 < C)
    (hc : Tendsto (fun x : ℕ => (M x : ℝ) * Real.log x ^ 2 / x) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n * Real.log n ^ 2)) atTop (𝓝 C⁻¹) := by
  classical
  have hinf : (Set.ofPred IsMoran).Infinite := by
    intro hf
    have hz : Tendsto (fun x : ℕ => Real.log (x : ℝ) ^ 2 / x) atTop (𝓝 0) := by
      have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Function.comp_def] using hh
    have hu : Tendsto (fun x : ℕ => (hf.toFinset.card : ℝ) * Real.log x ^ 2 / x)
        atTop (𝓝 0) := by
      simpa [← mul_div_assoc] using hz.const_mul (hf.toFinset.card : ℝ)
    have hz' : Tendsto (fun x : ℕ => (M x : ℝ) * Real.log x ^ 2 / x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun x => by dsimp; positivity) ?_
      intro x
      have hle : (M x : ℝ) ≤ (hf.toFinset.card : ℝ) := by
        unfold M
        exact_mod_cast Nat.count_le_card hf (x+1)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
        (Nat.cast_nonneg x)
    exact hC.ne (tendsto_nhds_unique hz' hc)
  let x (n : ℕ) : ℝ := Nat.nth IsMoran n
  let k (n : ℕ) : ℝ := (n+1 : ℕ)
  have hx : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.comp
    (Nat.nth_strictMono hinf).tendsto_atTop
  have hk : Tendsto k atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmain : Tendsto (fun n => k n * Real.log (x n) ^ 2 / x n) atTop (𝓝 C) := by
    have h := hc.comp (Nat.nth_strictMono hinf).tendsto_atTop
    simpa [Function.comp_def, M, x, k, Nat.count_nth_succ_of_infinite hinf] using h
  have hlx := Real.tendsto_log_atTop.comp hx
  have hll : Tendsto (fun n => Real.log (Real.log (x n)) / Real.log (x n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlx
    simpa [Function.comp_def] using h
  have hlog : Tendsto (fun n => Real.log (k n) / Real.log (x n)) atTop (𝓝 1) := by
    have h := ((hmain.log hC.ne').div_atTop hlx).sub (hll.const_mul 2)
    have h' := h.add_const 1
    rw [mul_zero, sub_zero, zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 1), hk.eventually (eventually_gt_atTop 1)]
      with n h₁ h₂
    have hx0 : 0 < x n := by linarith
    have hk0 : 0 < k n := by linarith
    have hxL := Real.log_pos h₁
    simp only [Function.comp_apply, Real.log_div (by positivity : k n * Real.log (x n) ^ 2 ≠ 0)
      hx0.ne', Real.log_mul hk0.ne' (by positivity : Real.log (x n) ^ 2 ≠ 0), Real.log_pow]
    push_cast
    field_simp
    ring
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hh := (hmain.mul (hlog.pow 2)).inv₀ (by simpa using hC.ne')
  rw [one_pow, mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 1), hk.eventually (eventually_gt_atTop 1)]
    with n h₁ h₂
  have hx0 : 0 < x n := by linarith
  have hk0 : 0 < k n := by linarith
  have hxL := Real.log_pos h₁
  have hkL := Real.log_pos h₂
  change (k n * Real.log (x n) ^ 2 / x n * (Real.log (k n) / Real.log (x n)) ^ 2)⁻¹ =
    x n / (k n * Real.log (k n) ^ 2)
  field_simp

theorem of_count
    (hc : Tendsto (fun x : ℕ => (M x : ℝ) * Real.log x ^ 2 / x)
      atTop (𝓝 (2 * Real.log 10 / 3))) : (type_of% @OMA.S_oeis_a001101.main) := by
  have hcpos : 0 < 2 * Real.log 10 / 3 := by
    have : 0 < Real.log 10 := Real.log_pos (by norm_num)
    positivity
  exact ⟨_, inv_pos.mpr hcpos, inverse _ hcpos hc⟩

def mass6 (d : ℕ) : ℕ :=
  9 * ((Finset.range 9).filter (fun r => Nat.Coprime r 9 ∧ 9 ∣ d * (r - 1))).card

theorem mass_classes :
    ∀ d : Fin 9, mass6 d =
      if (d : ℕ) = 0 then 54 else if 3 ∣ (d : ℕ) then 27 else 9 := by
  decide

theorem mass_total : ∑ d ∈ Finset.range 9, mass6 d = 162 := by
  decide

end MoranCount
end

-- A001101/Bilinear.lean
section
open Finset
namespace MoranCount.DMR
noncomputable section

def block (B : ℕ) := Finset.Ioc (B/10) B

def inner (x m : ℕ) := Finset.Ioc (x/(10*m)) (x/m)

def typeII (g a b : ℕ → ℂ) (x B : ℕ) : ℂ :=
  ∑ m ∈ block B, ∑ n ∈ inner x m, a m * b n * g (m*n)

def typeI (g : ℕ → ℂ) (t : ℕ → ℕ) (x B : ℕ) : ℝ :=
  ∑ m ∈ block B, ‖∑ n ∈ Finset.Ioc (t m) (x/m), g (m*n)‖

def valid (t : ℕ → ℕ) (x B : ℕ) : Prop :=
  ∀ m ∈ block B, x / (10*m) ≤ t m ∧ t m ≤ x/m

def shift (d : ℕ) (g : ℕ → ℂ) : ℕ → ℂ := fun i => g (d*i)
def liftA (d : ℕ) (a : ℕ → ℂ) : ℕ → ℂ := fun i => if d ∣ i then a (i/d) else 0
def liftT (d x : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  fun i => if d ∣ i then t (i/d) else (d*x)/i

lemma mem_block_mul {d : ℕ} (hd : 0 < d) (B m : ℕ) :
    d*m ∈ block (d*B) ↔ m ∈ block B := by
  simp only [block, mem_Ioc, Nat.div_lt_iff_lt_mul (by decide : 0 < 10),
    mul_assoc, Nat.mul_lt_mul_left hd, Nat.mul_le_mul_left_iff hd]

lemma div_mul {d : ℕ} (hd : 0 < d) (x m : ℕ) :
    d*x/(10*(d*m)) = x/(10*m) := by
  rw [mul_left_comm 10, Nat.mul_div_mul_left _ _ hd]

lemma mem_image {d : ℕ} (hd : 0 < d) {B i : ℕ} (hi : i ∈ block (d*B)) (h : d ∣ i) :
    i ∈ (block B).image (fun m => d*m) := by
  obtain ⟨m,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨m, (mem_block_mul hd B m).mp hi, rfl⟩

lemma block_subset {d : ℕ} (hd : 0 < d) (B : ℕ) :
    (block B).image (fun m => d*m) ⊆ block (d*B) := by
  intro i hi
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
  exact (mem_block_mul hd B m).mpr hm

lemma liftA_bound (d : ℕ) {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∀ i, ‖liftA d a i‖ ≤ 1 := by
  intro i
  unfold liftA
  split
  · exact ha _
  · simp

lemma liftT_valid {d x B : ℕ} (hd : 0 < d) {t : ℕ → ℕ} (ht : valid t x B) :
    valid (liftT d x t) (d*x) (d*B) := by
  intro m hm
  by_cases h : d ∣ m
  · obtain ⟨j,rfl⟩ := h
    simpa only [liftT, if_pos (dvd_mul_right d j), Nat.mul_div_cancel_left _ hd,
      Nat.mul_div_mul_left _ _ hd, div_mul hd] using ht j ((mem_block_mul hd B j).mp hm)
  · simp only [liftT, if_neg h]
    have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hm).1
    exact ⟨Nat.div_le_div_left (by omega) hm0,le_rfl⟩

theorem typeII_scale {d : ℕ} (hd : 0 < d) (g a b : ℕ → ℂ) (x B : ℕ) :
    typeII (shift d g) a b x B = typeII g (liftA d a) b (d*x) (d*B) := by
  unfold typeII
  rw [← Finset.sum_subset (block_subset hd B)]
  · rw [Finset.sum_image (fun _ _ _ _ => Nat.mul_left_cancel hd)]
    apply sum_congr rfl
    intro m _
    simp only [inner, div_mul hd, Nat.mul_div_mul_left _ _ hd, liftA,
      if_pos (dvd_mul_right d m), Nat.mul_div_cancel_left _ hd, shift, mul_assoc]
  · intro i hi hni
    have h : ¬d ∣ i := fun h => hni (mem_image hd hi h)
    simp [liftA,h]

theorem typeI_scale {d : ℕ} (hd : 0 < d) (g : ℕ → ℂ) (t : ℕ → ℕ) (x B : ℕ) :
    typeI (shift d g) t x B ≤ typeI g (liftT d x t) (d*x) (d*B) := by
  unfold typeI
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (block_subset hd B)
    (fun _ _ _ => norm_nonneg _))
  rw [Finset.sum_image (fun _ _ _ _ => Nat.mul_left_cancel hd)]
  apply le_of_eq
  apply sum_congr rfl
  intro m _
  simp only [liftT, if_pos (dvd_mul_right d m), Nat.mul_div_cancel_left _ hd,
    Nat.mul_div_mul_left _ _ hd, shift, mul_assoc]

lemma typeI_window {x d B : ℕ} (hdx : d^20 ≤ x) (hb : B^10 ≤ x^3) :
    (d*B)^3 ≤ d*x := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  calc
    _ = d^30*(B^10)^3 := by ring
    _ ≤ d^30*(x^3)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 3)
    _ = (d^10*x^9)*d^20 := by ring
    _ ≤ (d^10*x^9)*x := Nat.mul_le_mul_left _ hdx
    _ = _ := by ring

lemma typeII_window {x d B : ℕ} (hd : 0 < d) (hdx : d^20 ≤ x)
    (blo : x^3 ≤ B^10) (bhi : B^20 ≤ x^11) :
    (d*x)^2 ≤ (d*B)^7 ∧ (d*B)^28 ≤ (d*x)^19 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hdx
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    calc
      _ = d^20*x^20 := by ring
      _ ≤ d^70*x^21 := Nat.mul_le_mul (Nat.pow_le_pow_right hd (by decide))
          (Nat.pow_le_pow_right hx (by decide))
      _ = d^70*(x^3)^7 := by ring
      _ ≤ d^70*(B^10)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left blo 7)
      _ = _ := by ring
  · apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    have aux : d^45 ≤ x^18 := calc
      _ ≤ d^60 := Nat.pow_le_pow_right hd (by decide)
      _ = (d^20)^3 := by ring
      _ ≤ x^3 := Nat.pow_le_pow_left hdx 3
      _ ≤ x^18 := Nat.pow_le_pow_right hx (by decide)
    calc
      _ = d^140*(B^20)^7 := by ring
      _ ≤ d^140*(x^11)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bhi 7)
      _ = (d^95*x^77)*d^45 := by ring
      _ ≤ (d^95*x^77)*x^18 := Nat.mul_le_mul_left _ aux
      _ = _ := by ring

def Unscaled (g : ℕ → ℂ) (x : ℕ) (U : ℝ) : Prop :=
  (∀ B, 0 < B → B^3 ≤ x → ∀ t, valid t x B → typeI g t x B ≤ U) ∧
  (∀ B, x^2 ≤ B^7 → B^28 ≤ x^19 → ∀ a b, (∀ i, ‖a i‖ ≤ 1) →
    (∀ i, ‖b i‖ ≤ 1) → ‖typeII g a b x B‖ ≤ U)

def Scaled (g : ℕ → ℂ) (x : ℕ) (U : ℝ) : Prop :=
  (∀ B, 0 < B → B^10 ≤ x^3 → ∀ t, valid t x B → typeI g t x B ≤ U) ∧
  (∀ B, x^3 ≤ B^10 → B^20 ≤ x^11 → ∀ a b, (∀ i, ‖a i‖ ≤ 1) →
    (∀ i, ‖b i‖ ≤ 1) → ‖typeII g a b x B‖ ≤ U)

theorem transfer {g : ℕ → ℂ} {d x : ℕ} {U : ℝ} (hd : 0 < d) (hdx : d^20 ≤ x)
    (h : Unscaled g (d*x) U) : Scaled (shift d g) x U := by
  constructor
  · intro B hB hw t ht
    exact le_trans (typeI_scale hd g t x B)
      (h.1 (d*B) (Nat.mul_pos hd hB) (typeI_window hdx hw) _ (liftT_valid hd ht))
  · intro B h₁ h₂ a b ha hb
    obtain ⟨lo,hi⟩ := typeII_window hd hdx h₁ h₂
    rw [typeII_scale hd]
    exact h.2 (d*B) lo hi _ _ (liftA_bound d ha) hb

end
end MoranCount.DMR
end

-- A001101/Fibres.lean
section
open Finset OMA.S_oeis_a001101
namespace MoranCount

def S (u : ℕ) := (Nat.digits 10 u).sum

def width (X : ℕ) := 9 * (Nat.log 10 X + 1)

def candidates (X d : ℕ) : Finset ℕ :=
  (range (X/d+1)).filter (fun p => p.Prime ∧ d*p % 9 = d % 9)

def hits (X d : ℕ) : ℕ :=
  ((candidates X d).filter (fun p => S (d*p) = d)).card

lemma digit_bound {u X : ℕ} (hu : u ≤ X) : S u ≤ width X := by
  by_cases h : u = 0
  · simp [S,h]
  have h₀ := (Nat.digits 10 u).sum_le_card_nsmul 9 (fun _ ha =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) ha))
  rw [Nat.length_digits _ _ (by decide) h, smul_eq_mul, mul_comm] at h₀
  exact h₀.trans (Nat.mul_le_mul_left 9 (Nat.add_le_add_right (Nat.log_mono_right hu) 1))

lemma candidate_bound {X d p : ℕ} (hp : p ∈ candidates X d) : d * p ≤ X := by
  have h : p ≤ X/d := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
  exact (Nat.mul_le_mul_left d h).trans (Nat.mul_div_le X d)

lemma pos_digit_of_moran {u : ℕ} (h : IsMoran u) : 1 ≤ S u := by
  have he : S u * (u / S u) = u := Nat.mul_div_cancel' h.2.1
  have hu := h.1
  by_contra! h'
  rw [show S u = 0 by omega, zero_mul] at he
  omega

open scoped Classical in
theorem fibre (X d : ℕ) (hd : 0 < d) :
    (((range (X+1)).filter IsMoran).filter (fun u => S u = d)).card = hits X d := by
  unfold hits
  refine Finset.card_bij' (fun u _ => u/d) (fun p _ => d*p) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨ha, he⟩ := mem_filter.mp hu
    obtain ⟨hb, hc⟩ := mem_filter.mp ha
    have hdv : d ∣ u := he ▸ (show S u ∣ u from hc.2.1)
    have hp : (u/d).Prime := by rw [← he]; exact hc.2.2
    have hux : u ≤ X := Nat.le_of_lt_succ (mem_range.mp hb)
    apply mem_filter.mpr
    rw [Nat.mul_div_cancel' hdv]
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hux)), hp, ?_⟩, he⟩
    rw [Nat.mul_div_cancel' hdv, ← he]
    exact Nat.modEq_nine_digits_sum u
  · intro p hp
    obtain ⟨ha, he⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp ha).2.1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (candidate_bound ha)), ?_⟩, he⟩
    change 1 ≤ d*p ∧ S (d*p) ∣ d*p ∧ (d*p/S (d*p)).Prime
    rw [he, Nat.mul_div_cancel_left _ hd]
    exact ⟨Nat.mul_pos hd hpr.pos,dvd_mul_right _ _,hpr⟩
  · intro u hu
    obtain ⟨ha, he⟩ := mem_filter.mp hu
    rw [← he]
    exact Nat.mul_div_cancel' (mem_filter.mp ha).2.2.1
  · intro p _
    exact Nat.mul_div_cancel_left p hd

theorem count_layers (X : ℕ) : M X = ∑ d ∈ Icc 1 (width X), hits X d := by
  classical
  unfold M
  rw [Nat.count_eq_card_filter_range]
  have hm : Set.MapsTo S (↑((range (X+1)).filter IsMoran)) (↑(Icc 1 (width X))) := by
    intro u hu
    obtain ⟨ha,hb⟩ := mem_filter.mp hu
    exact mem_Icc.mpr ⟨pos_digit_of_moran hb, digit_bound (Nat.le_of_lt_succ (mem_range.mp ha))⟩
  rw [card_eq_sum_card_fiberwise hm]
  exact sum_congr rfl (fun d h => fibre X d (mem_Icc.mp h).1)

end MoranCount
end

-- A001101/Reference.lean
section
open Finset
namespace MoranCount
noncomputable section

def refSize (X : ℕ) := 9 * (X / 9)
def refCard (X d : ℕ) := ((range (refSize X)).filter (fun i => S (i+1) = d)).card

def levels (X : ℕ) := Icc 1 (width X)
def coeff : ℝ := 2 * Real.log 10 / 3
def scale (X : ℕ) : ℝ := Real.log X ^ 2 / X
def amp (X d : ℕ) : ℝ := coeff * (mass6 (d % 9) : ℝ) / (162 * (X / 9 : ℕ))
def model (X d : ℕ) : ℝ := amp X d * (refCard X d : ℝ)

lemma amp_nonneg (X d : ℕ) : 0 ≤ amp X d := by
  have hc : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold amp coeff
  positivity

lemma S_pos {u : ℕ} (hu : 0 < u) : 1 ≤ S u := by
  have h := Nat.digits_ne_nil_iff_ne_zero (b := 10) |>.mpr hu.ne'
  exact le_trans (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hu.ne'))
    (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem h))

lemma ref_le (X : ℕ) : refSize X ≤ X := Nat.mul_div_le X 9

lemma sum_mass (t : ℕ) :
    ∑ i ∈ range (9*t), mass6 (S (i+1) % 9) = 162*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have he : ∑ i ∈ range 9, mass6 (S (9*t+i+1) % 9) =
        ∑ i ∈ range 9, mass6 ((i+1) % 9) := by
      apply sum_congr rfl
      intro i _
      have hh : S (9*t+i+1) % 9 = (9*t+i+1) % 9 :=
        (Nat.modEq_nine_digits_sum _).symm
      rw [hh, add_assoc, add_comm (9*t), Nat.add_mul_mod_self_left]
    rw [he, show (∑ i ∈ range 9, mass6 ((i+1) % 9)) = 162 by decide]
    omega

theorem ref_mass (X : ℕ) :
    ∑ d ∈ levels X, mass6 (d%9) * refCard X d = 162 * (X/9) := by
  have h : ∀ i ∈ range (refSize X), S (i+1) ∈ levels X := by
    intro i hi
    exact mem_Icc.mpr ⟨S_pos (by omega), digit_bound ((mem_range.mp hi).trans_le (ref_le X))⟩
  have hs := sum_fiberwise_of_maps_to' h (fun d => mass6 (d%9))
  simpa only [sum_const, smul_eq_mul, mul_comm, refCard] using hs.trans (sum_mass (X/9))

theorem model_sum {X : ℕ} (hX : 9 ≤ X) :
    ∑ d ∈ levels X, model X d = coeff := by
  have h : (0 : ℝ) < (X / 9 : ℕ) := by exact_mod_cast (show 0 < X/9 by omega)
  have eq : ∑ d ∈ levels X, (mass6 (d%9) : ℝ) * (refCard X d : ℝ) =
      162 * (X / 9 : ℕ) := by exact_mod_cast ref_mass X
  calc
    _ = coeff / (162 * (X/9 : ℕ)) *
        ∑ d ∈ levels X, (mass6 (d%9) : ℝ) * (refCard X d : ℝ) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro d _
          unfold model amp
          ring
    _ = _ := by rw [eq]; field_simp

lemma actual_sum (X : ℕ) :
    ∑ d ∈ levels X, scale X * (hits X d : ℝ) = (M X : ℝ) * Real.log X ^ 2 / X := by
  rw [← mul_sum, count_layers]
  unfold levels scale
  push_cast
  ring

end
end MoranCount
end

-- A001101/Moments.lean
section
open Finset Real
namespace MoranCount
noncomputable section

def dev (k d : ℕ) : ℝ := 2*(d : ℝ) - 9*(k : ℝ)
def hist (k d : ℕ) := ((range (10^k)).filter (fun u => S u = d)).card

lemma decimal_add {i : ℕ} (hi : i < 10) (u : ℕ) : S (i+10*u) = i + S u := by
  by_cases h : i+10*u = 0
  · have h₁ : i = 0 := by omega
    have h₂ : u = 0 := by omega
    subst i; subst u; simp
  · unfold S
    rw [Nat.digits_of_two_le_of_pos (by decide) (Nat.pos_of_ne_zero h),
      List.sum_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left i u (by decide), Nat.div_eq_of_lt hi, zero_add]

lemma decimal_blocks (n : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ range (10*n), f u) = ∑ a ∈ range n, ∑ i ∈ range 10, f (i+10*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Finset.sum_range_succ _ n]
    simp only [add_comm (10*n)]

lemma moment_eq (k : ℕ) (t : ℝ) :
    (∑ u ∈ range (10^k), exp (t*dev k (S u))) =
    (∑ i ∈ range 10, exp (t*(2*(i:ℝ)-9)))^k := by
  induction k with
  | zero => simp [dev,S]
  | succ k ih =>
    rw [pow_succ', decimal_blocks, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl (fun a _ => ?_)
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [decimal_add (mem_range.mp hi), ← Real.exp_add]
    congr 1
    unfold dev
    push_cast
    ring

lemma moment_digit (t : ℝ) :
    (∑ i ∈ range 10, exp (t*(2*(i:ℝ)-9))) ≤ 10 * exp (81*t^2/2) := by
  let f : ℕ → ℝ := fun i => exp (t*(2*(i:ℝ)-9))
  have h : ∑ i ∈ range 10, (f i + f (10-1-i)) ≤
      ∑ _i ∈ range 10, (2 * exp (81*t^2/2)) := by
    apply sum_le_sum
    intro i hi
    have hi' : i ≤ 9 := by have := mem_range.mp hi; omega
    have hi'' : (i : ℝ) ≤ 9 := by exact_mod_cast hi'
    have he : f (10-1-i) = exp (-(t*(2*(i:ℝ)-9))) := by
      unfold f
      rw [show (10-1-i : ℕ) = 9-i by rfl, Nat.cast_sub hi']
      congr 1; push_cast; ring
    rw [he]
    have hb : (2*(i:ℝ)-9)^2 ≤ 81 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) i, mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
        (sub_nonneg.mpr hi'')]
    have hc : cosh (t*(2*(i:ℝ)-9)) ≤ exp (81*t^2/2) := by
      refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg t)]
    rw [Real.cosh_eq] at hc
    unfold f
    linarith
  rw [sum_add_distrib, sum_range_reflect, sum_const, card_range, nsmul_eq_mul] at h
  change ∑ i ∈ range 10, f i ≤ _
  norm_num at h
  linarith

theorem moment_bound (k : ℕ) (t : ℝ) :
    (∑ u ∈ range (10^k), exp (t*dev k (S u))) ≤ 10^k * exp (81*k*t^2/2) := by
  rw [moment_eq]
  refine le_trans (pow_le_pow_left₀ (by positivity) (moment_digit t) k) ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  exact le_of_eq (by congr 2; ring)

lemma digit_support {u k : ℕ} (h : u < 10^k) : S u ≤ 9*k := by
  by_cases hu : u = 0
  · simp [hu,S]
  exact (digit_bound (le_refl u)).trans
    (Nat.mul_le_mul_left 9 (Nat.log_lt_of_lt_pow hu h))

lemma weighted_hist (k : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ range (9*k+1), hist k d * f d = ∑ u ∈ range (10^k), f (S u) := by
  have h : ∀ u ∈ range (10^k), S u ∈ range (9*k+1) :=
    fun _ hu => mem_range.mpr (Nat.lt_succ_of_le (digit_support (mem_range.mp hu)))
  simpa only [sum_const, nsmul_eq_mul, hist] using sum_fiberwise_of_maps_to' h f

theorem tail_bound {k : ℕ} {s : Finset ℕ} (hs : s ⊆ range (9*k+1))
    (T t : ℝ) (ht : 0 ≤ t) (hout : ∀ d ∈ s, T ≤ |dev k d|) :
    (∑ d ∈ s, (hist k d : ℝ)) ≤ 2*10^k * exp (81*k*t^2/2 - t*T) := by
  let g (d : ℕ) := exp (t*dev k d) + exp (-t*dev k d)
  have he (d : ℕ) (hd : d ∈ s) : exp (t*T) ≤ g d := by
    have h := mul_le_mul_of_nonneg_left (hout d hd) ht
    unfold g
    rcases le_total 0 (dev k d) with hd'|hd'
    · rw [abs_of_nonneg hd'] at h
      exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [abs_of_nonpos hd',mul_neg,← neg_mul] at h
      exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), sum_mul]
  calc
    _ ≤ ∑ d ∈ s, (hist k d : ℝ)*g d :=
      sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (he d hd) (Nat.cast_nonneg _))
    _ ≤ ∑ d ∈ range (9*k+1), (hist k d : ℝ)*g d :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold g; positivity)
    _ ≤ _ := by
      rw [weighted_hist]
      unfold g
      rw [sum_add_distrib]
      have h1 := moment_bound k t
      have h2 := moment_bound k (-t)
      rw [neg_sq] at h2
      linarith

end
end MoranCount
end

-- A001101/Extraction.lean
section
open Finset
namespace MoranCount
noncomputable section

def modulus (X : ℕ) := width X + 9
def root (X : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (modulus X : ℂ))
def phase (X d j u : ℕ) : ℂ := (root X ^ S u / root X ^ d)^j
def refs (X d : ℕ) : Finset ℕ :=
  (range (refSize X)).filter (fun i => (i+1)%9 = d%9)
def primeSpectrum (X d j : ℕ) : ℂ :=
  (scale X : ℂ) * ∑ p ∈ candidates X d, phase X d j (d*p)
def refSpectrum (X d j : ℕ) : ℂ :=
  (amp X d : ℂ) * ∑ i ∈ refs X d, phase X d j (i+1)
def spectralError (X d : ℕ) : ℝ :=
  (∑ j ∈ range (modulus X), ‖primeSpectrum X d j - refSpectrum X d j‖) / modulus X

lemma modulus_pos (X : ℕ) : 0 < modulus X := by unfold modulus; omega
lemma root_primitive (X : ℕ) : IsPrimitiveRoot (root X) (modulus X) :=
  Complex.isPrimitiveRoot_exp _ (modulus_pos X).ne'

lemma orthogonality {N : ℕ} {z : ℂ} (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    (∑ h ∈ range N, (z^i / z^j)^h) = (N : ℂ) * if i = j then 1 else 0 := by
  have hz0 := hz.ne_zero hn.ne'
  by_cases hij : i = j
  · subst i
    simp [div_self (pow_ne_zero j hz0)]
  · have hne : z^i / z^j ≠ 1 := fun h =>
      hij (hz.pow_inj hi hj ((div_eq_one_iff_eq (pow_ne_zero j hz0)).mp h))
    have hp : (z^i / z^j)^N = 1 := by
      rw [div_pow, pow_right_comm z i, pow_right_comm z j N, hz.pow_eq_one]
      simp
    rw [if_neg hij, mul_zero]
    have eq := geom_sum_mul (z^i / z^j) N
    rw [hp, sub_self] at eq
    exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hne)

lemma extract {X d : ℕ} (hd : d ∈ levels X) (s : Finset ℕ) (u : ℕ → ℕ)
    (hu : ∀ i ∈ s, u i ≤ X) (w : ℝ) :
    ∑ j ∈ range (modulus X), (w : ℂ) * ∑ i ∈ s, phase X d j (u i) =
    (modulus X : ℂ) * ((w : ℂ) * (s.filter (fun i => S (u i) = d)).card) := by
  rw [← mul_sum, sum_comm]
  have he : ∀ i ∈ s, (∑ j ∈ range (modulus X), phase X d j (u i)) =
      (modulus X : ℂ) * if S (u i) = d then 1 else 0 := by
    intro i hi
    exact orthogonality (modulus_pos X) (root_primitive X)
      (lt_of_le_of_lt (digit_bound (hu i hi)) (by unfold modulus; omega))
      (lt_of_le_of_lt (mem_Icc.mp hd).2 (by unfold modulus; omega))
  rw [sum_congr rfl he, ← mul_sum, sum_boole]
  ring

lemma prime_extract {X d : ℕ} (hd : d ∈ levels X) :
    ∑ j ∈ range (modulus X), primeSpectrum X d j =
      (modulus X : ℂ) * ((scale X : ℂ) * (hits X d : ℂ)) :=
  extract hd (candidates X d) (fun p => d*p) (fun _ h => candidate_bound h) _

lemma ref_extract {X d : ℕ} (hd : d ∈ levels X) :
    ∑ j ∈ range (modulus X), refSpectrum X d j =
      (modulus X : ℂ) * (model X d : ℂ) := by
  have hs : ((refs X d).filter (fun i => S (i+1) = d)) =
      ((range (refSize X)).filter (fun i => S (i+1) = d)) := by
    ext i
    simp only [refs,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    rw [← h.2]
    exact Nat.modEq_nine_digits_sum _
  unfold refSpectrum
  rw [extract hd (refs X d) (fun i => i+1) (fun i hi =>
    le_trans (mem_range.mp (mem_filter.mp hi).1) (ref_le X)), hs]
  simp [model,refCard]

theorem layer_error {X d : ℕ} (hd : d ∈ levels X) :
    |scale X * (hits X d : ℝ) - model X d| ≤ spectralError X d := by
  have hm : (0 : ℝ) < modulus X := by exact_mod_cast modulus_pos X
  unfold spectralError
  rw [le_div_iff₀ hm, mul_comm]
  have hh := norm_sum_le (range (modulus X))
    (fun j => primeSpectrum X d j - refSpectrum X d j)
  rw [sum_sub_distrib, prime_extract hd, ref_extract hd, ← mul_sub, norm_mul] at hh
  have hc : (scale X : ℂ) * (hits X d : ℂ) - (model X d : ℂ) =
      ((scale X * (hits X d : ℝ) - model X d : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast] at hh
  exact hh

end
end MoranCount
end

-- A001101/Tails.lean
section
open Finset Filter Real Topology
namespace MoranCount
noncomputable section

def len (X : ℕ) := Nat.log 10 X + 1
def cut (k : ℕ) : ℝ := 81*√(k:ℝ) * Real.log k
def centre (X : ℕ) := (levels X).filter (fun d => |dev (len X) d| ≤ cut (len X))
def outside (X : ℕ) := (levels X).filter (fun d => ¬ |dev (len X) d| ≤ cut (len X))
def layer (X d : ℕ) : ℝ := |scale X * hits X d - model X d|
def aggregate (X : ℕ) := ∑ d ∈ centre X, spectralError X d

lemma len_pos (X : ℕ) : 0 < len X := Nat.succ_pos _
lemma pow_above (X : ℕ) : X < 10 ^ len X := Nat.lt_pow_succ_log_self (by decide) X
lemma pow_below {X : ℕ} (hx : 0 < X) : (10:ℝ) ^ len X ≤ 10 * X := by
  have hh := Nat.pow_log_le_self 10 hx.ne'
  unfold len
  rw [pow_succ']
  exact_mod_cast Nat.mul_le_mul_left 10 hh

lemma len_tendsto : Tendsto len atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (10^b)] with X hX
  exact le_trans (Nat.le_log_of_pow_le (by decide : 1 < 10) hX) (Nat.le_succ _)

lemma hits_hist {X d : ℕ} (hd : d ∈ levels X) : hits X d ≤ hist (len X) d := by
  classical
  rw [← fibre X d (mem_Icc.mp hd).1]
  refine card_le_card ?_
  intro u hu
  obtain ⟨ha,he⟩ := mem_filter.mp hu
  have hux := mem_range.mp (mem_filter.mp ha).1
  exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_lt_succ hux).trans_lt (pow_above X)),he⟩

lemma ref_hist (X d : ℕ) : refCard X d ≤ hist (len X) d := by
  refine card_le_card_of_injOn (fun i => i+1) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h)
  intro i hi
  obtain ⟨ha,he⟩ := mem_filter.mp hi
  have hix : i+1 ≤ X := le_trans (mem_range.mp ha) (ref_le X)
  exact mem_filter.mpr ⟨mem_range.mpr (hix.trans_lt (pow_above X)),he⟩

lemma coeff_pos : 0 < coeff := by
  have : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold coeff
  positivity

lemma amp_upper {X : ℕ} (hx : 9 ≤ X) (d : ℕ) : amp X d ≤ 18*coeff/X := by
  have hp : (0:ℝ) < (X/9 : ℕ) := by exact_mod_cast (show 0 < X/9 by omega)
  have hp' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hdiv : (X:ℝ) ≤ 18 * (X/9 : ℕ) := by exact_mod_cast (show X ≤ 18*(X/9) by omega)
  have hm : (mass6 (d%9):ℝ) ≤ 162 := by
    have hh : mass6 (d%9) ≤ 162 := by
      unfold mass6
      refine le_trans (Nat.mul_le_mul_left _ (card_filter_le _ _)) ?_
      simp
    exact_mod_cast hh
  unfold amp
  rw [div_le_div_iff₀ (by positivity) hp']
  calc
    _ ≤ (coeff * 162) * (18 * (X/9 : ℕ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm coeff_pos.le) hdiv (by positivity)
        (mul_nonneg coeff_pos.le (by norm_num))
    _ = _ := by ring

def boundC : ℝ := (Real.log 10)^2 + 18 * coeff
lemma boundC_pos : 0 < boundC := by
  have := coeff_pos
  unfold boundC
  positivity

lemma norm_bound {X : ℕ} (hx : 9 ≤ X) {d : ℕ} (hd : d ∈ levels X) :
    layer X d ≤ (boundC * (len X : ℝ)^2 / X) * hist (len X) d := by
  have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast (len_pos X)
  have hc : 0 ≤ scale X := by unfold scale; positivity
  have hs : scale X + amp X d ≤ boundC * (len X : ℝ)^2 / X := by
    refine le_trans (add_le_add_right (amp_upper hx d) _) ?_
    unfold scale boundC
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hX.le
    have hh : (X:ℝ) ≤ (10:ℝ)^len X := by exact_mod_cast (pow_above X).le
    have hlog := Real.log_le_log hX hh
    rw [Real.log_pow] at hlog
    have ha := pow_le_pow_left₀ (Real.log_natCast_nonneg X) hlog 2
    have hb := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (len X:ℝ)^2 by nlinarith) coeff_pos.le
    nlinarith
  have hm := amp_nonneg X d
  have h1 : (hits X d : ℝ) ≤ (hist (len X) d : ℝ) := by exact_mod_cast hits_hist hd
  have h2 : (refCard X d : ℝ) ≤ (hist (len X) d : ℝ) := by exact_mod_cast ref_hist X d
  unfold layer model
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
  rw [add_mul]
  have hp₁ := mul_nonneg hm (Nat.cast_nonneg (α := ℝ) (refCard X d))
  have hp₂ := mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (hits X d))
  have hm₁ := mul_nonneg hm (Nat.cast_nonneg (α := ℝ) (hist (len X) d))
  have hm₂ := mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (hist (len X) d))
  rw [abs_sub_le_iff]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h1 hc],
    by linarith [mul_le_mul_of_nonneg_left h2 hm]⟩

lemma exp_bound {k : ℝ} (hk : 0 < k) (hl : 1 ≤ Real.log k) :
    exp (81*k*(Real.log k / √k)^2/2 - Real.log k / √k * (81*√k*Real.log k)) ≤
      1 / k^4 := by
  have h₁ : 81*k*(Real.log k / √k)^2/2 = 81*(Real.log k)^2/2 := by
    rw [div_pow,Real.sq_sqrt hk.le]
    field_simp
  have h₂ : Real.log k / √k * (81*√k*Real.log k) = 81*(Real.log k)^2 := by
    have := Real.sqrt_pos.mpr hk
    field_simp
  rw [h₁,h₂]
  calc
    _ ≤ exp (-(Real.log (k^4))) := by
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]
      norm_num
      nlinarith
    _ = _ := by rw [Real.exp_neg,Real.exp_log (by positivity),one_div]

theorem tails {X : ℕ} (hx : 9 ≤ X) (hl : 1 ≤ Real.log (len X)) :
    ∑ d ∈ outside X, layer X d ≤ 20*boundC / (len X : ℝ)^2 := by
  have hx' : 0 < X := by omega
  have hX : (0:ℝ) < X := by exact_mod_cast hx'
  have hk : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have cb := boundC_pos
  have hh : outside X ⊆ range (9*len X + 1) := by
    intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hd).1).2)
  have hw := tail_bound hh (cut (len X)) (Real.log (len X) / √(len X:ℝ))
    (div_nonneg (by linarith) (Real.sqrt_nonneg _))
    (fun d hd => le_of_not_ge (mem_filter.mp hd).2)
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left (pow_below hx') (by norm_num : (0:ℝ) ≤ 2))
    (exp_bound hk hl) (Real.exp_pos _).le (by positivity)
  calc
    _ ≤ ∑ d ∈ outside X, boundC * (len X:ℝ)^2 / X * hist (len X) d :=
      sum_le_sum (fun _ h => norm_bound hx (mem_filter.mp h).1)
    _ = boundC * (len X:ℝ)^2 / X * ∑ d ∈ outside X, (hist (len X) d : ℝ) := by rw [mul_sum]
    _ ≤ boundC * (len X:ℝ)^2 / X * (2*(10*(X:ℝ))*(1/(len X:ℝ)^4)) :=
      mul_le_mul_of_nonneg_left (hw.trans hu) (by positivity)
    _ = _ := by field_simp; ring

theorem count_control {X : ℕ} (hx : 9 ≤ X) (hl : 1 ≤ Real.log (len X)) :
    |(M X : ℝ) * Real.log X ^ 2 / X - coeff| ≤ aggregate X + 20*boundC / (len X:ℝ)^2 := by
  have h₀ : |(M X : ℝ) * Real.log X ^ 2 / X - coeff| ≤ ∑ d ∈ levels X, layer X d := by
    rw [← actual_sum X, ← model_sum hx, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hs : ∑ d ∈ levels X, layer X d =
      (∑ d ∈ centre X, layer X d) + ∑ d ∈ outside X, layer X d :=
    (sum_filter_add_sum_filter_not (levels X)
      (fun d => |dev (len X) d| ≤ cut (len X)) (layer X)).symm
  rw [hs] at h₀
  exact h₀.trans (add_le_add (sum_le_sum (fun _ h => layer_error (mem_filter.mp h).1))
    (tails hx hl))

theorem lenR_tendsto : Tendsto (fun X => (len X : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp len_tendsto

theorem count_from_spectrum (h : Tendsto aggregate atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (M X : ℝ) * Real.log X ^ 2 / X) atTop (𝓝 coeff) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp lenR_tendsto).const_div_atTop
    (20*boundC)
  have hu := h.add ht
  rw [zero_add] at hu
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hu
  filter_upwards [eventually_ge_atTop 9,
    (Real.tendsto_log_atTop.comp lenR_tendsto).eventually (eventually_ge_atTop 1)]
    with X hx hl
  rw [Real.norm_eq_abs]
  exact count_control hx hl

theorem root_from_spectrum (h : Tendsto aggregate atTop (𝓝 0)) :
    (type_of% @OMA.S_oeis_a001101.main) := of_count (count_from_spectrum h)

end
end MoranCount
end

-- A001101/Arcs.lean
section
open Finset Filter Real Topology
namespace MoranCount
noncomputable section

def u (X : ℕ) : ℝ := √(√(len X:ℝ))
def l (X : ℕ) : ℝ := Real.log (len X)
def arc (X r : ℕ) : Finset ℕ :=
  (range (modulus X)).filter (fun j =>
    |(j : ℝ) - r*((len X : ℝ)+1)| ≤ 100 * (u X)^2 * (l X)^2)
def major (X : ℕ) := (range 10).biUnion (arc X)
def minor (X : ℕ) := range (modulus X) \ major X

lemma u_ge (X : ℕ) : 1 ≤ u X :=
  Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast len_pos X))
lemma u_pos (X : ℕ) : 0 < u X := lt_of_lt_of_le zero_lt_one (u_ge X)
lemma u_sq (X : ℕ) : (u X)^2 = √(len X:ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
lemma modulus_ge (X : ℕ) : (u X)^4 ≤ (modulus X : ℝ) := by
  rw [show (u X)^4 = ((u X)^2)^2 by ring, u_sq, Real.sq_sqrt (by positivity)]
  exact_mod_cast (show len X ≤ modulus X by unfold len modulus width; omega)

lemma card_diam {s : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ s, ∀ b ∈ s, (b:ℝ) - a ≤ D) : (s.card:ℝ) ≤ D + 1 := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simp [he]; linarith
  have hb : s ⊆ Icc (s.min' hs) (s.max' hs) :=
    fun i hi => mem_Icc.mpr ⟨s.min'_le i hi,s.le_max' i hi⟩
  have hc := card_le_card hb
  rw [Nat.card_Icc] at hc
  have hmin := s.min'_le (s.max' hs) (s.max'_mem hs)
  have hh := h _ (s.min'_mem hs) _ (s.max'_mem hs)
  have he : (s.card:ℝ) ≤ (((s.max' hs)+1-(s.min' hs) : ℕ):ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at he
  linarith

lemma centre_bound {X : ℕ} (hl : 1 ≤ l X) :
    ((centre X).card:ℝ) ≤ 82 * (u X)^2 * l X := by
  have h₁ : 1 ≤ (u X)^2 * l X :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (u_ge X)) hl
  apply le_trans (b := 81 * (u X)^2 * l X + 1)
  · have hpos : 0 < l X := by linarith
    apply card_diam (by positivity)
    intro a ha b hb
    have h₂ := (abs_le.mp (mem_filter.mp ha).2).1
    have h₃ := (abs_le.mp (mem_filter.mp hb).2).2
    unfold dev cut at h₂ h₃
    rw [u_sq]
    unfold l
    linarith
  · linarith

lemma major_subset (X : ℕ) : major X ⊆ range (modulus X) := by
  intro j hj
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hj
  exact (mem_filter.mp hr).1

lemma major_bound {X : ℕ} (hl : 1 ≤ l X) :
    ((major X).card:ℝ) ≤ 2010 * (u X)^2 * (l X)^2 := by
  have h₁ : 1 ≤ (u X)^2 * (l X)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (u_ge X)) (one_le_pow₀ hl)
  have h₂ (r : ℕ) : ((arc X r).card:ℝ) ≤ 201 * (u X)^2 * (l X)^2 := by
    apply le_trans (b := 200 * (u X)^2 * (l X)^2 + 1)
    · apply card_diam (by positivity)
      intro a ha b hb
      linarith [(abs_le.mp (mem_filter.mp ha).2).1,(abs_le.mp (mem_filter.mp hb).2).2]
    · linarith
  calc
    _ ≤ ∑ r ∈ range 10, ((arc X r).card:ℝ) := by
      unfold major
      exact_mod_cast (Finset.card_biUnion_le (s := range 10) (t := arc X))
    _ ≤ ∑ _r ∈ range 10, 201 * (u X)^2 * (l X)^2 := sum_le_sum (fun r _ => h₂ r)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

lemma rate_zero : Tendsto (fun X => (l X)^5 / u X) atTop (𝓝 0) := by
  have hu : Tendsto u atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp lenR_tendsto)
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero).comp hu).const_mul
    ((4:ℝ)^5)
  rw [mul_zero] at h
  refine h.congr (fun X => ?_)
  simp only [Function.comp_def,one_mul,add_zero,u,l,Real.log_sqrt (Real.sqrt_nonneg _),
    Real.log_sqrt (Nat.cast_nonneg _)]
  ring

def spectralFor (gap : ℕ → ℕ → ℕ → ℂ) (X d : ℕ) : ℝ :=
  (∑ j ∈ range (modulus X), ‖gap X d j‖) / modulus X
def aggregateFor (gap : ℕ → ℕ → ℕ → ℂ) (X : ℕ) :=
  ∑ d ∈ centre X, spectralFor gap X d

def MajorFor (gap : ℕ → ℕ → ℕ → ℂ) (C : ℝ) (X : ℕ) : Prop :=
  ∀ d ∈ centre X, ∀ j ∈ major X,
    ‖gap X d j‖ ≤ C * (l X)^2 / u X
def MinorFor (gap : ℕ → ℕ → ℕ → ℂ) (C : ℝ) (X : ℕ) : Prop :=
  ∀ d ∈ centre X, ∀ j ∈ minor X,
    ‖gap X d j‖ ≤ C * (l X)^4 / (u X)^3

variable {gap : ℕ → ℕ → ℕ → ℂ}

theorem spectrum_bound {C : ℝ} {X : ℕ} (hc : 0 ≤ C) (hl : 1 ≤ l X)
    (h₁ : MajorFor gap C X) (h₂ : MinorFor gap C X) {d : ℕ} (hd : d ∈ centre X) :
    spectralFor gap X d ≤ 2011 * C * (l X)^4 / (u X)^3 := by
  have hu := u_pos X
  have hm : (0:ℝ) < modulus X := by exact_mod_cast modulus_pos X
  let f (j : ℕ) := ‖gap X d j‖
  have hminor : ((minor X).card : ℝ) ≤ modulus X := by
    exact_mod_cast le_trans (card_le_card (sdiff_subset (s := range (modulus X)) (t := major X)))
      (card_range _).le
  have ha : (∑ j ∈ minor X, f j) ≤ modulus X * (C * (l X)^4 / (u X)^3) := by
    have h := sum_le_card_nsmul (minor X) f _ (h₂ d hd)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hminor (by positivity))
  have hb : (∑ j ∈ major X, f j) ≤ modulus X * (2010 * C * (l X)^4 / (u X)^3) := by
    have h := sum_le_card_nsmul (major X) f _ (h₁ d hd)
    rw [nsmul_eq_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (major_bound hl) (by positivity)).trans ?_)
    exact le_trans (le_of_eq (show 2010 * (u X)^2 * (l X)^2 * (C * (l X)^2 / u X) =
      (u X)^4 * (2010 * C * (l X)^4 / (u X)^3) by field_simp))
      (mul_le_mul_of_nonneg_right (modulus_ge X) (by positivity))
  change (∑ j ∈ range (modulus X), f j) / (modulus X:ℝ) ≤ _
  rw [div_le_iff₀ hm, ← sum_sdiff (major_subset X)]
  exact (add_le_add ha hb).trans (le_of_eq (by ring))

theorem aggregateFor_bound {C : ℝ} {X : ℕ} (hc : 0 ≤ C) (hl : 1 ≤ l X)
    (h₁ : MajorFor gap C X) (h₂ : MinorFor gap C X) :
    aggregateFor gap X ≤ (82*2011*C) * ((l X)^5 / u X) := by
  have hu := u_pos X
  have h := sum_le_card_nsmul (centre X) (spectralFor gap X) _
    (fun _ hd => spectrum_bound (gap := gap) hc hl h₁ h₂ hd)
  rw [nsmul_eq_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (centre_bound hl) (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)

theorem aggregateFor_zero {C : ℝ} (hc : 0 ≤ C)
    (hma : ∀ᶠ X in atTop, MajorFor gap C X)
    (hmi : ∀ᶠ X in atTop, MinorFor gap C X) :
    Tendsto (aggregateFor gap) atTop (𝓝 0) := by
  have hz := rate_zero.const_mul (82*2011*C)
  rw [mul_zero] at hz
  apply squeeze_zero' _ _ hz
  · exact Eventually.of_forall (fun X => by unfold aggregateFor spectralFor; positivity)
  · filter_upwards [hma,hmi,(Real.tendsto_log_atTop.comp lenR_tendsto).eventually
      (eventually_ge_atTop 1)] with X h₁ h₂ hl
    exact aggregateFor_bound (gap := gap) hc hl h₁ h₂

def unadjusted (X d j : ℕ) := primeSpectrum X d j - refSpectrum X d j
abbrev MajorEstimate := MajorFor unadjusted
abbrev MinorEstimate := MinorFor unadjusted
theorem aggregate_zero {C : ℝ} (hc : 0 ≤ C)
    (hma : ∀ᶠ X in atTop, MajorEstimate C X)
    (hmi : ∀ᶠ X in atTop, MinorEstimate C X) :
    Tendsto aggregate atTop (𝓝 0) := aggregateFor_zero (gap := unadjusted) hc hma hmi

theorem root_from_arcs {C : ℝ} (hc : 0 ≤ C)
    (hma : ∀ᶠ X in atTop, MajorEstimate C X)
    (hmi : ∀ᶠ X in atTop, MinorEstimate C X) :
    (type_of% @OMA.S_oeis_a001101.main) := root_from_spectrum (aggregate_zero hc hma hmi)
end
end MoranCount
end

-- A001101/Balanced.lean
section
open Finset Real Filter Topology
namespace MoranCount
noncomputable section

def offset (X d : ℕ) : ℝ := scale X * (candidates X d).card / (X/9 : ℕ)
def balanced (X d j : ℕ) : ℂ := primeSpectrum X d j -
  (offset X d : ℂ) * ∑ i ∈ refs X d, phase X d j (i+1)
def primeMass (X d : ℕ) : ℝ := scale X * (candidates X d).card
def expected (d : ℕ) : ℝ := coeff * (mass6 (d%9) : ℝ) / 162

lemma matched_error {X d : ℕ} (hd : d ∈ levels X) :
    |scale X * (hits X d : ℝ) - offset X d * (refCard X d : ℝ)| ≤ spectralFor balanced X d := by
  have hs : ((refs X d).filter (fun i => S (i+1) = d)) =
      ((range (refSize X)).filter (fun i => S (i+1) = d)) := by
    ext i
    simp only [refs,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    rw [← h.2]
    exact Nat.modEq_nine_digits_sum _
  have hm : (0 : ℝ) < modulus X := by exact_mod_cast modulus_pos X
  unfold spectralFor
  rw [le_div_iff₀ hm, mul_comm]
  have hh := norm_sum_le (range (modulus X)) (balanced X d)
  unfold balanced at *
  rw [sum_sub_distrib, prime_extract hd, extract hd (refs X d) (fun i => i+1)
    (fun _ hi => le_trans (mem_range.mp (mem_filter.mp hi).1) (ref_le X)), hs,
    ← mul_sub, norm_mul] at hh
  change ‖(modulus X : ℂ)‖ * ‖(scale X : ℂ) * (hits X d : ℂ) -
    (offset X d : ℂ) * (refCard X d : ℂ)‖ ≤ _ at hh
  have hc : (scale X : ℂ) * (hits X d : ℂ) - (offset X d : ℂ) * (refCard X d : ℂ) =
      ((scale X * (hits X d : ℝ) - offset X d * (refCard X d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast] at hh
  exact hh

theorem reference_budget (X : ℕ) :
    (∑ d ∈ centre X, (refCard X d : ℝ)) ≤ 9 * (X/9 : ℕ) := by
  have h : ∀ i ∈ range (refSize X), S (i+1) ∈ levels X := by
    intro i hi
    exact mem_Icc.mpr ⟨S_pos (by omega), digit_bound ((mem_range.mp hi).trans_le (ref_le X))⟩
  have hf := card_eq_sum_card_fiberwise (f := fun i => S (i+1)) (s := range (refSize X)) (t := levels X) h
  have hh : ∑ d ∈ levels X, refCard X d = 9 * (X/9) := by
    simpa [refCard,refSize] using hf.symm
  have hu : ∑ d ∈ centre X, refCard X d ≤ 9 * (X/9) :=
    le_trans (sum_le_sum_of_subset_of_nonneg (show centre X ⊆ levels X from filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)) hh.le
  exact_mod_cast hu
lemma correction {X : ℕ} (d : ℕ) (hd : d ∈ centre X) :
    layer X d ≤ spectralFor balanced X d +
      (|primeMass X d - expected d|/(X/9 : ℕ)) * (refCard X d : ℝ) := by
  have h₀ := matched_error (mem_filter.mp hd).1
  have eq : |offset X d - amp X d| = |primeMass X d - expected d| / (X / 9 : ℕ) := by
    have hh : offset X d - amp X d = (primeMass X d - expected d) / (X/9 : ℕ) := by
      unfold offset amp primeMass expected
      ring
    rw [hh,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (X/9))]
  unfold layer model
  apply le_trans (abs_sub_le _ (offset X d * (refCard X d:ℝ)) _)
  apply add_le_add h₀
  rw [← sub_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (refCard X d)), eq]

theorem compensated_bound {X : ℕ} (hx : 9 ≤ X) (hl : 1 ≤ l X)
    {ε : ℝ} (he : 0 ≤ ε) (hp : ∀ d ∈ centre X, |primeMass X d - expected d| ≤ ε) :
    |(M X : ℝ)*Real.log X^2/X - coeff| ≤
      aggregateFor balanced X + 9*ε + 20*boundC/(len X:ℝ)^2 := by
  have h₀ : |(M X : ℝ) * Real.log X ^ 2 / X - coeff| ≤ ∑ d ∈ levels X, layer X d := by
    rw [← actual_sum X, ← model_sum hx, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hs : ∑ d ∈ levels X, layer X d =
      (∑ d ∈ centre X, layer X d) + ∑ d ∈ outside X, layer X d :=
    (sum_filter_add_sum_filter_not (levels X)
      (fun d => |dev (len X) d| ≤ cut (len X)) (layer X)).symm
  rw [hs] at h₀
  refine h₀.trans (add_le_add ?_ (tails hx hl))
  have hb : (0:ℝ) < (X/9 : ℕ) := by exact_mod_cast (show 0 < X/9 by omega)
  have hu (d : ℕ) (hd : d ∈ centre X) : layer X d ≤ spectralFor balanced X d +
      ε / (X/9 : ℕ) * (refCard X d : ℝ) :=
    (correction d hd).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hp d hd) hb.le) (Nat.cast_nonneg _)))
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (reference_budget X)
    (div_nonneg he hb.le)).trans ?_)
  exact le_of_eq (by field_simp)

theorem root_balanced {C : ℝ} (hc : 0 ≤ C)
    (hma : ∀ᶠ X in atTop, MajorFor balanced C X)
    (hmi : ∀ᶠ X in atTop, MinorFor balanced C X)
    (hp : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ X in atTop,
      0 ≤ ε X ∧ ∀ d ∈ centre X, |primeMass X d - expected d| ≤ ε X) :
    (type_of% @OMA.S_oeis_a001101.main) := by
  obtain ⟨ε, hε, hbound⟩ := hp
  have hz := aggregateFor_zero (gap := balanced) hc hma hmi
  have ht := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp lenR_tendsto).const_div_atTop
    (20*boundC)
  have hu := (hz.add (hε.const_mul 9)).add ht
  rw [mul_zero, zero_add, zero_add] at hu
  apply of_count
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hu
  filter_upwards [eventually_ge_atTop 9, hbound,
    (Real.tendsto_log_atTop.comp lenR_tendsto).eventually (eventually_ge_atTop 1)]
    with X hx hX hl
  rw [Real.norm_eq_abs]
  exact compensated_bound hx hl hX.1 hX.2

end
end MoranCount
end

-- A001101/Progressions.lean
section
open Finset Filter Real Chebyshev ArithmeticFunction Topology
namespace MoranCount.AP
noncomputable section

def weighted (q a n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), if i % q = a then vonMangoldt i else 0
def counted (q a n : ℕ) : ℕ :=
  ((range (n+1)).filter (fun i => i.Prime ∧ i%q=a)).card

lemma weighted_limit {q a : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q) (ha' : a < q) :
    Tendsto (fun n => weighted q a n / n) atTop (𝓝 (1/(q.totient:ℝ))) := by
  have hw := (WeakPNT_AP hq ha ha').comp (tendsto_add_atTop_nat 1)
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have h := hw.mul ht
  rw [add_zero,mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  change weighted q a n / ((n+1:ℕ):ℝ) * (1+1/(n:ℝ)) = weighted q a n / n
  rw [Nat.cast_succ]
  field_simp

lemma count_sandwich (q a n : ℕ) :
    weighted q a n - (psi n - theta n) ≤ (counted q a n : ℝ)*Real.log n ∧
    (counted q a n : ℝ)*Real.log n ≤ weighted q a n +
      ((n.primeCounting:ℝ)*Real.log n - theta n) := by
  have hpsi : psi n = ∑ i ∈ range (n+1), vonMangoldt i := by
    rw [psi_eq_sum_Icc,Nat.floor_natCast,Nat.range_succ_eq_Icc_zero]
  have htheta : theta n =
      ∑ i ∈ range (n+1), if i.Prime then Real.log i else 0 := by
    rw [theta_eq_sum_Icc,Nat.floor_natCast,Nat.range_succ_eq_Icc_zero,sum_filter]
  have hp : (n.primeCounting:ℝ)*Real.log n =
      ∑ i ∈ range (n+1), if i.Prime then Real.log n else 0 := by
    rw [← sum_filter, sum_const,nsmul_eq_mul,Nat.range_succ_eq_Icc_zero,
      ← Nat.primesLE_eq_filter_Icc_zero, Nat.primesLE_card_eq_primeCounting]
  have hcount : (counted q a n : ℝ)*Real.log n =
      ∑ i ∈ range (n+1), if i.Prime ∧ i%q=a then Real.log n else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [hp,htheta,hpsi,hcount]
  unfold weighted
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  constructor <;> apply sum_le_sum <;> intro i hi
  all_goals
    have h0 : 0 ≤ (vonMangoldt i : ℝ) := vonMangoldt_nonneg
    by_cases h : i.Prime
    · have hpos : (0:ℝ) < i := by exact_mod_cast h.pos
      have hn : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      have hlog := Real.log_le_log hpos hn
      by_cases he : i%q=a <;> simp [h,he,vonMangoldt_apply_prime h]
      linarith
    · by_cases he : i%q=a <;> simp [h,he]

lemma psi_error_limit :
    Tendsto (fun n : ℕ => (psi n-theta n)/(n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  apply squeeze_zero' (Eventually.of_forall (fun n : ℕ =>
    div_nonneg (sub_nonneg.mpr (theta_le_psi n)) (Nat.cast_nonneg n))) _
    ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop C)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  refine (div_le_div_of_nonneg_right (hC n) hpos.le).trans ?_
  change C * √(n:ℝ) / (n:ℝ) ≤ C / √(n:ℝ)
  have hs := Real.sqrt_pos.mpr hpos
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hpos.le]

lemma pi_error_limit :
    Tendsto (fun n : ℕ => ((n.primeCounting:ℝ)*Real.log n-theta n)/(n:ℝ)) atTop (𝓝 0) := by
  have hi := integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine hi.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl := Real.log_pos (by linarith : (1:ℝ) < n)
  have hx := primeCounting_eq_theta_div_log_add_integral h
  rw [Nat.floor_natCast] at hx
  simp only [Function.comp_apply,hx]
  field_simp
  ring

theorem count_limit {q a : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q) (ha' : a < q) :
    Tendsto (fun n => (counted q a n : ℝ)*Real.log n/n)
      atTop (𝓝 (1/(q.totient:ℝ))) := by
  have hl := (weighted_limit hq ha ha').sub psi_error_limit
  have hu := (weighted_limit hq ha ha').add pi_error_limit
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro n
    simp only [← sub_div]
    exact div_le_div_of_nonneg_right (count_sandwich q a n).1 (Nat.cast_nonneg n)
  · intro n
    simp only [← add_div]
    exact div_le_div_of_nonneg_right (count_sandwich q a n).2 (Nat.cast_nonneg n)

end
end MoranCount.AP

namespace MoranCount.AP
noncomputable section
lemma mod_class (d p : ℕ) :
    (d*p % 9 = d%9) ↔
      (if d%9 = 0 then p%1=0 else if d%3=0 then p%3=1 else p%9=1) := by
  have aux : ∀ u v : Fin 9, ((u:ℕ)*v % 9 = u) ↔
      (if (u:ℕ) = 0 then (v:ℕ)%1=0 else if (u:ℕ)%3=0 then (v:ℕ)%3=1 else (v:ℕ)=1) := by
    decide
  have h := aux ⟨d%9, Nat.mod_lt _ (by decide)⟩ ⟨p%9, Nat.mod_lt _ (by decide)⟩
  change (d%9 * (p%9) % 9 = d%9) ↔
      (if d%9=0 then (p%9)%1=0 else if (d%9)%3=0 then (p%9)%3=1 else (p%9)=1) at h
  rw [Nat.mul_mod]
  simpa only [show p%9%1=p%1 by omega, show p%9%3=p%3 by omega, show d%9%3=d%3 by omega] using h

lemma cand_cases (X d : ℕ) :
    (candidates X d).card = if d%9=0 then counted 1 0 (X/d)
      else if d%3=0 then counted 3 1 (X/d) else counted 9 1 (X/d) := by
  unfold candidates counted
  by_cases h : d%9=0
  · simp only [if_pos h, mod_class]
  · by_cases h' : d%3=0
    · simp only [if_neg h, if_pos h', mod_class]
    · simp only [if_neg h, if_neg h', mod_class]

lemma expected_cases (d : ℕ) :
    expected d = if d%9=0 then coeff/3
      else if d%3=0 then coeff/6 else coeff/18 := by
  have h := mass_classes ⟨d%9,Nat.mod_lt _ (by decide)⟩
  change mass6 (d%9) = if d%9=0 then 54 else if 3 ∣ (d%9) then 27 else 9 at h
  simp only [Nat.dvd_iff_mod_eq_zero,show d%9%3=d%3 by omega] at h
  unfold expected
  rw [h]
  split_ifs <;> push_cast <;> ring
end
end MoranCount.AP
end

-- A001101/Scales.lean
section
open Filter Finset Real Topology
namespace MoranCount.AP
noncomputable section

lemma logLen : Tendsto (fun X : ℕ => Real.log X / len X) atTop (𝓝 (Real.log 10)) := by
  have hl := lenR_tendsto.const_div_atTop (Real.log 10)
  have hh := (tendsto_const_nhds (x := Real.log 10) (f := (atTop : Filter ℕ))).sub hl
  rw [sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hk : (0:ℝ) < len X := by exact_mod_cast len_pos X
    have h0 : 0 < X := hX
    have he : (10:ℝ)^(Nat.log 10 X) ≤ (X:ℝ) := by exact_mod_cast Nat.pow_log_le_self 10 h0.ne'
    have hlog := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at hlog
    rw [sub_le_iff_le_add,← add_div, le_div_iff₀ hk]
    unfold len
    push_cast
    linarith
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hk : (0:ℝ) < len X := by exact_mod_cast len_pos X
    have he : (X:ℝ) ≤ (10:ℝ)^(len X) := by exact_mod_cast (pow_above X).le
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < X from hX)) he
    rw [Real.log_pow] at hlog
    rw [div_le_iff₀ hk]
    linarith

lemma window_shrinks :
    Tendsto (fun X : ℕ => cut (len X) / (2*(len X:ℝ))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (Real.tendsto_sqrt_atTop.comp lenR_tendsto)).const_mul 81
  rw [mul_zero] at h
  refine h.congr (fun X => ?_)
  have hk : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have hs := Real.sqrt_pos.mpr hk
  simp only [Function.comp_def,cut,one_mul,add_zero,pow_one,Real.log_sqrt hk.le]
  field_simp
  rw [Real.sq_sqrt hk.le]

lemma dLen {d : ℕ → ℕ} (hd : ∀ᶠ X in atTop, d X ∈ centre X) :
    Tendsto (fun X => (d X:ℝ)/len X) atTop (𝓝 (9/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ window_shrinks
  filter_upwards [hd] with X hX
  have hm := (mem_filter.mp hX).2
  have hk : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have eq : (d X:ℝ)/len X - 9/2 = dev (len X) (d X) / (2*(len X:ℝ)) := by
    unfold dev
    field_simp
  rw [Real.norm_eq_abs, eq, abs_div, abs_of_pos (show 0 < 2*(len X:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right hm (by positivity)

lemma logD {d : ℕ → ℕ} (hd : ∀ᶠ X in atTop, d X ∈ centre X) :
    Tendsto (fun X : ℕ => Real.log X / d X) atTop (𝓝 (coeff/3)) := by
  have h := logLen.div (dLen hd) (by norm_num)
  rw [show Real.log 10 / (9/2) = coeff/3 by unfold coeff; ring] at h
  refine h.congr' ?_
  filter_upwards [hd] with X hX
  have hk : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have hp : (0:ℝ) < d X := by exact_mod_cast (show 0 < d X from (mem_Icc.mp (mem_filter.mp hX).1).1)
  simp only [Pi.div_apply]
  field_simp

lemma dAtTop {d : ℕ → ℕ} (hd : ∀ᶠ X in atTop, d X ∈ centre X) :
    Tendsto (fun X => (d X:ℝ)) atTop atTop := by
  refine ((dLen hd).pos_mul_atTop (by norm_num) lenR_tendsto).congr (fun X => ?_)
  have hk : (0:ℝ) < len X := by exact_mod_cast len_pos X
  field_simp

lemma logId : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

lemma dOverX {d : ℕ → ℕ} (hd : ∀ᶠ X in atTop, d X ∈ centre X) :
    Tendsto (fun X => (d X:ℝ)/X) atTop (𝓝 0) := by
  have h := (logId.comp (tendsto_natCast_atTop_atTop (R := ℝ))).div (logD hd)
    (div_pos coeff_pos (by norm_num : (0:ℝ) < 3)).ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hd] with X hx hx'
  have hp : (0:ℝ) < d X := by exact_mod_cast (show 0 < d X from (mem_Icc.mp (mem_filter.mp hx').1).1)
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hl := Real.log_pos hx1
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp

def Y (d : ℕ → ℕ) (X : ℕ) := X / d X

lemma ratioFloor {d : ℕ → ℕ} (hd : ∀ᶠ X in atTop, d X ∈ centre X) :
    Tendsto (fun X => (Y d X:ℝ) * d X / X) atTop (𝓝 1) := by
  have hl := (dOverX hd).const_sub 1
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1,hd] with X hx hx'
    have hp : 0 < d X := (mem_Icc.mp (mem_filter.mp hx').1).1
    have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hx)
    have hf : X ≤ X/d X * d X + d X := by
      have h := Nat.mod_add_div X (d X)
      rw [mul_comm] at h
      have := Nat.mod_lt X hp
      omega
    rw [sub_le_iff_le_add,← add_div, le_div_iff₀ hX,one_mul]
    unfold Y
    exact_mod_cast hf
  · filter_upwards [eventually_ge_atTop 1] with X hx
    have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hx)
    rw [div_le_iff₀ hX,one_mul]
    unfold Y
    exact_mod_cast Nat.div_mul_le_self X (d X)

lemma Y_atTop {d : ℕ → ℕ} (hd : ∀ᶠ X in atTop, d X ∈ centre X) :
    Tendsto (Y d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have h := (dOverX hd).const_mul (b:ℝ)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 1, hd, h.eventually_le_const zero_lt_one] with X hp hh hx
  have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hp)
  have h₁ : 0 < d X := (mem_Icc.mp (mem_filter.mp hh).1).1
  rw [← mul_div_assoc, div_le_iff₀ hX, one_mul] at hx
  exact (Nat.le_div_iff_mul_le h₁).mpr (by exact_mod_cast hx)

lemma logY_ratio {d : ℕ → ℕ} (hd : ∀ᶠ X in atTop, d X ∈ centre X) :
    Tendsto (fun X : ℕ => Real.log (Y d X) / Real.log X) atTop (𝓝 1) := by
  have h1 := ((ratioFloor hd).log one_ne_zero).div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h2 := (logId.comp (dAtTop hd)).div (logD hd)
    (div_pos coeff_pos (by norm_num : (0:ℝ)<3)).ne'
  have h := (h1.sub h2).add_const 1
  rw [zero_div, sub_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [hd, eventually_ge_atTop 2, (Y_atTop hd).eventually_ge_atTop 1] with X hd' hx hy
  have hd0 : (0:ℝ) < d X := by exact_mod_cast (show 0 < d X from (mem_Icc.mp (mem_filter.mp hd').1).1)
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hx0 : (0:ℝ) < X := by linarith
  have hy0 : (0:ℝ) < Y d X := by exact_mod_cast (show 0 < Y d X from hy)
  have hl := Real.log_pos hx1
  simp only [Pi.div_apply, Function.comp_apply,
    Real.log_div (mul_pos hy0 hd0).ne' hx0.ne', Real.log_mul hy0.ne' hd0.ne']
  field_simp
  ring

lemma prime_class_limit {d : ℕ → ℕ} (hd : ∀ᶠ X in atTop, d X ∈ centre X)
    {q a : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q) (ha' : a < q) :
    Tendsto (fun X : ℕ => scale X * counted q a (Y d X))
       atTop (𝓝 (1/(q.totient:ℝ) * (coeff/3))) := by
  have hl := (count_limit hq ha ha').comp (Y_atTop hd)
  have h := ((hl.mul (ratioFloor hd)).mul (logD hd)).div (logY_ratio hd) one_ne_zero
  rw [mul_one,div_one] at h
  refine h.congr' ?_
  filter_upwards [hd,eventually_ge_atTop 2,(Y_atTop hd).eventually_ge_atTop 2] with X hd' hx hy
  have hd0 : (0:ℝ) < d X := by exact_mod_cast (show 0 < d X from (mem_Icc.mp (mem_filter.mp hd').1).1)
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hx0 : (0:ℝ) < X := by linarith
  have hy1 : (1:ℝ) < Y d X := by exact_mod_cast (show 1 < Y d X from hy)
  have hy0 : (0:ℝ) < Y d X := by linarith
  have hlx := Real.log_pos hx1
  have hly := Real.log_pos hy1
  simp only [scale,Pi.div_apply,Function.comp_apply]
  field_simp

theorem along_centre {d : ℕ → ℕ} (hd : ∀ᶠ X in atTop, d X ∈ centre X) :
    Tendsto (fun X => |primeMass X (d X) - expected (d X)|) atTop (𝓝 0) := by
  have h₁ := prime_class_limit hd (q:=1) (a:=0) (by decide) (by decide) (by decide)
  have h₃ := prime_class_limit hd (q:=3) (a:=1) (by decide) (by decide) (by decide)
  have h₉ := prime_class_limit hd (q:=9) (a:=1) (by decide) (by decide) (by decide)
  rw [show Nat.totient 1 = 1 by decide, Nat.cast_one,div_one,one_mul] at h₁
  rw [show Nat.totient 3 = 2 by decide, show 1/((2:ℕ):ℝ)*(coeff/3) = coeff/6 by push_cast; ring] at h₃
  rw [show Nat.totient 9 = 6 by decide, show 1/((6:ℕ):ℝ)*(coeff/3) = coeff/18 by push_cast; ring] at h₉
  rw [tendsto_iff_norm_sub_tendsto_zero] at h₁ h₃ h₉
  have hh := (h₁.add h₃).add h₉
  rw [zero_add, zero_add] at hh
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ hh
  filter_upwards with X
  simp only [primeMass,cand_cases,expected_cases,Real.norm_eq_abs,Y]
  split_ifs <;> linarith [abs_nonneg (scale X * (counted 1 0 (X/d X) : ℝ) - coeff/3),
    abs_nonneg (scale X * (counted 3 1 (X/d X) : ℝ) - coeff/6),
    abs_nonneg (scale X * (counted 9 1 (X/d X) : ℝ) - coeff/18)]

end
end MoranCount.AP
end

-- A001101/Closure.lean
section
open Finset Filter Real Topology
namespace MoranCount
noncomputable section

lemma centre_nonempty : ∀ᶠ X in atTop, (centre X).Nonempty := by
  filter_upwards [(Real.tendsto_log_atTop.comp lenR_tendsto).eventually_ge_atTop 1] with X hl
  have hk := len_pos X
  refine ⟨9 * len X / 2, mem_filter.mpr ⟨?_,?_⟩⟩
  · change 9 * len X / 2 ∈ Icc 1 (9*len X)
    exact mem_Icc.mpr (by omega)
  · have hs : (1:ℝ) ≤ √(len X:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hk)
    have h₁ : 2*((9*len X/2:ℕ):ℝ) ≤ 9*(len X:ℝ) := by
      exact_mod_cast (show 2*(9*len X/2) ≤ 9*len X by omega)
    have h₂ : 9*(len X:ℝ) ≤ 2*((9*len X/2:ℕ):ℝ)+1 := by
      exact_mod_cast (show 9*len X ≤ 2*(9*len X/2)+1 by omega)
    change 1 ≤ Real.log (len X) at hl
    have h₃ := one_le_mul_of_one_le_of_one_le hs hl
    unfold dev cut
    rw [abs_le]
    constructor <;> nlinarith

theorem uniform_prime_mass :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ X in atTop,
      0 ≤ ε X ∧ ∀ d ∈ centre X, |primeMass X d - expected d| ≤ ε X := by
  have h : ∀ X, ∃ m, (centre X).Nonempty → m ∈ centre X ∧
      ∀ d ∈ centre X, |primeMass X d - expected d| ≤ |primeMass X m - expected m| := by
    intro X
    by_cases hs : (centre X).Nonempty
    · obtain ⟨m,hm,hmax⟩ := (centre X).exists_max_image (fun d => |primeMass X d - expected d|) hs
      exact ⟨m,fun _ => ⟨hm,hmax⟩⟩
    · exact ⟨0,fun hn => False.elim (hs hn)⟩
  choose f hf using h
  have hm : ∀ᶠ X in atTop, f X ∈ centre X := centre_nonempty.mono (fun X hX => (hf X hX).1)
  exact ⟨_,AP.along_centre hm, centre_nonempty.mono (fun X hX => ⟨abs_nonneg _,(hf X hX).2⟩)⟩

theorem of_arc_estimates {C : ℝ} (hc : 0 ≤ C)
    (hma : ∀ᶠ X in atTop, MajorFor balanced C X)
    (hmi : ∀ᶠ X in atTop, MinorFor balanced C X) :
    (type_of% @OMA.S_oeis_a001101.main) :=
  root_balanced hc hma hmi uniform_prime_mass

end
end MoranCount
end

-- A001101/DigitContraction.lean
section
open Filter Real Finset Topology
namespace MoranCount.Decimal
noncomputable section

def term (z : ℂ) (d r n : ℕ) : ℂ := if (n+r)%9=d%9 then z^S n else 0
def F (z : ℂ) (d r n : ℕ) : ℂ := ∑ m ∈ range n, term z d r m
def rho (z : ℂ) : ℝ := (8 + ‖1+z^9‖) / 10

lemma term_bound {z : ℂ} (hz : ‖z‖ = 1) (d r n : ℕ) : ‖term z d r n‖ ≤ 1 := by
  unfold term
  split <;> simp [norm_pow,hz]

lemma trivial {z : ℂ} (hz : ‖z‖ = 1) (d r n a : ℕ) :
    ‖∑ i ∈ range n, term z d r (a+i)‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  exact le_trans (sum_le_card_nsmul _ _ 1 (fun _ _ => term_bound hz _ _ _)) (by simp)

lemma block_sum (n : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ range (10*n), f m) = ∑ a ∈ range n, ∑ i ∈ range 10, f (i+10*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Finset.sum_range_succ _ n]
    simp only [add_comm (10*n)]

lemma recurrence (z : ℂ) (d r n : ℕ) :
    F z d r (10*n) = (1+z^9)*F z d r n +
      ∑ i ∈ range 8, z^(i+1)*F z d (r+(i+1)) n := by
  have eq : F z d r (10*n) = ∑ i ∈ range 10, z^i * F z d (r+i) n := by
    unfold F
    rw [block_sum, sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    have he : (i+10*a+r)%9=(a+(r+i))%9 := by omega
    simp only [term,he,decimal_add (mem_range.mp hi),pow_add,mul_ite,mul_zero]
  have he : F z d (r+9) n = F z d r n := by
    apply sum_congr rfl
    intro a _
    simp only [term,show (a+(r+9))%9=(a+r)%9 by omega]
  rw [eq,Finset.sum_range_succ _ 9,Finset.sum_range_succ' _ 8, he,pow_zero,add_zero,one_mul]
  ring

lemma contraction {z : ℂ} (hz : ‖z‖ = 1) {d n : ℕ} {U : ℝ}
    (h : ∀ r, ‖F z d r n‖ ≤ U) (r : ℕ) :
    ‖F z d r (10*n)‖ ≤ 10*rho z * U := by
  rw [recurrence]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hs : ‖∑ i ∈ range 8, z^(i+1)*F z d (r+(i+1)) n‖ ≤ (8:ℝ)*U := by
    refine (norm_sum_le _ _).trans ?_
    have hi (i : ℕ) (_ : i ∈ range 8) : ‖z^(i+1)*F z d (r+(i+1)) n‖ ≤ U := by
      rw [norm_mul,norm_pow,hz,one_pow,one_mul]
      exact h _
    simpa [nsmul_eq_mul] using sum_le_card_nsmul (range 8) _ U hi
  refine (add_le_add (mul_le_mul_of_nonneg_left (h r) (norm_nonneg _)) hs).trans ?_
  exact le_of_eq (by unfold rho; ring)

lemma rho_nonneg (z : ℂ) : 0 ≤ rho z := by unfold rho; positivity
lemma rho_le {z : ℂ} (hz : ‖z‖=1) : rho z ≤ 1 := by
  have h := norm_add_le (1:ℂ) (z^9)
  rw [norm_one,norm_pow,hz,one_pow] at h
  unfold rho
  linarith

theorem interval_bound {z : ℂ} (hz : ‖z‖=1) (d h n r : ℕ) :
    ‖F z d r n‖ ≤ rho z ^ h * n + ((10:ℝ)^h-1) := by
  induction h generalizing n r with
  | zero => simpa [F] using trivial hz d r n 0
  | succ h ih =>
    have he : F z d r n = F z d r (10*(n/10)) +
        ∑ i ∈ range (n%10), term z d r (10*(n/10)+i) := by
      unfold F
      rw [← sum_range_add, Nat.div_add_mod]
    rw [he]
    have h₀ := contraction hz (n:=n/10) (d:=d) (fun s => ih (n/10) s) r
    have h₁ := trivial hz d r (n%10) (10*(n/10))
    refine (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
    have hu : (10:ℝ)*((n/10 : ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.mul_div_le n 10
    have hr : ((n%10:ℕ):ℝ) ≤ 9 := by exact_mod_cast (show n%10 ≤ 9 by omega)
    have ha := mul_le_mul_of_nonneg_left hu (pow_nonneg (rho_nonneg z) (h+1))
    have hpow : 1 ≤ (10:ℝ)^h := one_le_pow₀ (by norm_num)
    have hb := mul_le_mul_of_nonneg_right (rho_le hz) (sub_nonneg.mpr hpow)
    rw [pow_succ] at ha
    rw [pow_succ,pow_succ]
    linarith

lemma ref_sum_bound {X : ℕ} (d j h : ℕ) :
    ‖∑ i ∈ refs X d, phase X d j (i+1)‖ ≤
      rho (root X ^ j)^h * (refSize X + 1 : ℕ) + (10:ℝ)^h := by
  let z := root X ^ j
  have hr := (root_primitive X).norm'_eq_one (modulus_pos X).ne'
  have hz : ‖z‖ = 1 := by simp [z,norm_pow,hr]
  have he : (∑ i ∈ refs X d, phase X d j (i+1)) =
      (F z d 0 (refSize X + 1) - term z d 0 0) / z^d := by
    rw [refs, sum_filter,F,Finset.sum_range_succ',add_sub_cancel_right,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    simp only [phase,term,add_zero,z,div_pow,pow_right_comm (root X) _ j]
    split <;> simp
  rw [he,norm_div,norm_pow,hz,one_pow,div_one]
  refine (norm_sub_le _ _).trans ?_
  have h₀ := interval_bound hz d h (refSize X+1) 0
  have h₁ := term_bound hz d 0 0
  change _ ≤ rho z ^ h * (refSize X + 1 : ℕ) + (10:ℝ)^h
  linarith

end
end MoranCount.Decimal
end

-- A001101/MinorGeometry.lean
section
open Real Filter Finset Topology
namespace MoranCount.Decimal
noncomputable section

lemma angle_norm {z : ℂ} {v : ℝ} (hz : z^9 = Complex.exp (((2*(π*v):ℝ):ℂ)*Complex.I)) :
    rho z ≤ 1 - Real.sin (π*v)^2/10 := by
  have hn : ‖z^9‖ = 1 := by rw [hz,Complex.norm_exp_ofReal_mul_I]
  have hcos : (z^9).re = Real.cos (π*v)^2 - Real.sin (π*v)^2 := by
    rw [hz,Complex.exp_ofReal_mul_I_re,Real.cos_two_mul']
  have hs : ‖1+z^9‖^2 = 4 - 4 * Real.sin (π*v)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_one,
      Complex.normSq_eq_norm_sq,hn,one_mul]
    simp only [Complex.conj_re,hcos]
    nlinarith [Real.sin_sq_add_cos_sq (π*v)]
  unfold rho
  nlinarith [sq_nonneg (‖1+z^9‖ - 2)]

lemma sine_lower {δ v : ℝ} (hd : 0 ≤ δ) (ha : δ ≤ v) (hb : δ ≤ 1-v) :
    2*δ ≤ Real.sin (π*v) := by
  have hp := Real.pi_pos
  rcases le_total v (1/2) with hv|hv
  · have h := Real.mul_le_sin (show 0 ≤ π*v by nlinarith)
        (show π*v ≤ π/2 by nlinarith)
    exact le_trans (by field_simp; linarith) h
  · have h := Real.mul_le_sin (show 0 ≤ π*(1-v) by nlinarith)
        (show π*(1-v) ≤ π/2 by nlinarith)
    rw [show π*(1-v)=π-π*v by ring,Real.sin_pi_sub] at h
    exact le_trans (by field_simp; nlinarith) h

lemma exp_repr (X j r : ℕ) :
    (root X ^ j)^9 =
      Complex.exp (((2*(π*((j:ℝ)/(len X+1) - r)):ℝ):ℂ)*Complex.I) := by
  have he : modulus X = 9*(len X+1) := by unfold modulus width len; omega
  rw [root,← Complex.exp_nat_mul,← Complex.exp_nat_mul,he]
  have hx : (len X : ℂ) + 1 ≠ 0 := by exact_mod_cast (show len X + 1 ≠ 0 by omega)
  calc
    _ = Complex.exp ((((2*(π*((j:ℝ)/(len X+1) - r)):ℝ):ℂ)*Complex.I) +
        (r:ℂ)*(2*π*Complex.I)) := by
      congr 1
      push_cast
      field_simp
      ring
    _ = _ := by rw [Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one]

lemma minor_separation {X j : ℕ} (hj : j ∈ minor X) :
    ∃ r : ℕ, let v := (j:ℝ)/(len X+1) - r
              let δ := 10*(l X)^2/(u X)^2
              δ ≤ v ∧ δ ≤ 1-v := by
  let r := j/(len X+1)
  have hK : (0:ℝ)< (len X:ℝ)+1 := by positivity
  have hn : (j:ℝ) < (len X+1:ℝ)*(r+1:ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ j (show 0 < len X+1 by omega)
  have hm : (r:ℝ)*(len X+1:ℝ) ≤ j := by exact_mod_cast Nat.div_mul_le_self j (len X+1)
  have he : modulus X = 9*(len X+1) := by unfold modulus width len; omega
  have hmem := mem_sdiff.mp hj
  have hr : r < 9 := (Nat.div_lt_iff_lt_mul (by omega : 0 < len X+1)).mpr
    (he ▸ mem_range.mp hmem.1)
  have far (a : ℕ) (ha : a < 10) : 100*(u X)^2*(l X)^2 < |(j:ℝ)-a*(len X+1:ℝ)| := by
    by_contra! h
    exact hmem.2 (mem_biUnion.mpr ⟨a,mem_range.mpr ha,mem_filter.mpr ⟨hmem.1,h⟩⟩)
  have h₁ := far r (by omega)
  have h₂ := far (r+1) (by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr hm)] at h₁
  rw [Nat.cast_succ,abs_of_nonpos (by nlinarith : (j:ℝ)-((r:ℝ)+1)*(len X+1:ℝ) ≤ 0)] at h₂
  have hu := u_pos X
  have hlen : (u X)^4 = len X := by
    rw [show (u X)^4 = ((u X)^2)^2 by ring,u_sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hl : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hδ : (10*(l X)^2/(u X)^2) * (len X+1:ℝ) ≤ 100*(u X)^2*(l X)^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right
      (show (len X+1:ℝ) ≤ 10*(u X)^4 by linarith) (sq_nonneg (l X))]
  refine ⟨r,?_⟩
  dsimp
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hK]
    nlinarith
  · have ha : (j:ℝ)/(len X+1) ≤ 1+r - 10*(l X)^2/(u X)^2 := by
      rw [div_le_iff₀ hK]
      nlinarith
    linarith

theorem rho_bound {X j : ℕ} (hj : j ∈ minor X) :
    rho (root X ^ j) ≤ 1 - 40*(l X)^4 / len X := by
  obtain ⟨r,hr⟩ := minor_separation hj
  dsimp at hr
  have hu := u_pos X
  have hd : 0 ≤ 10*(l X)^2/(u X)^2 := by positivity
  have hs := sine_lower hd hr.1 hr.2
  have he := pow_le_pow_left₀ (show 0 ≤ 2*(10*(l X)^2/(u X)^2) by positivity) hs 2
  have h₀ := angle_norm (exp_repr X j r)
  have hh : (2 * (10*(l X)^2/(u X)^2))^2 = 400*(l X)^4 / (len X : ℝ) := by
    rw [u_sq,mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [hh] at he
  rw [show 40*(l X)^4/(len X:ℝ) = (400*(l X)^4/(len X:ℝ))/10 by ring]
  linarith

lemma half_lower {k : ℕ} (hk : 3 ≤ k) : (k:ℝ) ≤ 3 * ((k/2:ℕ):ℝ) := by
  exact_mod_cast (show k ≤ 3*(k/2) by omega)

theorem rho_power {X j : ℕ} (hj : j ∈ minor X) (hk : 3 ≤ len X) (hl : 1 ≤ l X) :
    rho (root X ^ j) ^ (len X/2) ≤ 1 / (len X:ℝ)^4 := by
  have hp : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have h := rho_bound hj
  have hh : rho (root X ^ j) ≤ Real.exp (-(40*(l X)^4 / len X)) :=
    h.trans ((le_of_eq (by ring)).trans (Real.add_one_le_exp _))
  have hr := pow_le_pow_left₀ (rho_nonneg _) hh (len X/2)
  rw [← Real.exp_nat_mul] at hr
  refine hr.trans ?_
  have he : (l X)^4 ≥ l X := by
    calc
      _ = l X * (l X)^3 := by ring
      _ ≥ l X * 1 := mul_le_mul_of_nonneg_left (one_le_pow₀ hl) (by linarith)
      _ = _ := by ring
  calc
    _ ≤ Real.exp (-Real.log ((len X:ℝ)^4)) := by
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow,Nat.cast_ofNat, mul_neg, neg_le_neg_iff,
        ← mul_div_assoc, le_div_iff₀ hp]
      change 4 * l X * (len X : ℝ) ≤ _
      have hh₁ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (len X/2))
      have hh₂ := mul_le_mul_of_nonneg_right (half_lower hk) (by linarith : 0 ≤ l X)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (len X/2)) (by linarith : 0 ≤ l X)]
    _ = _ := by rw [Real.exp_neg,Real.exp_log (by positivity),one_div]

end
end MoranCount.Decimal
end

-- A001101/MinorReference.lean
section
open Real Filter Finset Topology
namespace MoranCount.Decimal
noncomputable section

lemma fourth_power {k : ℕ} (hk : 10 ≤ k) : (k:ℝ)^4 ≤ (3:ℝ)^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h₀ : (10:ℝ) ≤ k := by exact_mod_cast hk
    have h₁ : (k:ℝ)+1 ≤ 6/5*(k:ℝ) := by linarith
    rw [Nat.cast_succ,pow_succ (3:ℝ)]
    refine (pow_le_pow_left₀ (by positivity) h₁ 4).trans ?_
    rw [mul_pow]
    linarith [show 0 ≤ (3:ℝ)^k by positivity]

lemma block_scale {k : ℕ} (hk : 10 ≤ k) :
    (k:ℝ)^4 * (10:ℝ)^(k/2) ≤ (10:ℝ)^k := by
  refine (mul_le_mul_of_nonneg_right (fourth_power hk) (by positivity)).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,pow_right_comm (3:ℝ) k 2,← pow_mul (10:ℝ) (k/2),pow_two ((10:ℝ)^k)]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)

lemma Bpos {X : ℕ} (hx : 9 ≤ X) : (0:ℝ) < (X/9:ℕ) := by
  exact_mod_cast (show 0 < X/9 by omega)

theorem reference_minor_raw {X j : ℕ} (hx : 9 ≤ X) (hk : 10 ≤ len X)
    (hl : 1 ≤ l X) (hj : j ∈ minor X) (d : ℕ) :
    ‖∑ i ∈ refs X d, phase X d j (i+1)‖ ≤ 190 * (X/9:ℕ) / (len X:ℝ)^4 := by
  have hh := ref_sum_bound (X:=X) d j (len X/2)
  have h1 := mul_le_mul_of_nonneg_right (rho_power hj (by omega) hl)
    (Nat.cast_nonneg (α:=ℝ) (refSize X + 1))
  have hb : (X:ℝ) ≤ 18*(X/9:ℕ) := by exact_mod_cast (show X ≤ 18*(X/9) by omega)
  have hr : ((refSize X+1:ℕ):ℝ) ≤ 10*(X/9:ℕ) := by
    exact_mod_cast (show refSize X + 1 ≤ 10*(X/9) by unfold refSize; omega)
  have h2 := (block_scale hk).trans (pow_below (X:=X) (by omega))
  have hp : (0:ℝ) < len X := by exact_mod_cast len_pos X
  refine hh.trans ((add_le_add h1 le_rfl).trans ?_)
  field_simp
  nlinarith

def massCeil := coeff + 1
lemma massCeil_pos : 0 < massCeil := by unfold massCeil; linarith [coeff_pos]

lemma bounded_mass : ∀ᶠ X in atTop, ∀ d ∈ centre X, primeMass X d ≤ massCeil := by
  obtain ⟨ε,hε,hb⟩ := uniform_prime_mass
  filter_upwards [hb, hε.eventually_le_const zero_lt_one] with X hX hx
  intro d hd
  have he := (abs_le.mp (hX.2 d hd)).2
  have hm : expected d ≤ coeff := by
    rw [AP.expected_cases]
    split_ifs <;> linarith [coeff_pos]
  unfold massCeil
  linarith

theorem reference_minor :
    ∀ᶠ X in atTop, ∀ d ∈ centre X, ∀ j ∈ minor X,
      ‖(offset X d : ℂ) * ∑ i ∈ refs X d, phase X d j (i+1)‖ ≤
        190 * massCeil / (len X:ℝ)^4 := by
  filter_upwards [eventually_ge_atTop 9, len_tendsto.eventually_ge_atTop 10,
    (Real.tendsto_log_atTop.comp lenR_tendsto).eventually_ge_atTop 1,bounded_mass]
    with X hx hk hl hm
  intro d hd j hj
  have hb := Bpos hx
  have ho : 0 ≤ offset X d := by unfold offset scale; positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg ho]
  have ha : offset X d ≤ massCeil / (X/9:ℕ) :=
    div_le_div_of_nonneg_right (hm d hd) hb.le
  have hp : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have hh := massCeil_pos
  refine (mul_le_mul ha (reference_minor_raw hx hk hl hj d) (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

theorem minor_combine {C : ℝ}
    (h : ∀ᶠ X in atTop, MinorFor primeSpectrum C X) :
    ∀ᶠ X in atTop, MinorFor balanced (C+190*massCeil) X := by
  filter_upwards [h,reference_minor,
    (Real.tendsto_log_atTop.comp lenR_tendsto).eventually_ge_atTop 1] with X hX hr hl
  intro d hd j hj
  have hu := u_ge X
  have hp := u_pos X
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hk' : (0:ℝ) < len X := by linarith
  have he : u X ^ 4 = len X := by
    rw [show (u X)^4 = ((u X)^2)^2 by ring,u_sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hu' : (u X)^3 ≤ (len X:ℝ)^4 := calc
    _ ≤ (u X)^4 := pow_le_pow_right₀ hu (by decide)
    _ = _ := he
    _ ≤ (len X:ℝ)^4 := le_self_pow₀ hk (by decide)
  have hl' : (1:ℝ) ≤ l X ^ 4 := one_le_pow₀ hl
  have hh := massCeil_pos
  have h' : 190 * massCeil / (len X:ℝ)^4 ≤ 190 * massCeil * (l X)^4 / (u X)^3 := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) hu'
    exact le_mul_of_one_le_right (by positivity) hl'
  unfold balanced
  refine (norm_sub_le _ _).trans ((add_le_add (hX d hd j hj) ((hr d hd j hj).trans h')).trans ?_)
  exact le_of_eq (by ring)

end
end MoranCount.Decimal

namespace MoranCount
open Decimal

theorem from_prime_estimates {C : ℝ} (hc : 0 ≤ C)
    (hma : ∀ᶠ X in atTop, MajorFor balanced C X)
    (hmi : ∀ᶠ X in atTop, MinorFor primeSpectrum C X) :
    (type_of% @OMA.S_oeis_a001101.main) := by
  have hb := massCeil_pos
  refine of_arc_estimates (C := C+190*massCeil) (by positivity) ?_ (minor_combine hmi)
  filter_upwards [hma] with X hX
  intro d hd j hj
  exact (hX d hd j hj).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (u_pos X).le)

end MoranCount
end

-- A001101/DigitFrequency.lean
section
open Real Finset
namespace MoranCount.Harmonic
noncomputable section

def grid (j : ℕ) := 10^(j+1)
def ζ (q : ℕ) := Complex.exp (2 * (π:ℂ) * Complex.I / q)
def wave (q h x : ℕ) : ℂ := (ζ q ^ h) ^ x
def digit (j x : ℕ) := x / 10^j % 10

lemma grid_pos (j : ℕ) : 0 < grid j := by unfold grid; positivity
lemma primitive {q : ℕ} (hq : 0 < q) : IsPrimitiveRoot (ζ q) q :=
  Complex.isPrimitiveRoot_exp q hq.ne'
lemma ζ_norm {q : ℕ} (hq : 0 < q) : ‖ζ q‖ = 1 :=
  (primitive hq).norm'_eq_one hq.ne'
lemma wave_norm {q : ℕ} (hq : 0 < q) (h x : ℕ) : ‖wave q h x‖ = 1 := by
  simp [wave,norm_pow,ζ_norm hq]

lemma wave_eq {q r : ℕ} (hq : 0 < q) (hr : 0 < r) {h i : ℕ} (e : h*r=i*q) :
    wave q h = wave r i := by
  have h₀ : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h₁ : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc : (h:ℂ)*r = (i:ℂ)*q := by exact_mod_cast e
  funext x
  unfold wave ζ
  rw [← Complex.exp_nat_mul _ h,← Complex.exp_nat_mul _ i]
  congr 2
  field_simp
  simpa only [mul_comm (i:ℂ)] using hc

lemma combine {i j : ℕ} (hij : i < j) (a b : ℕ) (x : ℕ) :
    wave (grid j) a x * wave (grid i) b x =
      wave (grid j) (a + b * 10^(j-i)) x := by
  have hg : grid j = 10^(j-i)*grid i := by
    unfold grid
    rw [← pow_add,show j-i+(i+1)=j+1 by omega]
  rw [wave_eq (grid_pos i) (grid_pos j) (h:=b) (i:=b*10^(j-i)) (by rw [hg,mul_assoc])]
  unfold wave
  rw [pow_add,mul_pow]

lemma combine_nonzero {i j a : ℕ} (hij : i < j) (ha : ¬ 10 ∣ a) (b : ℕ) :
    ¬ 10 ∣ a + b*10^(j-i) := by
  have h : 10 ∣ b*10^(j-i) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  rw [← Nat.dvd_add_iff_left h]
  exact ha

def numer (j h d r : ℕ) := 9*(h*d) + r*grid j
def denom (j : ℕ) := 9*grid j
def num (j h d r : ℕ) := numer j h d r / Nat.gcd (numer j h d r) (denom j)
def den (j h d r : ℕ) := denom j / Nat.gcd (numer j h d r) (denom j)

lemma denom_pos (j : ℕ) : 0 < denom j := Nat.mul_pos (by decide) (grid_pos j)

lemma red (j h d r : ℕ) :
    0 < den j h d r ∧ (num j h d r).Coprime (den j h d r) ∧
      (num j h d r)*denom j = numer j h d r * den j h d r := by
  let g := Nat.gcd (numer j h d r) (denom j)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (denom_pos j)
  have hn : g*num j h d r = numer j h d r := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hd : g*den j h d r = denom j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨?_, Nat.coprime_div_gcd_div_gcd hg,?_⟩
  · have hp := denom_pos j
    by_contra! hle
    rw [show den j h d r = 0 by omega,mul_zero] at hd
    omega
  · rw [← hd, ← hn]
    ring

lemma cast_wave (j h d r x : ℕ) :
    wave (grid j) h (d*x) * wave 9 r x = wave (den j h d r) (num j h d r) x := by
  obtain ⟨hp,_,hcross⟩ := red j h d r
  rw [wave_eq hp (denom_pos j) hcross]
  have he : wave (grid j) h (d*x) = wave (grid j) (h*d) x := by
    unfold wave
    rw [← pow_mul,← pow_mul]
    ring_nf
  rw [he, wave_eq (grid_pos j) (denom_pos j) (h:=h*d) (i:=9*(h*d)) (by unfold denom; ring)]
  rw [wave_eq (by decide : 0 < 9) (denom_pos j) (h:=r) (i:=r*grid j) (by unfold denom; ring)]
  unfold wave numer
  rw [pow_add,mul_pow]

lemma lower_aux {p j h : ℕ} (h₀ : p.Prime) (h₁ : p ∣ 10) (h₂ : ¬p ∣ 9)
    (h₃ : ¬p ∣ h) (d r : ℕ) :
    p^(j+1) ∣ d * den j h d r := by
  have hc := (h₀.coprime_iff_not_dvd.mpr h₂).mul_right (h₀.coprime_iff_not_dvd.mpr h₃)
  have hd := hc.pow_left (j+1)
  have hp : p^(j+1) ∣ grid j := pow_dvd_pow_of_dvd h₁ _
  have hq : p^(j+1) ∣ numer j h d r * den j h d r := by
    rw [← (red j h d r).2.2]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp _) _
  have hx : p^(j+1) ∣ (r*grid j)*den j h d r :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _
  unfold numer at hq
  rw [add_mul,← Nat.dvd_add_iff_left hx] at hq
  apply hd.dvd_of_dvd_mul_left
  convert hq using 1
  ring

theorem denominator_bounds {j h d : ℕ} (hd : 0 < d) (hh : ¬10 ∣ h) (r : ℕ) :
    2^(j+1) ≤ d * den j h d r ∧ den j h d r ≤ 9*10^(j+1) := by
  have hp := (red j h d r).1
  refine ⟨?_, Nat.div_le_self _ _⟩
  by_cases h₂ : 2 ∣ h
  · have h₅ : ¬5 ∣ h := fun h₅ => hh ((show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h₂ h₅)
    exact le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _)
      (Nat.le_of_dvd (Nat.mul_pos hd hp) (lower_aux (by decide) (by decide) (by decide) h₅ d r))
  · exact Nat.le_of_dvd (Nat.mul_pos hd hp) (lower_aux (by decide) (by decide) (by decide) h₂ d r)

end
end MoranCount.Harmonic
end

-- A001101/DigitDFT.lean
section
open Finset Real
namespace MoranCount.Harmonic
noncomputable section

def hit (j a x : ℕ) : ℂ := if digit j x = a then 1 else 0
def coeff (j a h : ℕ) : ℂ :=
  (∑ s ∈ range (10^j), ((ζ (grid j))⁻¹ ^ h)^(a*10^j+s)) / (grid j:ℂ)

lemma grid_mul (j : ℕ) : grid j = 10*10^j := by unfold grid; rw [pow_succ']

lemma coeff_factor (j a h : ℕ) : coeff j a h =
    ((ζ (grid j))⁻¹ ^ h)^(a*10^j) *
      (∑ s ∈ range (10^j), ((ζ (grid j))⁻¹ ^ h)^s) / (grid j:ℂ) := by
  simp only [coeff,pow_add,mul_sum]

lemma coeff_zero (j a : ℕ) : coeff j a 0 = 1 / 10 := by
  have hp : (10:ℂ) ≠ 0 := by norm_num
  simp only [coeff,pow_zero,one_pow,sum_const,card_range,nsmul_eq_mul,grid_mul]
  push_cast
  field_simp

lemma no_tenth {j h : ℕ} (a : ℕ) (hh : h ∈ range (grid j))
    (hn : h ≠ 0) (hd : 10 ∣ h) : coeff j a h = 0 := by
  let y := (ζ (grid j))⁻¹ ^ h
  have hz := (primitive (grid_pos j)).inv
  have he : y ^ (10^j) = 1 := by
    unfold y
    rw [← pow_mul]
    apply (hz.pow_eq_one_iff_dvd _).mpr
    rw [grid_mul]
    exact (Nat.mul_dvd_mul_iff_right (by positivity)).mpr hd
  have hy : y ≠ 1 := by
    intro h1
    have hdv := (hz.pow_eq_one_iff_dvd h).mp h1
    exact (not_le.mpr (mem_range.mp hh)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdv)
  have hsum := geom_sum_mul y (10^j)
  rw [he, sub_self] at hsum
  have hs := (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hy)
  rw [coeff_factor,hs,mul_zero,zero_div]

lemma wave_mod {q : ℕ} (hq : 0 < q) (h x : ℕ) :
    wave q h (x%q) = wave q h x := by
  have hp : (ζ q ^ h)^q = 1 := by
    rw [pow_right_comm,(primitive hq).pow_eq_one,one_pow]
  unfold wave
  conv_rhs => rw [← Nat.mod_add_div x q, pow_add, pow_mul, hp,one_pow,mul_one]

lemma block_orth {q : ℕ} (hq : 0 < q) (x : ℕ) {u : ℕ} (hu : u < q) :
    ∑ h ∈ range q, ((ζ q)⁻¹ ^ h)^u * wave q h x =
      (q : ℂ) * if x%q = u then 1 else 0 := by
  rw [← MoranCount.orthogonality hq (primitive hq) (Nat.mod_lt x hq) hu]
  apply sum_congr rfl
  intro h _
  rw [← wave_mod hq h x, wave, pow_right_comm ((ζ q)⁻¹) h u, pow_right_comm (ζ q) h,
    inv_pow,div_pow,div_eq_mul_inv,mul_comm,inv_pow]

lemma block_criterion {a j : ℕ} (_ha : a < 10) (x : ℕ) :
    x%grid j = a*10^j + (x%grid j)%(10^j) ↔ digit j x = a := by
  have hdiv : x%grid j / 10^j = digit j x := by
    rw [grid_mul,Nat.mod_mul_left_div_self]
    rfl
  have hp : 0 < 10^j := by positivity
  constructor
  · intro he
    rw [← hdiv]
    conv_lhs => rw [he, mul_comm a, Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), add_zero]
  · intro he
    rw [← he, ← hdiv,mul_comm, Nat.div_add_mod]

theorem digit_expansion {a : ℕ} (ha : a < 10) (j x : ℕ) :
    ∑ h ∈ range (grid j), coeff j a h * wave (grid j) h x = hit j a x := by
  have hg := grid_pos j
  have hn : (grid j:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hp : 0 < 10^j := by positivity
  simp only [coeff,div_mul_eq_mul_div,sum_mul]
  rw [← Finset.sum_div,sum_comm]
  have hb (s : ℕ) (hs : s ∈ range (10^j)) : a*10^j+s < grid j := by
    rw [grid_mul]
    calc
      _ < a*10^j+10^j := Nat.add_lt_add_left (mem_range.mp hs) _
      _ = (a+1)*10^j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ha
  rw [sum_congr rfl (fun s hs => block_orth hg x (hb s hs))]
  rw [← mul_sum]
  have h₀ : (∑ s ∈ range (10^j), if x%grid j = a*10^j+s then (1:ℂ) else 0) =
      hit j a x := by
    rw [sum_eq_single (x%grid j % (10^j))]
    · simp only [block_criterion ha, hit]
    · intro b hb he
      apply if_neg
      intro h
      apply he
      rw [h, add_comm (a*_ ), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp hb)]
    · exact fun h => False.elim (h (mem_range.mpr (Nat.mod_lt _ hp)))
  rw [h₀]
  field_simp

end
end MoranCount.Harmonic
end

-- A001101/DigitNorm.lean
section
open Finset Real
namespace MoranCount.Harmonic
noncomputable section

lemma root_power {q : ℕ} (hq : 0 < q) (h : ℕ) :
    ζ q ^ h = Complex.exp (((2*(π*((h:ℝ)/q)):ℝ):ℂ)*Complex.I) := by
  have hp : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold ζ
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

lemma chord {q h : ℕ} (hh : h < q) :
    4 * (min (h:ℝ) ((q:ℝ)-h) / q) ≤ ‖(ζ q)⁻¹ ^ h - 1‖ := by
  have hq : 0 < q := by omega
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hh' : (h:ℝ) < q := by exact_mod_cast hh
  let z := ζ q ^ h
  have hz : ‖z‖ = 1 := by simp [z, norm_pow,ζ_norm hq]
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz];norm_num)
  have he : ‖(ζ q)⁻¹ ^ h - 1‖ = ‖z-1‖ := by
    rw [inv_pow]
    change ‖z⁻¹-1‖ = _
    calc
      _ = ‖z * (z⁻¹-1)‖ := by rw [norm_mul,hz,one_mul]
      _ = _ := by rw [mul_sub,mul_inv_cancel₀ hn,mul_one,norm_sub_rev]
  let t := π*((h:ℝ)/q)
  have hc : z.re = Real.cos t ^ 2 - Real.sin t ^ 2 := by
    rw [show z = _ from root_power hq h, Complex.exp_ofReal_mul_I_re,Real.cos_two_mul']
  have hs : ‖z-1‖^2 = 4 * Real.sin t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub, Complex.normSq_one,
      Complex.normSq_eq_norm_sq,hz,map_one,mul_one,hc]
    nlinarith [Real.sin_sq_add_cos_sq t]
  let δ := min (h:ℝ) ((q:ℝ)-h) / q
  have hd : 0 ≤ δ := div_nonneg (le_min (Nat.cast_nonneg _) (by linarith)) hq'.le
  have hv₁ : δ ≤ (h:ℝ)/q := div_le_div_of_nonneg_right (min_le_left _ _) hq'.le
  have hv₂ : δ ≤ 1 - (h:ℝ)/q := by
    have h₁ : δ ≤ ((q:ℝ)-h)/q := div_le_div_of_nonneg_right (min_le_right _ _) hq'.le
    rwa [sub_div,div_self hq'.ne'] at h₁
  have hn' : 2*δ ≤ Real.sin t := Decimal.sine_lower hd hv₁ hv₂
  rw [he]
  change 4*δ ≤ _
  nlinarith [norm_nonneg (z-1),pow_le_pow_left₀ (by linarith : 0 ≤ 2*δ) hn' 2]

lemma coeff_mul_bound (j a h : ℕ) :
    ‖coeff j a h‖ * grid j * ‖(ζ (grid j))⁻¹ ^ h - 1‖ ≤ 2 := by
  let z := (ζ (grid j))⁻¹ ^ h
  have hz : ‖z‖ = 1 := by simp [z,norm_pow,norm_inv,ζ_norm (grid_pos j)]
  have hq : (0:ℝ) < grid j := by exact_mod_cast grid_pos j
  rw [coeff_factor,norm_div,norm_mul,Complex.norm_natCast]
  change ‖z^(a*10^j)‖ * ‖∑ s ∈ range (10^j), z^s‖ / grid j * grid j * ‖z-1‖ ≤ _
  rw [div_mul_cancel₀ _ hq.ne', norm_pow, hz,one_pow,one_mul,← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_pow,hz];norm_num)

lemma coeff_bound (j a h : ℕ) (hh : h < grid j) :
    ‖coeff j a h‖ ≤ 1 / ((h:ℝ)+1) + 1 / ((grid j:ℝ)-h) := by
  have hp : (0:ℝ) < grid j := by exact_mod_cast grid_pos j
  have hh' : (h:ℝ) < grid j := by exact_mod_cast hh
  by_cases h₀ : h = 0
  · subst h
    rw [coeff_zero]
    simp only [norm_div,norm_one,Nat.cast_zero,zero_add,div_one,sub_zero]
    norm_num
    linarith [inv_pos.mpr hp]
  have hpos : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hb := (mul_le_mul_of_nonneg_left (chord hh)
    (show 0 ≤ ‖coeff j a h‖ * grid j by positivity)).trans (coeff_mul_bound j a h)
  have he : 4 * ‖coeff j a h‖ * min (h:ℝ) ((grid j:ℝ)-h) ≤ 2 := by
    refine (le_of_eq ?_).trans hb
    field_simp
  rcases le_total (h:ℝ) ((grid j:ℝ)-h) with hl|hr
  · rw [min_eq_left hl] at he
    refine le_trans ?_ (le_add_of_nonneg_right (one_div_pos.mpr (sub_pos.mpr hh')).le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (coeff j a h)]
  · rw [min_eq_right hr] at he
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ (sub_pos.mpr hh')]
    linarith

lemma harmonic_sum (n : ℕ) :
    (∑ h ∈ range n, (1:ℝ) / (h+1:ℝ)) ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    by_cases h : n=0
    · simp [h]
    have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    have hq : (0:ℝ) < n+1 := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at hh
    have he : (n:ℝ)/(n+1)-1= -1/(n+1:ℝ) := by field_simp; ring
    rw [he,neg_div] at hh
    linarith

theorem coeff_l1 (j a : ℕ) :
    (∑ h ∈ range (grid j), ‖coeff j a h‖) ≤ 2 * (1+Real.log (grid j)) := by
  refine le_trans (sum_le_sum (fun h hh => coeff_bound j a h (mem_range.mp hh))) ?_
  rw [sum_add_distrib]
  have he : ∑ h ∈ range (grid j), (1:ℝ) / ((grid j:ℝ)-h) =
      ∑ h ∈ range (grid j), (1:ℝ)/(h+1:ℝ) := by
    rw [← sum_range_reflect (fun h => (1:ℝ)/(h+1:ℝ)) (grid j)]
    refine sum_congr rfl ?_
    intro h hh
    have h₁ := mem_range.mp hh
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [he]
  linarith [harmonic_sum (grid j)]

end
end MoranCount.Harmonic
end

-- A001101/DigitJoint.lean
section
open Finset Real
namespace MoranCount.Harmonic
noncomputable section

def oneDigit (j : ℕ) (f : ℕ → ℂ) := fun x => f (digit j x)
def coef (j : ℕ) (f : ℕ → ℂ) (h : ℕ) := ∑ a ∈ range 10, f a * coeff j a h
def loss (U : ℕ) : ℝ := 20 * (1 + Real.log (grid U))

lemma loss_bound (U : ℕ) : 1 ≤ loss U := by
  unfold loss
  linarith [Real.log_natCast_nonneg (grid U)]

lemma coef_zero (j h : ℕ) (f : ℕ → ℂ) (h₁ : h ∈ range (grid j)) (h₂ : h ≠ 0)
    (h₃ : 10 ∣ h) : coef j f h = 0 := by
  simp [coef, fun a => no_tenth a h₁ h₂ h₃]

lemma oneDigit_eq (j : ℕ) (f : ℕ → ℂ) (x : ℕ) :
    (∑ h ∈ range (grid j), coef j f h * wave (grid j) h x) = f (digit j x) := by
  unfold coef
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  have he (a : ℕ) (ha : a ∈ range 10) :
      (∑ h ∈ range (grid j), f a * (coeff j a h * wave (grid j) h x)) =
        if digit j x = a then f a else 0 := by
    rw [← mul_sum,digit_expansion (mem_range.mp ha)]
    simp [hit]
  rw [sum_congr rfl he, sum_ite_eq_of_mem]
  exact mem_range.mpr (Nat.mod_lt _ (by decide))

lemma oneDigit_norm {j U : ℕ} (hj : j ≤ U) {f : ℕ → ℂ}
    (hf : ∀ a < 10, ‖f a‖ ≤ 1) : ∑ h ∈ range (grid j), ‖coef j f h‖ ≤ loss U := by
  have hl : Real.log (grid j) ≤ Real.log (grid U) := by
    apply Real.log_le_log (by exact_mod_cast grid_pos j)
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.succ_le_succ hj)
  calc
    _ ≤ ∑ h ∈ range (grid j), ∑ a ∈ range 10, ‖f a * coeff j a h‖ :=
      sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ = ∑ a ∈ range 10, ∑ h ∈ range (grid j), ‖f a * coeff j a h‖ := sum_comm
    _ ≤ ∑ _a ∈ range 10, 2*(1+Real.log (grid U)) := by
      apply sum_le_sum
      intro a ha
      refine le_trans ?_ ((coeff_l1 j a).trans (by linarith))
      exact sum_le_sum (fun h _ => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hf a (mem_range.mp ha)))
    _ = _ := by rw [sum_const, card_range,nsmul_eq_mul]; unfold loss; push_cast; ring

def higherWave (D U : ℕ) (I : Finset ℕ) (v : ℕ → ℂ) : Prop :=
  v = 1 ∨ ∃ j h, j ∈ Icc D U ∧ (∀ i ∈ I, i < j) ∧ ¬10 ∣ h ∧ v = wave (grid j) h

lemma over_step {D U i : ℕ} {I : Finset ℕ} {v : ℕ → ℂ}
    (hv : higherWave D U (insert i I) v) (hi : i ∈ Icc D U) (hi' : ∀ a ∈ I, a < i)
    {h : ℕ} (hh : h = 0 ∨ ¬ 10 ∣ h) :
    higherWave D U I (v * wave (grid i) h) := by
  rcases hv with he|⟨j,a,hj,hij,ha,he⟩
  · rw [he,one_mul]
    rcases hh with h₀|h₁
    · left; ext; simp [wave,h₀]
    · exact Or.inr ⟨i,h,hi,hi',h₁,rfl⟩
  · have hm := hij i (mem_insert_self i I)
    right
    refine ⟨j,a + h*10^(j-i),hj,fun b hb => hij b (mem_insert_of_mem hb),
      combine_nonzero hm ha h,?_⟩
    rw [he]
    ext x
    exact combine hm a h x

def Small (D U : ℕ) (T : (ℕ → ℂ) →ₗ[ℂ] ℂ) (ε : ℝ) : Prop :=
  T 1 = 0 ∧ ∀ j ∈ Icc D U, ∀ h, ¬10 ∣ h → ‖T (wave (grid j) h)‖ ≤ ε

theorem transfer_aux {D U : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {T : (ℕ → ℂ) →ₗ[ℂ] ℂ}
    (hs : Small D U T ε) (g : ℕ → ℕ → ℂ)
    (I : Finset ℕ) (hI : I ⊆ Icc D U) (hg : ∀ i ∈ I, ∀ a < 10, ‖g i a‖ ≤ 1)
    (v : ℕ → ℂ) (hv : higherWave D U I v) :
    ‖T (v * ∏ i ∈ I, oneDigit i (g i))‖ ≤ loss U ^ I.card * ε := by
  induction I using Finset.induction_on_max generalizing v with
  | empty =>
    simp only [prod_empty,mul_one,card_empty,pow_zero,one_mul]
    rcases hv with rfl|⟨j,h,hj,_,hh,rfl⟩
    · simpa [hs.1] using hε
    · exact hs.2 j hj h hh
  | insert i I hi ih =>
    have hn : i ∉ I := fun h => (lt_irrefl _) (hi i h)
    have hiu := hI (mem_insert_self i I)
    have hsub : I ⊆ Icc D U := fun _ h => hI (mem_insert_of_mem h)
    have hgg : ∀ j ∈ I, ∀ a < 10, ‖g j a‖ ≤ 1 := fun j h => hg j (mem_insert_of_mem h)
    let P := ∏ j ∈ I, oneDigit j (g j)
    have he : v * ∏ j ∈ insert i I, oneDigit j (g j) =
        ∑ h ∈ range (grid i), coef i (g i) h • ((v * wave (grid i) h) * P) := by
      rw [prod_insert hn]
      ext x
      change (v * (oneDigit i (g i) * P)) x = _
      simp only [Pi.mul_apply,oneDigit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [← oneDigit_eq i (g i) x, sum_mul,mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    rw [he, map_sum]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ h ∈ range (grid i), ‖coef i (g i) h‖ * (loss U ^ I.card * ε) := by
        apply sum_le_sum
        intro h hh
        rw [map_smul,smul_eq_mul,norm_mul]
        by_cases hc : coef i (g i) h = 0
        · simp [hc]
        · have hgood : h=0 ∨ ¬10 ∣ h := or_iff_not_imp_left.mpr (fun h0 h10 =>
            hc (coef_zero i h _ hh h0 h10))
          exact mul_le_mul_of_nonneg_left (ih hsub hgg _ (over_step hv hiu hi hgood)) (norm_nonneg _)
      _ ≤ loss U * (loss U ^ I.card * ε) := by
        rw [← sum_mul]
        have hl : 0 ≤ loss U := le_trans zero_le_one (loss_bound _)
        exact mul_le_mul_of_nonneg_right (oneDigit_norm (mem_Icc.mp hiu).2
          (hg i (mem_insert_self _ _))) (by positivity)
      _ = _ := by rw [card_insert_of_notMem hn,pow_succ']; ring

theorem joint {D U : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {T : (ℕ → ℂ) →ₗ[ℂ] ℂ}
    (hs : Small D U T ε) (g : ℕ → ℕ → ℂ)
    (I : Finset ℕ) (hI : I ⊆ Icc D U) (hg : ∀ i ∈ I, ∀ a < 10, ‖g i a‖ ≤ 1) :
    ‖T (∏ i ∈ I, oneDigit i (g i))‖ ≤ loss U ^ I.card * ε := by
  simpa only [one_mul] using transfer_aux hε hs g I hI hg 1 (Or.inl rfl)
end
end MoranCount.Harmonic
end

-- A001101/DigitPolynomial.lean
section
open Finset Real
namespace MoranCount.Harmonic
noncomputable section

def centerDigit (a : ℕ) : ℝ := (2*(a:ℝ)-9)/9
def middle (I : Finset ℕ) (x : ℕ) := ∑ j ∈ I, centerDigit (digit j x)
def test (I : Finset ℕ) (x : ℕ) : ℂ := middle I x

lemma centerDigit_bound {a : ℕ} (ha : a < 10) : |centerDigit a| ≤ 1 := by
  have hh : (a:ℝ) ≤ 9 := by exact_mod_cast (show a ≤ 9 by omega)
  unfold centerDigit
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a]

lemma tuple {D U : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {T : (ℕ → ℂ) →ₗ[ℂ] ℂ}
    (hs : Small D U T ε) {I : Finset ℕ} (hI : I ⊆ Icc D U)
    {h : ℕ} (p : Fin h → I) :
    ‖T (∏ i, oneDigit (p i).val (fun a => (centerDigit a : ℂ)))‖ ≤ loss U ^ h * ε := by
  let f := fun i => (p i).val
  let J := univ.image f
  let g := fun (j a : ℕ) => ∏ _i ∈ univ.filter (fun i => f i = j), (centerDigit a : ℂ)
  have hsub : J ⊆ Icc D U := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact hI (p i).property
  have hg : ∀ j ∈ J, ∀ a < 10, ‖g j a‖ ≤ 1 := by
    intro j _ a ha
    unfold g
    rw [norm_prod]
    refine prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => ?_)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact centerDigit_bound ha
  have hj : ∀ i ∈ univ, f i ∈ J := fun _ hi => mem_image_of_mem f hi
  have he : (∏ j ∈ J, oneDigit j (g j)) =
      ∏ i, oneDigit (p i).val (fun a => (centerDigit a : ℂ)) := by
    funext x
    rw [Finset.prod_apply, Finset.prod_apply]
    exact prod_fiberwise_of_maps_to' hj (fun j => (centerDigit (digit j x) : ℂ))
  have hc : J.card ≤ h := card_image_le.trans (by simp)
  rw [← he]
  exact (joint hε hs g J hsub hg).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (loss_bound _) hc) hε)

theorem moment {D U : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {T : (ℕ → ℂ) →ₗ[ℂ] ℂ}
    (hs : Small D U T ε) {I : Finset ℕ} (hI : I ⊆ Icc D U) (h : ℕ) :
    ‖T (test I ^ h)‖ ≤ ((I.card:ℝ) * loss U)^h * ε := by
  have he : test I = ∑ j : I, oneDigit j.val (fun a => (centerDigit a:ℂ)) := by
    funext x
    rw [Finset.sum_apply,univ_eq_attach, sum_attach I (fun j => oneDigit j
      (fun a => (centerDigit a:ℂ)) x)]
    simp [test,middle,oneDigit]
  rw [he,Fintype.sum_pow,map_sum]
  apply le_trans (norm_sum_le _ _)
  refine (sum_le_card_nsmul _ _ _ (fun p _ => tuple hε hs hI p)).trans ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,
    mul_pow,mul_assoc]

def poly (z : ℂ) (I : Finset ℕ) (H : ℕ) : ℕ → ℂ :=
  ∑ n ∈ range H, (z^n / n.factorial) • (test I ^ n)

lemma poly_eq (z : ℂ) (I : Finset ℕ) (H x : ℕ) :
    poly z I H x = ∑ n ∈ range H, (z * test I x)^n / n.factorial := by
  simp only [poly,Finset.sum_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul,mul_pow,
    div_mul_eq_mul_div]

theorem polynomial {D U : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {T : (ℕ → ℂ) →ₗ[ℂ] ℂ}
    (hs : Small D U T ε) {I : Finset ℕ} (hI : I ⊆ Icc D U) (H : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {B : ℝ} (hb : 1 ≤ B) (hc : (I.card:ℝ) * loss U ≤ B) :
    ‖T (poly z I H)‖ ≤ (H:ℝ) * B^H * ε := by
  unfold poly
  rw [map_sum]
  apply le_trans (norm_sum_le _ _)
  have hl : 0 ≤ loss U := zero_le_one.trans (loss_bound U)
  refine le_trans (b := ∑ _n ∈ range H, B^H * ε) ?_ (by
    rw [sum_const,card_range,nsmul_eq_mul,mul_assoc])
  apply sum_le_sum
  intro n hn
  rw [map_smul,smul_eq_mul,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hu : ‖z‖ ^ n / (n.factorial:ℝ) ≤ 1 :=
    (div_le_one (by linarith)).mpr ((pow_le_one₀ (norm_nonneg _) hz).trans hf)
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ((moment hε hs hI n).trans
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hc n).trans
      (pow_le_pow_right₀ hb (mem_range.mp hn).le)) hε))
end
end MoranCount.Harmonic
end

-- A001101/DigitTaylor.lean
section
open Finset Real Filter Topology
namespace MoranCount.Harmonic
noncomputable section

lemma exp_tail (z : ℂ) (H : ℕ) :
    ‖Complex.exp z - ∑ n ∈ range H, z ^ n / n.factorial‖ ≤ Real.exp (2*‖z‖) / 2^H := by
  refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z H).trans ?_
  have ht := (NormedSpace.expSeries_div_hasSum_exp ‖z‖).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at ht
  apply le_of_tendsto (ht.sub_const _)
  filter_upwards [eventually_ge_atTop H] with N hN
  rw [sum_range_sub_sum_range hN, le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity) N)
  refine le_trans (b:=∑ n ∈ (range N).filter (fun n => H ≤ n), (2*‖z‖)^n/n.factorial)
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
  intro n hn
  rw [mul_pow,div_mul_eq_mul_div,mul_comm (‖z‖^n)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hn).2) (by positivity)) (by positivity)

lemma full {k x : ℕ} (hx : x < 10^k) :
    middle (range k) x = dev k (S x) / 9 := by
  induction k generalizing x with
  | zero =>
    have he : x=0 := by simpa using hx
    simp [middle,he,S,dev]
  | succ k ih =>
    have h : x/10 < 10^k := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have hd (j : ℕ) : digit (j+1) x = digit j (x/10) := by
      rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']
    have hs : S x = (x%10) + S (x/10) := by
      simpa only [Nat.mod_add_div] using decimal_add (Nat.mod_lt x (by decide : 0 < 10)) (x/10)
    rw [middle, Finset.sum_range_succ']
    simp only [hd]
    change middle (range k) (x/10) + _ = _
    rw [ih h,hs]
    unfold centerDigit digit dev
    simp only [pow_zero,Nat.div_one]
    push_cast
    ring

lemma omitted {k : ℕ} {I : Finset ℕ} (hi : I ⊆ range k) (x : ℕ) :
    |middle (range k) x - middle I x| ≤ ((range k \ I).card : ℝ) := by
  unfold middle
  rw [← sum_sdiff hi,add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 (fun j _ =>
    centerDigit_bound (Nat.mod_lt _ (by decide : 0 < 10)))).trans ?_
  rw [nsmul_eq_mul,mul_one]

def char (z : ℂ) (I : Finset ℕ) (x : ℕ) := Complex.exp (z * test I x)

lemma char_norm {z : ℂ} (hz : z.re = 0) (I : Finset ℕ) (x : ℕ) :
    ‖char z I x‖ = 1 := by
  simp [char,test,Complex.norm_exp,Complex.mul_re,hz]

lemma char_diff {k : ℕ} {I : Finset ℕ} (hi : I ⊆ range k)
    {z : ℂ} (hz : z.re = 0) (h : ‖z‖ * (range k \ I).card ≤ 1) (x : ℕ) :
    ‖char z (range k) x - char z I x‖ ≤ 2 * (‖z‖ * (range k \ I).card) := by
  let w := z * (test (range k) x - test I x)
  have hw : ‖w‖ ≤ ‖z‖ * (range k \ I).card := by
    unfold w test
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (omitted hi x) (norm_nonneg _)
  have he : char z (range k) x - char z I x = (Complex.exp w - 1) * char z I x := by
    unfold char w
    rw [sub_mul,one_mul,← Complex.exp_add]
    ring_nf
  rw [he,norm_mul,char_norm hz,mul_one]
  exact (Complex.norm_exp_sub_one_le (hw.trans h)).trans (by gcongr)

def remCost (k H : ℕ) (z : ℂ) := 2 * Real.exp (2+2*k*‖z‖^2) / 2^H

theorem remainder {k H : ℕ} {I : Finset ℕ} (hi : I ⊆ range k)
    {z : ℂ} (h : ‖z‖ * (range k \ I).card ≤ 1) :
    (∑ x ∈ range (10^k), ‖char z I x - poly z I H x‖) ≤ 10^k * remCost k H z := by
  let t := 2 * ‖z‖ / 9
  have ht : 0 ≤ t := by unfold t; positivity
  have hpt (x : ℕ) (hx : x ∈ range (10^k)) :
      ‖char z I x - poly z I H x‖ ≤
        Real.exp 2 * (Real.exp (t*dev k (S x)) + Real.exp (-t*dev k (S x))) / 2^H := by
    rw [poly_eq,char]
    refine (exp_tail _ _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have he : 2*‖z * test I x‖ ≤ 2 + t*|dev k (S x)| := by
      have hh : |middle I x| ≤ |dev k (S x)| / 9 + (range k \ I).card := by
        have h₁ := abs_sub_abs_le_abs_sub (middle I x) (middle (range k) x)
        rw [abs_sub_comm (middle I x)] at h₁
        have h₂ := h₁.trans (omitted hi x)
        rw [full (mem_range.mp hx),abs_div,abs_of_pos (by norm_num : (0:ℝ)<9)] at h₂
        linarith
      rw [norm_mul,test,Complex.norm_real,Real.norm_eq_abs]
      unfold t
      linarith [mul_le_mul_of_nonneg_left hh (norm_nonneg z)]
    refine (Real.exp_le_exp.mpr he).trans ?_
    rw [Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases le_total 0 (dev k (S x)) with hp|hn
    · rw [abs_of_nonneg hp]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hn,mul_neg,← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (sum_le_sum hpt).trans ?_
  rw [← Finset.sum_div,← mul_sum,sum_add_distrib]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (moment_bound k t) (moment_bound k (-t))) (Real.exp_pos _).le) (by positivity)) ?_
  rw [neg_sq,show 81 * (k:ℝ) * t^2 / 2 = 2*k*‖z‖^2 by unfold t; ring,remCost,Real.exp_add]
  exact le_of_eq (by ring)
end
end MoranCount.Harmonic
end

-- A001101/DigitSieve.lean
section
open Finset Real
namespace MoranCount.Harmonic
noncomputable section

lemma mod_nine (a b : ℕ) :
    ∑ r ∈ range 9, wave 9 r a / wave 9 r b =
      (9:ℂ) * if a%9 = b%9 then 1 else 0 := by
  have h₉ : 0 < 9 := by decide
  simpa only [Nat.cast_ofNat] using calc
    _ = ∑ r ∈ range 9, (ζ 9^(a%9) / ζ 9^(b%9))^r := by
      apply sum_congr rfl
      intro r _
      rw [← wave_mod h₉ r a, ← wave_mod h₉ r b, wave, wave,div_pow,
        pow_right_comm (ζ 9) r (a%9),pow_right_comm (ζ 9) r (b%9)]
    _ = ((9:ℕ):ℂ) * if a%9 = b%9 then 1 else 0 :=
      orthogonality h₉ (primitive h₉) (Nat.mod_lt a h₉) (Nat.mod_lt b h₉)

lemma sieve_identity (s : Finset ℕ) (u : ℕ → ℕ) (v b j h : ℕ) :
    9 * (∑ i ∈ s with v*u i % 9 = b%9, wave (grid j) h (v*u i)) =
      ∑ r ∈ range 9, (∑ i ∈ s, wave (den j h v (r*v)) (num j h v (r*v)) (u i)) / wave 9 r b := by
  simp only [Finset.sum_div]
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl
  intro i _
  have he (r : ℕ) : wave (den j h v (r*v)) (num j h v (r*v)) (u i) =
      wave (grid j) h (v*u i) * wave 9 r (v*u i) := by
    rw [← cast_wave]
    congr 1
    unfold wave
    rw [pow_mul]
    rw [← pow_mul]
  simp only [he,mul_div_assoc]
  rw [← mul_sum,mod_nine]
  split <;> ring

theorem sieve {s : Finset ℕ} {u : ℕ → ℕ} {v : ℕ} (hv : 0 < v) (b : ℕ)
    {D U j h : ℕ} (hj : j ∈ Icc D U) (hh : ¬10 ∣ h) {E : ℝ}
    (he : ∀ q a : ℕ, 0 < q → a.Coprime q → 2^(D+1) ≤ v*q → q ≤ 9 * grid U →
      ‖∑ i ∈ s, wave q a (u i)‖ ≤ E) :
    ‖∑ i ∈ s with v*u i % 9 = b%9, wave (grid j) h (v*u i)‖ ≤ E := by
  have h₉ : (0:ℝ)<9 := by norm_num
  apply (mul_le_mul_iff_right₀ h₉).mp
  rw [show (9:ℝ) = ‖(9:ℂ)‖ by norm_num, ← norm_mul,sieve_identity]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _r ∈ range 9, E) ?_ (by simp))
  apply sum_le_sum
  intro r _
  rw [norm_div, wave_norm (by decide : 0 < 9),div_one]
  obtain ⟨hq,hcop,_⟩ := red j h v (r*v)
  obtain ⟨hl,hu⟩ := denominator_bounds (j:=j) hv hh (r*v)
  obtain ⟨hd,hj'⟩ := mem_Icc.mp hj
  exact he _ _ hq hcop
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hd)).trans hl)
    (hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hj'))))

lemma wave_interval {q a : ℕ} (hq : 1 < q) (hcop : a.Coprime q) (n : ℕ) :
    ‖∑ i ∈ range n, wave q a (i+1)‖ ≤ q := by
  have hq' : 0 < q := by omega
  have hz := (primitive hq').pow_of_coprime a hcop
  have hf (k : ℕ) : (∑ i ∈ range (q*k), wave q a (i+1)) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_add,ih,zero_add]
      have he (i : ℕ) : wave q a (q*k+i+1) = (ζ q^a)^i * (ζ q^a) := by
        rw [wave,add_assoc,pow_add,pow_mul,hz.pow_eq_one,one_pow,one_mul,pow_succ]
      simp only [he,← sum_mul,hz.geom_sum_eq_zero hq,zero_mul]
  have he : q*(n/q)+n%q=n := Nat.div_add_mod n q
  conv_lhs => rw [← he,sum_range_add,hf,zero_add]
  refine (norm_sum_le _ _).trans ?_
  simp only [wave_norm hq',sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt n hq').le

theorem reference_wave (X d : ℕ) {D U j h : ℕ} (hj : j ∈ Icc D U) (hh : ¬10 ∣ h) :
    ‖∑ i ∈ refs X d, wave (grid j) h (i+1)‖ ≤ 9 * (grid U : ℝ) := by
  have he (q a : ℕ) (_ : 0 < q) (hcop : a.Coprime q) (hl : 2^(D+1) ≤ 1*q)
      (hu : q ≤ 9*grid U) : ‖∑ i ∈ range (refSize X), wave q a (i+1)‖ ≤ 9*(grid U:ℝ) := by
    have hq : 1 < q := by
      rw [one_mul] at hl
      exact lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) hl
    exact (wave_interval hq hcop _).trans (by exact_mod_cast hu)
  simpa only [one_mul,refs] using sieve (s:=range (refSize X)) (u:=fun i => i+1)
    (v:=1) (by decide) d hj hh he

def PrimeLinear (X d D U : ℕ) (E : ℝ) : Prop :=
  ∀ q a : ℕ, 0 < q → a.Coprime q → 2^(D+1) ≤ d*q → q ≤ 9 * grid U →
    ‖∑ p ∈ range (X/d+1) with p.Prime, wave q a p‖ ≤ E

theorem prime_wave {X d D U j h : ℕ} (hd : 0 < d) (hj : j ∈ Icc D U)
    (hh : ¬10 ∣ h) {E : ℝ} (he : PrimeLinear X d D U E) :
    ‖∑ p ∈ candidates X d, wave (grid j) h (d*p)‖ ≤ E := by
  simpa only [filter_filter,candidates,id_eq] using sieve
    (s:=(range (X/d+1)).filter Nat.Prime) (u:=id) hd d hj hh he
end
end MoranCount.Harmonic
end

-- A001101/DigitSample.lean
section
open Finset Real
namespace MoranCount.Harmonic
noncomputable section

def sampled (X d : ℕ) : (ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun := fun f => (scale X:ℂ) * ∑ p ∈ candidates X d, f (d*p) -
    (offset X d:ℂ) * ∑ i ∈ refs X d, f (i+1)
  map_add' := by
    intro f g
    simp only [Pi.add_apply,sum_add_distrib]
    ring
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum]
    ring

lemma sampled_apply (X d : ℕ) (f : ℕ → ℂ) :
    sampled X d f = (scale X:ℂ) * ∑ p ∈ candidates X d, f (d*p) -
    (offset X d:ℂ) * ∑ i ∈ refs X d, f (i+1) := rfl

lemma ref_card (X d : ℕ) : (refs X d).card = X/9 := by
  rw [refs,refSize,card_filter]
  suffices ∀ t : ℕ, (∑ i ∈ range (9*t), if (i+1)%9=d%9 then 1 else 0) = t from this _
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have he (i : ℕ) : (9*t+i+1)%9 = (i+1)%9 := by omega
    simp only [he]
    have hh : ∀ r : Fin 9, (∑ i ∈ range 9, if (i+1)%9=r.val then 1 else 0) = 1 := by decide
    rw [hh ⟨d%9,Nat.mod_lt _ (by decide)⟩]

lemma scale_nn (X : ℕ) : 0 ≤ scale X := by unfold scale; positivity
lemma offset_nn (X d : ℕ) : 0 ≤ offset X d := by unfold offset scale; positivity

lemma offset_mass {X : ℕ} (hx : 9 ≤ X) (d : ℕ) :
    offset X d * (refs X d).card = primeMass X d := by
  rw [ref_card,offset,div_mul_cancel₀ _ (Decimal.Bpos hx).ne']
  rfl

lemma sampled_constant {X : ℕ} (hx : 9 ≤ X) (d : ℕ) : sampled X d 1 = 0 := by
  rw [sampled_apply]
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one]
  have h := congrArg (fun x : ℝ => (x:ℂ)) (offset_mass hx d)
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast,primeMass] at h
  rw [h,sub_self]

lemma sampled_bound (X d : ℕ) (f : ℕ → ℂ) :
    ‖sampled X d f‖ ≤ scale X * ‖∑ p ∈ candidates X d, f (d*p)‖ +
      offset X d * ‖∑ i ∈ refs X d, f (i+1)‖ := by
  rw [sampled_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (scale_nn _),abs_of_nonneg (offset_nn _ _)]

lemma sampled_sup {X : ℕ} (hx : 9 ≤ X) (d : ℕ) {f : ℕ → ℂ} {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C) : ‖sampled X d f‖ ≤ 2 * primeMass X d * C := by
  have h (s : Finset ℕ) (g : ℕ → ℕ) : ‖∑ i ∈ s, f (g i)‖ ≤ s.card * C := by
    rw [← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ (fun i _ => hf (g i)))
  refine (sampled_bound X d f).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h _ (fun p => d*p)) (scale_nn _))
    (mul_le_mul_of_nonneg_left (h _ (fun i => i+1)) (offset_nn _ _))).trans ?_)
  rw [← mul_assoc,← mul_assoc (offset X d),offset_mass hx]
  exact le_of_eq (by unfold primeMass;ring)

lemma sampled_total {X d : ℕ} (hd : 0 < d) (f : ℕ → ℂ) :
    ‖sampled X d f‖ ≤ (scale X + offset X d) * ∑ x ∈ range (10^len X), ‖f x‖ := by
  have h (s : Finset ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g ↑s) (hb : ∀ i ∈ s, g i ≤ X) :
      ‖∑ i ∈ s, f (g i)‖ ≤ ∑ x ∈ range (10^len X), ‖f x‖ := by
    rw [← sum_image (f:=f) hg]
    refine (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((hb i hi).trans_lt (pow_above X))
  rw [add_mul]
  exact (sampled_bound _ _ f).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h _ (fun p => d*p) (fun _ _ _ _ he =>
      Nat.mul_left_cancel hd he) (fun _ hp => candidate_bound hp)) (scale_nn _))
    (mul_le_mul_of_nonneg_left (h _ (fun i => i+1) (fun _ _ _ _ he =>
      Nat.add_right_cancel he) (fun _ hi => (mem_range.mp (mem_filter.mp hi).1).trans_le
        (ref_le X))) (offset_nn _ _)))

def jointCost (X d U : ℕ) (E : ℝ) := scale X * E + offset X d * (9*(grid U:ℝ))

theorem sampled_small {X d D U : ℕ} (hx : 9 ≤ X) (hd : 0 < d) {E : ℝ}
    (he : PrimeLinear X d D U E) : Small D U (sampled X d) (jointCost X d U E) := by
  refine ⟨sampled_constant hx d,?_⟩
  intro j hj h hh
  exact (sampled_bound _ _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (prime_wave hd hj hh he) (scale_nn _))
    (mul_le_mul_of_nonneg_left (reference_wave X d hj hh) (offset_nn _ _)))

theorem char_estimate {X d D U : ℕ} (hx : 9 ≤ X) (hd : 0 < d) {E : ℝ}
    (hE : 0 ≤ E) (he : PrimeLinear X d D U E)
    {I : Finset ℕ} (hI : I ⊆ Icc D U) (hi : I ⊆ range (len X)) (H : ℕ)
    {z : ℂ} (hz : z.re = 0) (hz' : ‖z‖ ≤ 1) (h : ‖z‖ * (range (len X) \ I).card ≤ 1)
    {B : ℝ} (hb : 1 ≤ B) (hc : (I.card:ℝ) * loss U ≤ B) :
    ‖sampled X d (char z (range (len X)))‖ ≤
      2 * primeMass X d * (2 * (‖z‖ * (range (len X) \ I).card)) +
      ((scale X + offset X d) * (10^len X * remCost (len X) H z) +
      (H:ℝ) * B^H * jointCost X d U E) := by
  have he' : 0 ≤ jointCost X d U E := by
    have h₁ := scale_nn X
    have h₂ := offset_nn X d
    unfold jointCost
    positivity
  have h₁ := sampled_sup hx d (f:=char z (range (len X)) - char z I)
    (fun x => char_diff hi hz h x)
  have h₂ := (sampled_total (X:=X) hd (char z I - poly z I H)).trans
    (mul_le_mul_of_nonneg_left (remainder (H:=H) hi h) (add_nonneg (scale_nn _) (offset_nn _ _)))
  have h₃ := polynomial he' (sampled_small hx hd he) hI H hz' hb hc
  rw [map_sub] at h₁ h₂
  exact (norm_le_norm_sub_add _ (sampled X d (char z I))).trans (add_le_add h₁
    ((norm_le_norm_sub_add _ (sampled X d (poly z I H))).trans (add_le_add h₂ h₃)))
end
end MoranCount.Harmonic
end

-- A001101/DigitPhase.lean
section
open Real Finset
namespace MoranCount.Harmonic
noncomputable section

def angle (X j r : ℕ) : ℂ :=
  ((π*((j:ℝ) - r*((len X:ℝ)+1))/((len X:ℝ)+1):ℝ):ℂ) * Complex.I

lemma angle_re (X j r : ℕ) : (angle X j r).re = 0 := by rw [angle,Complex.mul_re,Complex.ofReal_im]; simp

lemma u_four (X : ℕ) : (u X)^4 = len X := by
  rw [show (u X)^4 = ((u X)^2)^2 by ring,u_sq,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem angle_bound {X j r : ℕ} (hj : j ∈ arc X r) :
    ‖angle X j r‖ ≤ 400 * (l X)^2 / (u X)^2 := by
  have hu := u_pos X
  have hh := (mem_filter.mp hj).2
  rw [angle,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : (0:ℝ) < len X+1)]
  refine (div_le_div_of_nonneg_right (mul_le_mul Real.pi_lt_four.le hh
    (abs_nonneg _) (by norm_num)) (by positivity)).trans ?_
  have h : (u X)^4 ≤ (len X:ℝ)+1 := by rw [u_four]; linarith
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans ?_
  exact le_of_eq (by field_simp;ring)

lemma root_angle (X j r : ℕ) :
    root X ^ j = ζ 9 ^ r * Complex.exp (angle X j r * 2 / 9) := by
  have he : modulus X = 9*(len X+1) := by unfold modulus width len; omega
  have hx : (len X:ℂ) + 1 ≠ 0 := by exact_mod_cast (show len X + 1 ≠ 0 by omega)
  rw [root,ζ,angle,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add,he]
  congr 1
  push_cast
  field_simp
  ring

def rotate (X d : ℕ) (z : ℂ) := Complex.exp (-(z * ((dev (len X) d:ℂ) / 9)))

lemma rotate_norm (X d : ℕ) {z : ℂ} (hz : z.re = 0) : ‖rotate X d z‖ = 1 := by
  rw [rotate,Complex.norm_exp]
  simp [Complex.mul_re,hz]

lemma phase_angle {X x d : ℕ} (hx : x ≤ X) (hm : x%9=d%9) (j r : ℕ) :
    phase X d j x =
      rotate X d (angle X j r) * char (angle X j r) (range (len X)) x := by
  have hs : S x%9=d%9 := Eq.trans (Nat.modEq_nine_digits_sum x).symm hm
  have hw : (ζ 9^r)^S x = (ζ 9^r)^d := by
    change wave 9 r (S x) = wave 9 r d
    rw [← wave_mod (by decide : 0 < 9) r (S x),hs,wave_mod (by decide)]
  have hn : (ζ 9^r)^d ≠ 0 := pow_ne_zero _ (pow_ne_zero _
    ((primitive (by decide : 0 < 9)).ne_zero (by decide)))
  rw [phase,div_pow,pow_right_comm (root X) (S x),pow_right_comm (root X) d,root_angle X j r,
    mul_pow,mul_pow,hw,mul_div_mul_left _ _ hn,← Complex.exp_nat_mul,← Complex.exp_nat_mul,
    ← Complex.exp_sub,rotate,char,test,full (hx.trans_lt (pow_above X)),← Complex.exp_add]
  congr 1
  unfold dev
  push_cast
  ring

theorem sample_phase (X d j r : ℕ) :
    ‖balanced X d j‖ = ‖sampled X d (char (angle X j r) (range (len X)))‖ := by
  let z := angle X j r
  let f := char z (range (len X))
  have hp (p : ℕ) (h : p ∈ candidates X d) :
      phase X d j (d*p) = rotate X d z * f (d*p) :=
    phase_angle (candidate_bound h) (mem_filter.mp h).2.2 j r
  have hi (i : ℕ) (h : i ∈ refs X d) :
      phase X d j (i+1) = rotate X d z * f (i+1) :=
    phase_angle ((mem_range.mp (mem_filter.mp h).1).trans_le (ref_le X)) (mem_filter.mp h).2 j r
  have he : balanced X d j = rotate X d z * sampled X d f := by
    rw [balanced,primeSpectrum,sampled_apply,sum_congr rfl hp,sum_congr rfl hi,
      ← mul_sum,← mul_sum]
    ring
  rw [he,norm_mul,rotate_norm _ _ (angle_re _ _ _),one_mul]
end
end MoranCount.Harmonic
end

-- A001101/VaughanBlock.lean
section
open Finset Real Salt.MR Salt.LS Salt.ExpSum ArithmeticFunction
namespace MoranCount.Vaughan
noncomputable section

lemma log_len {X x : ℕ} (hx : x ≤ X) : Real.log x ≤ 9*(len X:ℝ) := by
  have h := log_nat_mono (hx.trans (pow_above X).le)
  rw [Nat.cast_pow,Real.log_pow] at h
  refine h.trans ?_
  push_cast
  rw [mul_comm (len X:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]) (Nat.cast_nonneg _)

lemma log_bound {X x : ℕ} (hx : x ≤ X) : 1+Real.log x ≤ 20*(len X:ℝ) := by
  have h : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  linarith [log_len hx]

lemma log_double {X x : ℕ} (hp : 0 < x) (hx : x ≤ X) :
    1+Real.log (2*(x:ℝ)) ≤ 20*(len X:ℝ) := by
  have h : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [log_len hx,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma active_real {Z M q X w K L P : ℝ} (hz : 0 ≤ Z) (hm : 0 ≤ M) (hq : 0 < q)
    (hx : 0 ≤ X) (hw : 0 < w) (hk : 1 ≤ K) (hl : 0 ≤ L) (hl' : L ≤ K)
    (hp : P ≤ K) (hzm : Z*M ≤ X)
    (hZ : Z ≤ X/w^2) (hM : M ≤ X/w^2) (hQ : q ≤ X/w^2) (hL : Z*M/q ≤ X/w^2) :
    √(Z * (L*L * (2*M * (Z + (M/q+1)*(6*Z + 12*q*P))))) ≤ 10*K^2*X/w := by
  have hk' : 0 < K := by linarith
  let A := X/w^2
  have ha : 0 ≤ A := by unfold A; positivity
  have hi : Z + (M/q+1)*(6*Z + 12*q*P) ≤ 37*A*K := by
    have he : Z + (M/q+1)*(6*Z + 12*q*P) =
        7*Z+6*(Z*M/q)+12*(M*P)+12*(q*P) := by field_simp; ring
    rw [he]
    have hmp : M*P ≤ A*K := (mul_le_mul_of_nonneg_left hp hm).trans
      (mul_le_mul_of_nonneg_right hM hk'.le)
    have hqp : q*P ≤ A*K := (mul_le_mul_of_nonneg_left hp hq.le).trans
      (mul_le_mul_of_nonneg_right hQ hk'.le)
    have hak := le_mul_of_one_le_right ha hk
    change Z ≤ A at hZ
    change Z*M/q ≤ A at hL
    linarith
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [show ∀ b : ℝ, Z * (L * L * (2 * M * b)) = 2*(Z*M)*L^2*b by intro b; ring]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  have hprod : 2*(Z*M)*L^2 ≤ 2*X*K^2 := by gcongr
  refine (mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ 37*A*K)).trans ?_
  have hk3 := pow_le_pow_right₀ hk (show 3 ≤ 4 by decide)
  have he : 2*X*K^2*(37*A*K) = 74*(X/w)^2*K^3 := by unfold A; ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left hk3 (by positivity : 0 ≤ 74*(X/w)^2)).trans ?_
  rw [show (10*K^2*X/w)^2 = 100*(X/w)^2*K^4 by ring]
  gcongr
  norm_num

lemma active_block {x X D E q w : ℕ} (hx : x ≤ X) (hD : w^2 ≤ D)
    (hd : D ≤ E) (he : E ≤ 2*D) (hw : 1 ≤ w) (hq : w^2 ≤ q)
    (hqx : q*w^2 ≤ X) (ha : (D+1)*(w^2+1) ≤ x) :
    typeIIBlockBd q x D E ≤ 10*(20*(len X:ℝ))^2*X/w := by
  have hp : 0 < w^2 := by positivity
  have hqp := hp.trans_le hq
  have hq' : q ≤ X := (Nat.le_mul_of_pos_right _ hp).trans hqx
  have he' : (E:ℝ) ≤ 2*D := by exact_mod_cast he
  have hd' : (D:ℝ) ≤ E := by exact_mod_cast hd
  have hD' : (D:ℝ) * w^2 ≤ X := by
    exact_mod_cast ((Nat.mul_le_mul (Nat.le_succ D) (Nat.le_succ (w^2))).trans (ha.trans hx))
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  let M := x/(D+1)
  have hmd : (M:ℝ) * D ≤ X := by
    exact_mod_cast ((Nat.mul_le_mul_left M (Nat.le_succ D)).trans ((Nat.div_mul_le_self _ _).trans hx))
  have hmd' : (M:ℝ) * w^2 ≤ X := (mul_le_mul_of_nonneg_left
    (show (w:ℝ)^2 ≤ D by exact_mod_cast hD) (Nat.cast_nonneg M)).trans hmd
  have hzm : ((E:ℝ)-D)*M ≤ X := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith : (E:ℝ)-D ≤ D) (Nat.cast_nonneg M)).trans hmd
  unfold typeIIBlockBd
  apply active_real (by linarith) (Nat.cast_nonneg _) (by positivity) (by positivity)
    (by positivity) (by linarith) (Real.log_natCast_nonneg _)
    (by linarith [log_len hx]) (log_bound hq') hzm
  · exact (show (E:ℝ)-D ≤ D by linarith).trans ((le_div_iff₀ (by positivity)).mpr hD')
  · exact (le_div_iff₀ (by positivity)).mpr hmd'
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hqx
  · exact div_le_div₀ (by positivity) hzm (by positivity) (by exact_mod_cast hq)

def row (V x : ℕ) (α : ℝ) (d : ℕ) := (moebius d:ℂ) *
  ∑ m ∈ Icc 1 x with V < d*m ∧ d*m ≤ x, (typeIIData V m:ℂ) * eR (α*((d*m:ℕ):ℝ))

theorem block {x X D E q w a : ℕ} (hx : x ≤ X) (hD : w^2 ≤ D)
    (hd : D ≤ E) (he : E ≤ 2*D) (hw : 1 ≤ w) (hq : w^2 ≤ q)
    (hqx : q*w^2 ≤ X) (hcop : a.Coprime q) :
    ‖∑ d ∈ Ioc D E, row (w^2) x ((a:ℝ)/q) d‖ ≤ 10*(20*(len X:ℝ))^2*X/w := by
  rcases lt_or_ge x ((D+1)*(w^2+1)) with h|h
  · unfold row
    rw [typeII_block_eq_zero h,norm_zero]
    positivity
  · have hcop' : Int.gcd (a:ℤ) (q:ℤ) = 1 := by rw [Int.gcd_natCast_natCast];exact hcop
    have hq' : 1 ≤ q := le_trans (by positivity : 0 < w^2) hq
    have ha : |(a:ℝ)/q - ((a:ℤ):ℝ)/q| ≤ 0/(q:ℝ)^2 := by simp
    exact (typeII_block_bound (V:=w^2) (x:=x) hq' (by norm_num) hcop' ha hd).trans
      (active_block hx hD hd he hw hq hqx h)
end
end MoranCount.Vaughan
end

-- A001101/VaughanTotal.lean
section
open Finset Real Salt.MR Salt.LS Salt.ExpSum ArithmeticFunction
namespace MoranCount.Vaughan
noncomputable section

lemma interval_cost (F : ℕ → ℂ) {A : ℕ → ℕ} (ha : Monotone A) (n : ℕ)
    (B : ℝ) (h : ∀ j, ‖∑ d ∈ Ioc (A j) (A (j+1)), F d‖ ≤ B) :
    ‖∑ d ∈ Ioc (A 0) (A n), F d‖ ≤ n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← sum_Ioc_consecutive F (ha (Nat.zero_le n)) (ha (Nat.le_succ n)),Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ih (h n))

theorem type_two {x X q w a : ℕ} (hx : x ≤ X) (hw : 1 ≤ w) (hwx : w^2 ≤ x)
    (hq : w^2 ≤ q) (hqx : q*w^2 ≤ X) (hcop : a.Coprime q) :
    ‖∑ d ∈ Ioc (w^2) x, row (w^2) x ((a:ℝ)/q) d‖ ≤ 16000 * (len X:ℝ)^3 * X / w := by
  let A (j : ℕ) := min x (w^2 * 2^j)
  have ha : Monotone A := fun _ _ h => min_le_min le_rfl
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
  have he (j : ℕ) : A (j+1) ≤ 2*A j := by
    unfold A
    by_cases h : x ≤ w^2 * 2^j
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by omega)
    · rw [min_eq_right (by omega : w^2 * 2^j ≤ x)]
      exact (min_le_right _ _).trans (by rw [pow_succ]; exact le_of_eq (by ring))
  have h₀ : A 0 = w^2 := by simp [A,min_eq_right hwx]
  have h₁ : A (4*len X) = x := by
    apply min_eq_left
    have h : x ≤ 2^(4*len X) := by
      rw [pow_mul]
      exact (hx.trans (pow_above X).le).trans (Nat.pow_le_pow_left (by decide) _)
    exact h.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h (j : ℕ) : ‖∑ d ∈ Ioc (A j) (A (j+1)), row (w^2) x ((a:ℝ)/q) d‖ ≤
      10*(20*(len X:ℝ))^2*X/w :=
    block hx (h₀ ▸ ha (Nat.zero_le j)) (ha (Nat.le_succ _)) (he _) hw hq hqx hcop
  have hh := interval_cost _ ha (4*len X) _ h
  rw [h₀,h₁] at hh
  exact hh.trans (le_of_eq (by push_cast; ring))

lemma type_one_real {A K x q W T L J L₁ L₂ L₃ : ℝ} (hA : 0 ≤ A) (hk : 1 ≤ K)
    (hx : 0 ≤ x) (hqx : x ≤ A) (hq : 0 ≤ q) (hqa : q ≤ A) (hw : 0 ≤ W)
    (hwa : W ≤ A) (ht : 0 ≤ T) (hta : T ≤ A)
    (hl : 0 ≤ L) (hlk : L ≤ K) (hj : 0 ≤ J) (hjk : J ≤ K)
    (h₁ : L₁ ≤ K) (h₂ : L₂ ≤ K) (h₃ : L₃ ≤ K) :
    2*L*(30*x*L₁+12*(W+q)*L₃) + J*(30*x*L₂+12*(T+q)*L₃) ≤ 162*A*K^2 := by
  have hk' : 0 < K := by linarith
  have hb (y P : ℝ) (hy : 0 ≤ y) (hya : y ≤ A) (hp : P ≤ K) :
      30*x*P + 12*(y+q)*L₃ ≤ 54*A*K := by
    have hm : x*P ≤ A*K := (mul_le_mul_of_nonneg_left hp hx).trans
      (mul_le_mul_of_nonneg_right hqx hk'.le)
    have hm' : (y+q)*L₃ ≤ (A+A)*K := (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ y+q)).trans (mul_le_mul_of_nonneg_right (add_le_add hya hqa) hk'.le)
    linarith
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hb W L₁ hw hwa h₁) (by positivity))
    (mul_le_mul_of_nonneg_left (hb T L₂ ht hta h₂) hj)) ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right (show 2*L+J ≤ 3*K by linarith)
    (by positivity : 0 ≤ 54*A*K)).trans (le_of_eq (by ring))

lemma k_bound {X w : ℕ} (hw : 1 ≤ w) : (X:ℝ)/w^2 ≤ (X:ℝ)/w := by
  have hp : (1:ℝ) ≤ w := by exact_mod_cast hw
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ hp (by decide))

lemma basic_cost {X x w : ℕ} (hx : x * w^2 ≤ X) (hw : 1 ≤ w) :
    x*Real.log x ≤ 20*(len X:ℝ)^3 * X / w := by
  have h₁ : (x:ℝ) ≤ X/(w:ℝ)^2 := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hx)
  have h₂ := log_bound ((Nat.le_mul_of_pos_right _ (by positivity : 0 < w^2)).trans hx)
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  refine (mul_le_mul (h₁.trans (k_bound hw)) (show Real.log x ≤ 20*(len X:ℝ)^3 by
    linarith [le_self_pow₀ hk (by decide : 3 ≠ 0)]) (Real.log_natCast_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem lambda_sum {x X q w a : ℕ} (hx : x ≤ X) (hw : 1 ≤ w)
    (hww : (w^2*w^2)*w^2 ≤ X) (hq : w^2 ≤ q) (hqx : q*w^2 ≤ X) (hcop : a.Coprime q) :
    ‖∑ n ∈ Icc 1 x, (vonMangoldt n:ℂ) * eR (((a:ℝ)/q)*n)‖ ≤
      100000 * (len X:ℝ)^3 * X / w := by
  let W := w^2
  have hp : 1 ≤ W := by change 0 < w^2; positivity
  have hwx : W * W ≤ X := (Nat.le_mul_of_pos_right (W*W) hp).trans hww
  have hw' : W ≤ X := (Nat.le_mul_of_pos_right W hp).trans hwx
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  rcases le_total x W with h|h
  · refine ((norm_lambda_head_le _ _).trans
      (basic_cost ((Nat.mul_le_mul_right W h).trans hwx) hw)).trans ?_
    gcongr
    norm_num
  have hcop' : Int.gcd (a:ℤ) (q:ℤ) = 1 := by rw [Int.gcd_natCast_natCast];exact hcop
  have hq' := hp.trans hq
  have ha : |(a:ℝ)/q - ((a:ℤ):ℝ)/q| ≤ 0/(q:ℝ)^2 := by simp
  refine (vinogradov_lambda hq' (by norm_num) hcop' ha hp hp h).trans ?_
  have hn := (Nat.le_mul_of_pos_right q hp).trans hqx
  have hqA : (q:ℝ) ≤ X/(w:ℝ)^2 := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hqx)
  have hwA : (W:ℝ) ≤ X/(w:ℝ)^2 := (le_div_iff₀ (by positivity)).mpr (by
    exact_mod_cast hwx)
  have htA : ((W*W:ℕ):ℝ) ≤ X/(w:ℝ)^2 := (le_div_iff₀ (by positivity)).mpr (by
    exact_mod_cast hww)
  have hxA : (x:ℝ)/q ≤ X/(w:ℝ)^2 :=
    div_le_div₀ (by positivity) (by exact_mod_cast hx) (by positivity) (by exact_mod_cast hq)
  have h₁ := type_one_real (by positivity) (show (1:ℝ) ≤ 20*(len X:ℝ) by linarith)
    (by positivity) hxA (by positivity) hqA (by positivity) hwA (by positivity) htA
    (Real.log_natCast_nonneg x) (by linarith [log_bound hx])
    (Real.log_natCast_nonneg (W*W)) (by linarith [log_bound hwx])
    (log_double hp hw') (log_double (Nat.mul_pos hp hp) hwx) (log_bound hn)
  have h₂ := type_two hx hw h hq hqx hcop
  refine (add_le_add (add_le_add (basic_cost hwx hw) h₁) h₂).trans ?_
  have h₃ : 162*((X:ℝ)/w^2)*(20*(len X:ℝ))^2 ≤ 64800*(len X:ℝ)^3*X/w := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (k_bound (X:=X) hw)
      (by norm_num : (0:ℝ) ≤ 162)) (sq_nonneg _)).trans ?_
    rw [show 162*((X:ℝ)/w)*(20*(len X:ℝ))^2 = 64800*(len X:ℝ)^2*X/w by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide : 2 ≤ 3)) (by norm_num))
      (by positivity)) (by positivity)
  refine (add_le_add (add_le_add le_rfl h₃) le_rfl).trans ?_
  simp only [div_eq_mul_inv]
  linarith [show 0 ≤ (len X:ℝ)^3*X*(w:ℝ)⁻¹ by positivity]
end
end MoranCount.Vaughan
end

-- A001101/VaughanPrime.lean
section
open Finset Real Salt.MR Salt.ExpSum ArithmeticFunction Chebyshev
namespace MoranCount.Vaughan
noncomputable section

def lw (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
def invlog (n : ℕ) := 1 / Real.log ((max 2 n:ℕ):ℝ)
lemma log_pos (n : ℕ) : 0 < Real.log ((max 2 n:ℕ):ℝ) := by
  have h := log_nat_mono (le_max_left 2 n)
  push_cast at h ⊢
  linarith [Real.log_two_gt_d9]
lemma invlog_pos (n : ℕ) : 0 ≤ invlog n := (one_div_pos.mpr (log_pos n)).le
lemma invlog_anti : Antitone invlog := fun n _ h =>
  one_div_le_one_div_of_le (log_pos n) (log_nat_mono (max_le_max le_rfl h))
lemma invlog_zero : invlog 0 ≤ 2 := by
  rw [invlog,div_le_iff₀ (log_pos _)]
  norm_num
  linarith [Real.log_two_gt_d9]

lemma abel {B : ℝ} (hB : 0 ≤ B) (A : ℕ → ℂ) {N : ℕ}
    (hh : ∀ k ≤ N, ‖∑ i ∈ Ioc 0 k, A i‖ ≤ B) :
    ‖∑ i ∈ Ioc 0 N, (invlog i:ℂ) * A i‖ ≤ 2*B := by
  rw [sum_Ioc_abel _ _ _ (Nat.zero_le N)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (invlog_pos _)]
  have h : (∑ i ∈ Ico 0 N,
      ‖((invlog (i+1)-invlog i : ℝ):ℂ) * ∑ j ∈ Ioc 0 i, A j‖) ≤
      (invlog 0 - invlog N)*B := by
    have he : invlog 0 - invlog N = ∑ i ∈ Ico 0 N, -(invlog (i+1)-invlog i) := by
      rw [sum_neg_distrib,sum_Ico_sub _ (Nat.zero_le N),neg_sub]
    rw [he,sum_mul]
    apply sum_le_sum
    intro i hi
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (invlog_anti (Nat.le_succ i)))]
    exact mul_le_mul_of_nonneg_left (hh i (mem_Ico.mp hi).2.le)
      (neg_nonneg.mpr (sub_nonpos.mpr (invlog_anti (Nat.le_succ i))))
  refine (add_le_add (mul_le_mul_of_nonneg_left (hh N le_rfl) (invlog_pos _))
    ((norm_sum_le _ _).trans h)).trans ?_
  rw [← add_mul,add_sub_cancel]
  exact mul_le_mul_of_nonneg_right invlog_zero hB

lemma prime_powers {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ = 1) (x : ℕ) :
    ‖∑ i ∈ Ioc 0 x, (lw i:ℂ)*f i‖ ≤
      ‖∑ i ∈ Icc 1 x, (vonMangoldt i:ℂ)*f i‖ + (psi x - theta x) := by
  have he : Icc 1 x = Ioc 0 x := by ext; simp only [mem_Icc,mem_Ioc];omega
  rw [he,psi_eq_sum_Icc,theta_eq_sum_Icc,Nat.floor_natCast, sum_filter,
    Icc_eq_cons_Ioc (Nat.zero_le x), sum_cons,sum_cons]
  simp only [ArithmeticFunction.map_zero,Nat.not_prime_zero,if_false,zero_add]
  rw [add_comm _ ((∑ _ ∈ Ioc 0 x, _) - _)]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← sub_mul,norm_mul,hf,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  by_cases hp : i.Prime
  · simp [lw,hp,vonMangoldt_apply_prime hp]
  · simp [lw,hp,abs_of_nonneg vonMangoldt_nonneg]

theorem primes_of_lambda {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ = 1) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : ∀ x : ℝ, psi x-theta x ≤ C*√x)
    {N X : ℕ} (hx : N ≤ X)
    (h : ∀ x ≤ N, ‖∑ i ∈ Icc 1 x, (vonMangoldt i:ℂ)*f i‖ ≤ B) :
    ‖∑ p ∈ range (N+1) with p.Prime, f p‖ ≤ 2*(B+C*√X) := by
  have he : (∑ p ∈ range (N+1) with p.Prime, f p) =
      ∑ i ∈ Ioc 0 N, (invlog i:ℂ) * ((lw i:ℂ)*f i) := by
    rw [Nat.range_succ_eq_Icc_zero,sum_filter,Icc_eq_cons_Ioc (Nat.zero_le N),sum_cons]
    simp only [Nat.not_prime_zero,if_false,zero_add]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.Prime
    · have hpos := log_pos i
      rw [max_eq_right hi.two_le] at hpos
      rw [if_pos hi,← mul_assoc,← Complex.ofReal_mul,lw,if_pos hi,invlog,
        max_eq_right hi.two_le,one_div,inv_mul_cancel₀ hpos.ne',Complex.ofReal_one,one_mul]
    · simp [lw,hi]
  rw [he]
  apply abel (by positivity)
  intro k hk
  exact (prime_powers hf k).trans (add_le_add (h k hk) ((hc k).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hk.trans hx)) hC)))

open Harmonic

lemma wave_phase {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    wave q a n = eR (((a:ℝ)/q)*n) := by
  have hp : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [wave,ζ,← Complex.exp_nat_mul,← Complex.exp_nat_mul,eR]
  congr 1
  push_cast
  field_simp

theorem linear_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X N q w a : ℕ, N ≤ X → 1 ≤ w →
      (w^2*w^2)*w^2 ≤ X → w^2 ≤ q → q*w^2 ≤ X → a.Coprime q →
      ‖∑ p ∈ range (N+1) with p.Prime, wave q a p‖ ≤ C * (len X:ℝ)^3 * X / w := by
  obtain ⟨K,hK⟩ := psi_sub_theta_le_mul_sqrt
  have hc (x : ℝ) : psi x - theta x ≤ |K| *√x :=
    (hK x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  refine ⟨2*(100000+|K|),by positivity,?_⟩
  intro X N q w a hx hw hw' hq hqx hcop
  have hqp := (show 0 < w^2 by positivity).trans_le hq
  have h (x : ℕ) (hxn : x ≤ N) :
      ‖∑ i ∈ Icc 1 x, (vonMangoldt i:ℂ)*wave q a i‖ ≤ 100000*(len X:ℝ)^3*X/w := by
    simp only [wave_phase hqp]
    exact lambda_sum (hxn.trans hx) hw hw' hq hqx hcop
  refine (primes_of_lambda (wave_norm hqp a) (by positivity) (abs_nonneg K) hc hx h).trans ?_
  have hk : (1:ℝ) ≤ (len X:ℝ)^3 := one_le_pow₀ (by exact_mod_cast len_pos X)
  have hws : (w:ℝ) ≤ √X := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (Nat.le_mul_of_pos_left (w^2) hqp).trans hqx
  have hs : √(X:ℝ) ≤ (len X:ℝ)^3*X/w := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hws (Real.sqrt_nonneg _)).trans ?_
    rw [Real.mul_self_sqrt (by positivity)]
    exact le_mul_of_one_le_left (by positivity) hk
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs (abs_nonneg K))) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_of_eq (by ring))
end
end MoranCount.Vaughan
end

-- A001101/MajorSize.lean
section
open Filter Finset Real
namespace MoranCount.Harmonic
noncomputable section

def low (X : ℕ) := ⌊u X⌋₊
def high (X : ℕ) := len X - low X - 1
def mid (X : ℕ) := Icc (low X) (high X)
def degree (X : ℕ) := ⌈(l X)^6⌉₊
def gain (X : ℕ) := len X ^ (10*(degree X + 1))

structure Good (X : ℕ) : Prop where
  base : 9 ≤ X
  lenmin : 200 ≤ len X
  logmin : 1000 ≤ l X
  large : 1000 * (l X)^7 ≤ u X

theorem eventually_good : ∀ᶠ X in atTop, Good X := by
  have hu : Tendsto u atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp lenR_tendsto)
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 7 one_ne_zero).comp hu).const_mul
    (1000 * (4:ℝ)^7)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 9,len_tendsto.eventually_ge_atTop 200,
    (Real.tendsto_log_atTop.comp lenR_tendsto).eventually_ge_atTop 1000,
    h.eventually_le_const zero_lt_one] with X hx hk hl hh
  refine ⟨hx,hk,hl,?_⟩
  have he : 1000*(l X)^7/u X ≤ 1 := by
    refine le_trans (le_of_eq ?_) hh
    simp only [Function.comp_def,one_mul,add_zero,u,l,Real.log_sqrt (Real.sqrt_nonneg _),
      Real.log_sqrt (Nat.cast_nonneg _)]
    ring
  exact (div_le_one (u_pos X)).mp he

variable {X : ℕ}
lemma Good.umin (g : Good X) : 2 ≤ u X := by
  linarith [g.large, one_le_pow₀ (show 1 ≤ l X by linarith [g.logmin]) (n:=7)]

lemma Good.gap (g : Good X) : 2*low X+1 ≤ len X := by
  have h := g.umin
  have he : (2:ℝ)*low X+1 ≤ len X := by
    rw [← u_four]
    have hm : 4*u X ≤ u X ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ u X^2 by nlinarith) (u_pos X).le]
    linarith [pow_le_pow_right₀ (show 1 ≤ u X by linarith) (show 3 ≤ 4 by decide),
      show (low X:ℝ) ≤ u X from Nat.floor_le (u_pos _).le]
  exact_mod_cast he

lemma Good.top (g : Good X) : high X+1 + low X = len X := by
  have h := g.gap
  unfold high
  omega

lemma Good.sub (g : Good X) : mid X ⊆ range (len X) := by
  intro j hj
  exact mem_range.mpr (by have := (mem_Icc.mp hj).2;have := g.top;omega)

lemma Good.edges (g : Good X) : ((range (len X) \ mid X).card:ℝ) ≤ 2*u X := by
  rw [card_sdiff_of_subset g.sub,card_range,mid,Nat.card_Icc]
  have he : len X - (high X + 1 - low X) = 2*low X := by
    have := g.top; have := g.gap; omega
  rw [he,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (u_pos X).le) (by norm_num)

lemma Good.deg (g : Good X) : (degree X:ℝ)+1 ≤ 3*(l X)^6 := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ (l X)^6 by positivity)
  unfold degree
  linarith [one_le_pow₀ (show 1 ≤ l X by linarith [g.logmin]) (n:=6)]

lemma Good.degree_le (g : Good X) : degree X ≤ len X := by
  have h : (degree X:ℝ) ≤ len X := by
    have hl : 1 ≤ l X := by linarith [g.logmin]
    have hu : u X ≤ (len X:ℝ) := by rw [← u_four];exact le_self_pow₀ (u_ge _) (by decide)
    linarith [g.deg,g.large,pow_le_pow_right₀ hl (by decide : 6 ≤ 7),
      one_le_pow₀ hl (n:=6)]
  exact_mod_cast h

lemma Good.gain_big (g : Good X) : 9 * len X ≤ gain X := by
  have h := g.lenmin
  exact (Nat.mul_le_mul_right _ (show 9 ≤ len X by omega)).trans
    ((sq (len X)).ge.trans (Nat.pow_le_pow_right (len_pos _) (by omega : 2 ≤ 10*(degree X+1))))

lemma Good.gain_pos (g : Good X) : 1 ≤ gain X :=
  le_trans (show 0 < 9 * len X by have := len_pos X;positivity) g.gain_big

lemma Good.saving (g : Good X) : gain X ^ 8 ≤ 2 ^ low X := by
  have h : ((gain X:ℝ)^8) ≤ (2:ℝ)^low X := by
    have hg : (0:ℝ) < gain X := by exact_mod_cast g.gain_pos
    rw [← Real.log_le_log_iff (by positivity) (by positivity),gain,Nat.cast_pow,
      Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    have hp := Nat.lt_floor_add_one (u X)
    have hl : 1 ≤ l X := by linarith [g.logmin]
    have hh := mul_le_mul_of_nonneg_right g.deg (show 0 ≤ l X by linarith)
    have he : (low X:ℝ)*log 2 ≥ (low X:ℝ)/2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
        (Nat.cast_nonneg (α:=ℝ) (low X))]
    have hf : u X < (low X:ℝ)+1 := hp
    change (8:ℝ) * (10 * ((degree X:ℝ) + 1) * l X) ≤ _
    linarith [g.large,one_le_pow₀ hl (n:=7)]
  exact_mod_cast h

lemma Good.power_small (g : Good X) :
    (gain X^2 * gain X^2) * gain X^2 ≤ X := by
  have hd : 10^low X ≤ X := Nat.pow_le_of_le_log (by linarith [g.base] : X ≠ 0)
    (by have h := g.gap; unfold len at h;omega)
  rw [← pow_add,← pow_add]
  exact (Nat.pow_le_pow_right g.gain_pos (by decide : 2+2+2 ≤ 8)).trans
    (g.saving.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 10) _).trans hd))

lemma Good.upper_q (g : Good X) : (9 * grid (high X)) * gain X ^ 2 ≤ X := by
  have h₁ : 90 * gain X ^ 2 ≤ 10^low X := by
    have hb : 90 ≤ gain X := by linarith [g.lenmin,g.gain_big]
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right g.gain_pos (by decide : 2+1 ≤ 8)).trans
      (g.saving.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
  calc
    _ = grid (high X) * (90 * gain X ^ 2) := by ring
    _ ≤ grid (high X) * 10^low X := Nat.mul_le_mul_left _ h₁
    _ = 10 ^ len X := by rw [grid,← pow_add,g.top]
    _ ≤ 10 * X := by exact_mod_cast pow_below (X:=X) (by linarith [g.base])

lemma Good.lower_q (g : Good X) {d q : ℕ} (hd : d ∈ centre X) (hq : 2^(low X+1) ≤ d*q) :
    gain X^2 ≤ q := by
  have hdd : d ≤ gain X := ((mem_Icc.mp (mem_filter.mp hd).1).2).trans g.gain_big
  apply Nat.le_of_mul_le_mul_left _ g.gain_pos
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right g.gain_pos (by decide : 2+1 ≤ 8)).trans
    (g.saving.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)).trans
      (hq.trans (Nat.mul_le_mul_right _ hdd))))

theorem prime_middle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, Good X → ∀ d ∈ centre X,
    PrimeLinear X d (low X) (high X) (C*(len X:ℝ)^3*X/gain X) := by
  obtain ⟨C,hC,h⟩ := Vaughan.linear_bound
  refine ⟨C,hC,?_⟩
  intro X g d hd q a _ hcop hl hu
  exact h X (X/d) q (gain X) a (Nat.div_le_self _ _) g.gain_pos g.power_small
    (g.lower_q hd hl) ((Nat.mul_le_mul_right _ hu).trans g.upper_q) hcop
end
end MoranCount.Harmonic
end

-- A001101/MajorBudget.lean
section
open Real Finset MoranCount.Decimal
namespace MoranCount.Harmonic
noncomputable section

def budget := 81+18*massCeil
lemma budget_pos : 0 < budget := by unfold budget; linarith [massCeil_pos]

variable {X d : ℕ}
lemma Good.price (g : Good X) : (mid X).card * loss (high X) ≤ (len X:ℝ)^3 := by
  have hc : ((mid X).card:ℝ) ≤ len X := by
    exact_mod_cast (card_le_card g.sub).trans (card_range _).le
  have hl : 0 ≤ loss (high X) := zero_le_one.trans (loss_bound _)
  have hk : (200:ℝ) ≤ len X := by exact_mod_cast g.lenmin
  have hh : grid (high X) ≤ X := by
    have he := (Nat.le_mul_of_pos_left (grid (high X)) (by decide : 0 < 9))
    exact he.trans ((Nat.le_mul_of_pos_right _ (by have := g.gain_pos; positivity :
      0 < gain X^2)).trans g.upper_q)
  have hu : loss (high X) ≤ (len X:ℝ)^2 := by
    unfold loss
    nlinarith [Vaughan.log_len hh]
  rw [pow_succ']
  exact mul_le_mul hc hu hl (by positivity)

lemma Good.char_bounds (g : Good X) {z : ℂ} (hz : ‖z‖ ≤ 400*(l X)^2/(u X)^2) :
    ‖z‖ ≤ 1 ∧ ‖z‖ * (range (len X) \ mid X).card ≤ 800 * (l X)^2 / u X ∧
    800 * (l X)^2 / u X ≤ 1 := by
  have hu := u_pos X
  have hl : 1 ≤ l X := by linarith [g.logmin]
  have hc : 800*(l X)^2 ≤ u X :=
    (show 800*(l X)^2 ≤ 1000*(l X)^7 by gcongr;norm_num;norm_num).trans g.large
  refine ⟨hz.trans ((div_le_one (by positivity)).mpr ?_),?_,(div_le_one hu).mpr hc⟩
  · nlinarith [g.umin,sq_nonneg (l X)]
  · exact (mul_le_mul hz g.edges (Nat.cast_nonneg _) (by positivity)).trans
      (le_of_eq (by field_simp;ring))

lemma Good.rem (g : Good X) {z : ℂ} (hz : ‖z‖ ≤ 400*(l X)^2/(u X)^2) :
    remCost (len X) (degree X) z ≤ 1/(len X:ℝ)^4 := by
  have hu := u_pos X
  have hk : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have hl := g.logmin
  have hh : 2*(len X:ℝ)*‖z‖^2 ≤ 320000*(l X)^4 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (by positivity : 0 ≤ 2*(len X:ℝ))).trans ?_
    rw [← u_four]
    exact le_of_eq (by field_simp;ring)
  have hH : (l X)^6 ≤ degree X := Nat.le_ceil _
  have he : 1000000*(l X)^4 ≤ (l X)^6 := by
    rw [show (l X)^6=(l X)^2*(l X)^4 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hm : 1 ≤ l X := by linarith
  have hd : (l X)^6 / 2 ≤ (degree X:ℝ)*Real.log 2 := by
    have h := mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α:=ℝ) (degree X))
    linarith
  rw [remCost,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow,Real.log_pow]
  push_cast
  change Real.log 2 + (2 + 2*(len X:ℝ)*‖z‖^2) + 4*l X ≤ _
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),le_self_pow₀ hm (by decide : 4≠0)]

lemma Good.weights (g : Good X) (hm : primeMass X d ≤ massCeil) :
    scale X + offset X d ≤ budget * (len X:ℝ)^2/X := by
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by linarith [g.base])
  have hx : (X:ℝ) ≤ 18*(X/9:ℕ) := by
    exact_mod_cast (show X ≤ 18*(X/9:ℕ) by have := g.base;omega)
  have hb := Bpos g.base
  have hk : (1:ℝ) ≤ (len X:ℝ)^2 := one_le_pow₀ (by exact_mod_cast len_pos X)
  have hs : scale X ≤ 81*(len X:ℝ)^2/X := by
    unfold scale
    apply div_le_div_of_nonneg_right _ hp.le
    exact (pow_le_pow_left₀ (Real.log_natCast_nonneg X) (Vaughan.log_len (le_refl X)) 2).trans
      (le_of_eq (by ring))
  have ho : offset X d ≤ 18 * massCeil / X := by
    change primeMass X d / (X/9:ℕ) ≤ _
    rw [div_le_div_iff₀ hb hp]
    exact (mul_le_mul hm hx hp.le massCeil_pos.le).trans (le_of_eq (by ring))
  refine (add_le_add hs ho).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  unfold budget
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right
    (mul_nonneg (by norm_num) massCeil_pos.le) hk)

lemma Good.rem_paid (g : Good X) (hm : primeMass X d ≤ massCeil)
    {z : ℂ} (hz : ‖z‖ ≤ 400*(l X)^2/(u X)^2) :
    (scale X + offset X d) * (10^len X * remCost (len X) (degree X) z) ≤
      10 * budget / (len X:ℝ) := by
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by linarith [g.base])
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hb := budget_pos
  have hr : 0 ≤ remCost (len X) (degree X) z := by unfold remCost; positivity
  refine (mul_le_mul (g.weights hm) (mul_le_mul (pow_below (X:=X) (by linarith [g.base]))
    (g.rem hz) hr (by positivity)) (by positivity) (by positivity)).trans ?_
  have hk' : (0:ℝ) < len X := by linarith
  field_simp
  linarith

lemma Good.joint_paid (g : Good X) (hm : primeMass X d ≤ massCeil) {C : ℝ} (hC : 0 < C) :
    (degree X:ℝ) * ((len X:ℝ)^3)^degree X *
      jointCost X d (high X) (C*(len X:ℝ)^3*X/gain X) ≤ budget*(C+1)/len X := by
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hk' : (0:ℝ) < len X := by linarith
  have hg : (0:ℝ) < gain X := by exact_mod_cast g.gain_pos
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by linarith [g.base])
  have hb := budget_pos
  let A := (len X:ℝ)^3*X/gain X
  have ha : 0 ≤ A := by unfold A; positivity
  have h₁ : 9*(grid (high X):ℝ) ≤ A := by
    unfold A
    rw [le_div_iff₀ hg]
    refine le_trans ?_ (le_mul_of_one_le_left hp.le (one_le_pow₀ hk))
    exact_mod_cast ((Nat.mul_le_mul_left _ (le_self_pow₀ g.gain_pos (by decide : 2≠0))).trans g.upper_q)
  have hcost : jointCost X d (high X) (C*(len X:ℝ)^3*X/gain X) ≤
      budget*(len X:ℝ)^2/X * ((C+1)*A) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (g.weights hm) (by positivity))
    rw [jointCost,add_mul]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (scale_nn _)
      rw [show C*(len X:ℝ)^3*X/gain X = C*A by unfold A;ring]
      exact mul_le_mul_of_nonneg_right (by linarith) ha
    · exact mul_le_mul_of_nonneg_left (h₁.trans (le_mul_of_one_le_left ha (by linarith))) (offset_nn _ _)
  refine (mul_le_mul_of_nonneg_left hcost (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (degree X:ℝ) ≤ len X by exact_mod_cast g.degree_le) (by positivity)) (by positivity)).trans ?_
  have hpow : (len X:ℝ)^(3*degree X + 7) ≤ gain X := by
    rw [gain,Nat.cast_pow]
    exact pow_le_pow_right₀ hk (by omega)
  unfold A
  rw [← pow_mul]
  rw [pow_add] at hpow
  field_simp
  rwa [mul_comm]
end
end MoranCount.Harmonic
end

-- A001101/MajorFinal.lean
section
open Finset Real Filter
namespace MoranCount
open Harmonic Decimal

theorem major_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, MajorFor balanced C X := by
  obtain ⟨C,hC,h⟩ := prime_middle
  have hm := massCeil_pos
  have hb := budget_pos
  refine ⟨3200*massCeil + (10*budget + budget*(C+1)),by positivity,?_⟩
  filter_upwards [eventually_good,bounded_mass] with X g ha
  intro d hd j hj
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hj
  have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hu := u_pos X
  have hl : 1 ≤ l X := by linarith [g.logmin]
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hk' : (0:ℝ) < len X := by linarith
  have hle : 1/(len X:ℝ) ≤ l X ^ 2/u X := by
    have h₀ : u X ≤ (len X:ℝ) := by rw [← u_four];exact le_self_pow₀ (u_ge _) (by decide)
    exact div_le_div₀ (by positivity) (one_le_pow₀ hl) hu h₀
  have hangle := angle_bound hr
  obtain ⟨hz,he,he'⟩ := g.char_bounds hangle
  have hm' := ha d hd
  rw [sample_phase X d j r]
  refine (char_estimate g.base hd' (by positivity) (h X g d hd) (I:=mid X) (by exact subset_refl _)
    g.sub (degree X) (angle_re _ _ _) hz (he.trans he') (one_le_pow₀ hk) g.price).trans ?_
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)
  refine (add_le_add hh (add_le_add (g.rem_paid hm' hangle) (g.joint_paid hm' hC))).trans ?_
  rw [← add_div]
  refine (add_le_add le_rfl (show (10*budget + budget*(C+1))/(len X:ℝ) ≤
    (10*budget + budget*(C+1))*(l X^2/u X) by
      rw [← mul_one_div];exact mul_le_mul_of_nonneg_left hle (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem from_minor {C : ℝ} (hc : 0 ≤ C)
    (hmi : ∀ᶠ X in atTop, MinorFor primeSpectrum C X) :
    (type_of% @OMA.S_oeis_a001101.main) := by
  obtain ⟨B,hB,h⟩ := major_estimate
  refine from_prime_estimates (C:=B+C) (by positivity) ?_ ?_
  · filter_upwards [h] with X hX
    intro d hd j hj
    exact (hX d hd j hj).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (u_pos _).le)
  · filter_upwards [hmi] with X hX
    intro d hd j hj
    have hu := u_pos X
    exact (hX d hd j hj).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))

end MoranCount
end

-- A001101/MinorDFT.lean
section
open Finset Real
open scoped ComplexConjugate
namespace MoranCount.Minor
open Harmonic
noncomputable section

lemma blocks {A : Type} [AddCommMonoid A] (p n : ℕ) (f : ℕ → A) :
    ∑ x ∈ range (p*n), f x = ∑ j ∈ range n, ∑ i ∈ range p, f (i+j*p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Finset.sum_range_succ _ n]
    simp only [Nat.mul_comm n p,add_comm (p*n)]

def W (q h : ℕ) := (ζ q)⁻¹ ^ h
def dft (q : ℕ) (f : ℕ → ℂ) (h : ℕ) := (∑ i ∈ range q, f i * W q h ^ i) / q
def mask (t : ℂ) := (∑ i ∈ range 10, t^i) / 10
def pol (y : ℂ) (k : ℕ) (t : ℂ) := (∑ x ∈ range (10^k), y^(S x) * t^x) / 10^k
def F (y : ℂ) (k h : ℕ) := pol y k (W (10^k) h)

lemma W_norm {q : ℕ} (hq : 0 < q) (h : ℕ) : ‖W q h‖ = 1 := by
  simp [W,norm_pow,norm_inv,ζ_norm hq]

lemma conj_W {q : ℕ} (hq : 0 < q) (h x : ℕ) :
    conj (W q h ^ x) = wave q h x := by
  have he := Complex.mul_conj (ζ q)
  rw [Complex.normSq_eq_norm_sq,ζ_norm hq] at he
  have hc : conj (ζ q) = (ζ q)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm,he]; simp
  simp [W,wave,hc]

lemma dft_inv {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ) (x : ℕ) :
    ∑ h ∈ range q, dft q f h * wave q h x = f (x%q) := by
  have hp : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [dft,div_mul_eq_mul_div,sum_mul,mul_assoc]
  rw [← Finset.sum_div,sum_comm]
  have he (i : ℕ) (hi : i ∈ range q) : (∑ h ∈ range q, f i * (W q h ^ i * wave q h x)) =
      if x%q=i then f i*q else 0 := by
    unfold W
    rw [← mul_sum,block_orth hq x (mem_range.mp hi)]
    split <;> ring
  rw [sum_congr rfl he,sum_ite_eq_of_mem,mul_div_cancel_right₀ _ hp]
  exact mem_range.mpr (Nat.mod_lt _ hq)

lemma parseval {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    (∑ h ∈ range q, ‖dft q f h‖^2) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  have he (h : ℕ) : conj (dft q f h) = (∑ i ∈ range q, conj (f i) * wave q h i) / q := by
    simp only [dft,map_div₀,map_sum,map_mul,map_natCast,conj_W hq]
  simp only [he,← mul_div_assoc,mul_sum]
  rw [← Finset.sum_div,sum_comm]
  have hh (i : ℕ) (hi : i ∈ range q) :
      (∑ h ∈ range q, dft q f h * (conj (f i) * wave q h i)) = 1 := by
    simp_rw [mul_left_comm _ (conj (f i)),← mul_sum,dft_inv hq,Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hf]
    simp
  rw [sum_congr rfl hh,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast hq.ne')

lemma mask_parseval {t : ℂ} (ht : ‖t‖ = 1) :
    (∑ h ∈ range 10, ‖mask (t*W 10 h)‖^2) = 1 := by
  simpa only [mask,dft,mul_pow,Nat.cast_ofNat] using parseval
    (by decide : 0 < 10) (fun i => t^i) (fun _ => by simp [norm_pow,ht])

lemma pol_succ (y : ℂ) (k : ℕ) (t : ℂ) :
    pol y (k+1) t = mask (y*t) * pol y k (t^10) := by
  unfold pol mask
  rw [pow_succ', blocks,sum_comm,pow_succ',div_mul_div_comm]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Nat.mul_comm j 10,decimal_add (mem_range.mp hi),pow_add,pow_add,pow_mul,mul_pow]
  ring

lemma inverse (y : ℂ) (k x : ℕ) :
    ∑ h ∈ range (10^k), F y k h * wave (10^k) h x = y^S (x%10^k) := by
  simpa only [F,pol,dft,Nat.cast_pow,Nat.cast_ofNat] using
    dft_inv (show 0 < 10^k by positivity) (fun i => y^S i) x

lemma W_lift (k h i : ℕ) :
    W (10^(k+1)) (h+i*10^k) = W (10^(k+1)) h * W 10 i ∧
    W (10^(k+1)) (h+i*10^k) ^ 10 = W (10^k) h := by
  have he {p q a b : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : a*q = b*p) : W p a = W q b := by
    have h := congrFun (wave_eq hp hq hab) 1
    simpa [W,wave] using congrArg Inv.inv h
  have h₁ : W (10^(k+1)) (i*10^k) = W 10 i :=
    he (by positivity) (by decide) (by ring)
  have h₂ : W (10^(k+1)) (h*10) = W (10^k) h :=
    he (by positivity) (by positivity) (by ring)
  have h₃ : W (10^(k+1)) (h+i*10^k) = W (10^(k+1)) h * W 10 i := by
    rw [← h₁,W,W,W,pow_add]
  refine ⟨h₃,?_⟩
  rw [h₃,mul_pow,← h₂,W,W,W,← pow_mul,pow_right_comm ((ζ 10)⁻¹) i 10,
    (primitive (by decide : 0<10)).inv.pow_eq_one,one_pow,mul_one]

lemma F_lift (y : ℂ) (k h i : ℕ) :
    F y (k+1) (h+i*10^k) = mask (y * W (10^(k+1)) h * W 10 i) * F y k h := by
  rw [F,pol_succ,(W_lift k h i).2,(W_lift k h i).1,← mul_assoc,F]
end
end MoranCount.Minor
end

-- A001101/MinorGelfond.lean
section
open Finset Real
namespace MoranCount.Minor
open Harmonic
noncomputable section

def decay (y : ℂ) := 1 - ‖y^9-1‖^2 / 10000

variable {y t : ℂ}
lemma decay_lb (hy : ‖y‖ = 1) : 999/1000 ≤ decay y := by
  have h : ‖y^9-1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [norm_pow,hy];norm_num)
  unfold decay
  nlinarith [norm_nonneg (y^9-1)]
lemma decay_pos (hy : ‖y‖ = 1) : 0 < decay y := by linarith [decay_lb hy]
lemma decay_ub (y : ℂ) : decay y ≤ 1 := by unfold decay; linarith [sq_nonneg ‖y^9-1‖]

lemma chord_eq (ht : ‖t‖ = 1) : ‖1+t‖^2 + ‖t-1‖^2 = 4 := by
  rw [norm_sub_rev,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub,Complex.normSq_add,Complex.normSq_one,Complex.normSq_eq_norm_sq,ht]
  ring

lemma mask_contraction (ht : ‖t‖=1) : ‖mask t‖ ≤ 1 - ‖t-1‖^2/40 := by
  have he : (∑ i ∈ range 2, t^i) = 1+t := by simp [Finset.sum_range_succ]
  have hb : ‖∑ i ∈ range 8, t^(2+i)‖ ≤ 8 := by
    exact (norm_sum_le _ _).trans (by simp [norm_pow,ht])
  rw [mask,show 10=2+8 from rfl,sum_range_add,he,norm_div]
  norm_num
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<10)]
  refine (norm_add_le _ _).trans ?_
  nlinarith [chord_eq ht,sq_nonneg (‖1+t‖-2)]

lemma mask_one (ht : ‖t‖ = 1) : ‖mask t‖ ≤ 1 :=
  (mask_contraction ht).trans (sub_le_self _ (by positivity))

lemma pow_chord (ht : ‖t‖ = 1) (n : ℕ) : ‖t^n-1‖ ≤ n*‖t-1‖ := by
  rw [← geom_sum_mul,norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  simp [norm_pow,ht]

lemma mask_pair (hy : ‖y‖ = 1) (ht : ‖t‖ = 1) :
    ‖mask (y*t)‖ * ‖mask (y*t^10)‖ ≤ decay y ^ 2 := by
  let v := y*t
  let w := y*t^10
  have hv : ‖v‖ = 1 := by simp [v,hy,ht]
  have hw : ‖w‖ = 1 := by simp [w,hy,norm_pow,ht]
  have he : ‖y^9-1‖ ≤ 10*‖v-1‖ + ‖w-1‖ := by
    have hh : w*(y^9-1) = v^10-w := by unfold v w;ring
    rw [← one_mul ‖y^9-1‖,← hw,← norm_mul,hh]
    exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
      (add_le_add (by simpa using pow_chord hv 10) (norm_sub_rev _ _).le)
  have h (x : ℂ) (hx : ‖x‖ = 1) (hb : ‖y^9-1‖ ≤ 11*‖x-1‖) :
      ‖mask x‖ ≤ decay y^2 := by
    refine (mask_contraction hx).trans ?_
    unfold decay
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2,
      sq_nonneg (‖y^9-1‖^2),sq_nonneg ‖x-1‖]
  rcases le_total ‖v-1‖ ‖w-1‖ with hl|hl
  · exact (mul_le_of_le_one_left (norm_nonneg _) (mask_one hv)).trans (h w hw (by linarith))
  · exact (mul_le_of_le_one_right (norm_nonneg _) (mask_one hw)).trans (h v hv (by linarith))

lemma pol_bound (hy : ‖y‖ = 1) (k : ℕ) (ht : ‖t‖ = 1) :
    ‖pol y k t‖ ≤ decay y ^ (k-1) := by
  induction k using Nat.twoStepInduction generalizing t with
  | zero => simp [pol,S]
  | one =>
    rw [pol_succ]
    simpa [pol,S] using mask_one (show ‖y*t‖ = 1 by simp [hy,ht])
  | more k ih _ =>
    rw [pol_succ,pol_succ,norm_mul,norm_mul,← mul_assoc]
    have h := ih (show ‖(t^10)^10‖ = 1 by simp [norm_pow,ht])
    have hp := decay_pos hy
    refine (mul_le_mul (mask_pair hy ht) h (norm_nonneg _) (sq_nonneg _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one hp.le (decay_ub _) (by omega)

lemma minor_decay {X j : ℕ} (hj : j ∈ minor X) (hy : ‖y‖ = 1)
    (he : y^9 = (root X ^ j)^9) :
    decay y ≤ 1 - (l X)^4 / (20 * len X) := by
  have hh := Decimal.rho_bound hj
  unfold Decimal.rho at hh
  rw [← he] at hh
  have hp : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have h₁ : ‖1+y^9‖ ≤ 2 := by
    exact (norm_add_le _ _).trans (by simp [norm_pow,hy];norm_num)
  have hc := chord_eq (show ‖y^9‖=1 by simp [norm_pow,hy])
  have h₂ : 800*(l X)^4/(len X:ℝ) ≤ ‖y^9-1‖^2 := by
    rw [div_eq_mul_inv] at ⊢
    rw [div_eq_mul_inv (40*(l X)^4)] at hh
    nlinarith [mul_nonneg (norm_nonneg (1+y^9)) (sub_nonneg.mpr h₁)]
  rw [div_le_iff₀ hp] at h₂
  rw [decay,sub_le_sub_iff_left,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 0 ≤ (l X)^4 by positivity]
end
end MoranCount.Minor
end

-- A001101/MinorClasses.lean
section
open Real Finset
namespace MoranCount.Minor
open Harmonic
noncomputable section

def lifts (Q g a b : ℕ) := (range 10).filter (fun j => (b+j*Q)%g = a%g)

lemma allowed_shift {k g : ℕ} (hd : g ∣ 10^(k+1)) (hs : g < 10^(k+1)) :
    ∃ t : ℕ, (t=4 ∨ t=5) ∧ g ∣ t*10^k := by
  obtain ⟨m,hm⟩ := hd
  have hn : m ≠ 1 := by
    intro h
    rw [h,mul_one] at hm
    omega
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd hn
  have hpg : p*g ∣ 10^(k+1) := by rw [hm,Nat.mul_comm p]; exact Nat.mul_dvd_mul_left _ hdp
  have hp10 := hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p g) hpg)
  rcases hp.dvd_mul.mp (show p ∣ 2*5 from hp10) with h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
    rw [he,pow_succ',show (10:ℕ)=2*5 from rfl,mul_assoc] at hpg
    exact ⟨5,Or.inr rfl,Nat.dvd_of_mul_dvd_mul_left (by decide) hpg⟩
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
    rw [he,pow_succ'] at hpg
    refine ⟨4,Or.inl rfl,?_⟩
    have h₂ : g ∣ 2*10^k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5)
      (by rw [← mul_assoc];exact hpg)
    exact h₂.trans (Nat.mul_dvd_mul_right (by decide : 2 ∣ 4) _)

lemma lift_card {Q g : ℕ} (hg : 0 < g) (hd : g ∣ 10*Q) (a b : ℕ) :
    ((lifts Q g a b).card:ℝ) * g ≤ 10*(g.gcd Q:ℝ) := by
  let d := g.gcd Q
  let r := g / d
  have hp : 0 < d := Nat.gcd_pos_of_pos_left _ hg
  have he : d*r = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left _ _)) hp
  have hr10 : r ∣ 10 := by
    apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hp
    rw [Nat.mul_left_comm d 10, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),he]
    exact hd
  have hc : (lifts Q g a b).card ≤ (range (10/r)).card := by
    refine card_le_card_of_injOn (fun i => i/r) ?_ ?_
    · intro i hi
      rw [SetLike.mem_coe,mem_range,Nat.div_lt_iff_lt_mul hr,Nat.div_mul_cancel hr10]
      exact mem_range.mp (mem_filter.mp hi).1
    · intro i hi j hj hij
      have hi' : b + i*Q ≡ a [MOD g] := (mem_filter.mp hi).2
      have hj' : b + j*Q ≡ a [MOD g] := (mem_filter.mp hj).2
      have hm : i%r = j%r := (Nat.ModEq.add_left_cancel' b
        (hi'.trans hj'.symm)).cancel_right_div_gcd hg
      change i/r = j/r at hij
      have h := Nat.mod_add_div i r
      rw [hm,hij,Nat.mod_add_div] at h
      exact h.symm
  rw [card_range] at hc
  have he' : (lifts Q g a b).card * g ≤ 10*d := by
    calc
      _ ≤ 10/r * g := Nat.mul_le_mul_right _ hc
      _ = 10*d := by rw [← he,Nat.mul_comm d,← Nat.mul_assoc,Nat.div_mul_cancel hr10]
  exact_mod_cast he'

lemma lift_empty {Q g a b : ℕ} (h : b%(g.gcd Q) ≠ a%(g.gcd Q)) :
    lifts Q g a b = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have he : b+i*Q ≡ a [MOD g] := (mem_filter.mp hi).2
  have hd : b+i*Q ≡ a [MOD g.gcd Q] := he.of_dvd (Nat.gcd_dvd_left _ _)
  apply h
  have h₀ : (i*Q)%(g.gcd Q)=0 := Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) i)
  simpa only [Nat.ModEq,Nat.add_mod b,h₀,add_zero,Nat.mod_mod] using hd

lemma W_mod {q : ℕ} (hq : 0 < q) (i : ℕ) : W q (i%q) = W q i := by
  simpa [W,wave] using congrArg Inv.inv (wave_mod hq 1 i)

lemma far_lift {Q g a b : ℕ} (hg : g ∣ 10*Q) {t : ℕ} (ht : t=4 ∨ t=5) (hd : g ∣ t*Q)
    (hn : (lifts Q g a b).Nonempty) {z : ℂ} (hz : ‖z‖=1) :
    ∃ i ∈ lifts Q g a b, 4/5 ≤ ‖z*W 10 i-1‖ := by
  obtain ⟨j,hj⟩ := hn
  let i := (j+t)%10
  have hi : i ∈ lifts Q g a b := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    have h₁ : i*Q ≡ (j+t)*Q [MOD g] := by
      have h₀ : i ≡ j+t [MOD 10] := Nat.mod_mod _ _
      exact (h₀.mul_right' Q).of_dvd hg
    have h₂ : b+i*Q ≡ b+(j+t)*Q [MOD g] := h₁.add_left _
    apply Eq.trans (show (b+i*Q)%g = _ from h₂)
    rw [add_mul,← add_assoc,Nat.add_mod _ (t*Q),Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
    exact (mem_filter.mp hj).2
  have h₁ : 8/5 ≤ ‖W 10 t-1‖ := by
    have h := chord (q:=10) (h:=t) (by omega)
    exact le_trans (by rcases ht with rfl|rfl <;> norm_num) h
  have h₂ : 8/5 ≤ ‖z*W 10 i-z*W 10 j‖ := by
    have he : W 10 i = W 10 j * W 10 t := by
      rw [show i=(j+t)%10 from rfl,W_mod (by decide),W,W,W,pow_add]
    rw [he,← mul_assoc,← mul_sub_one,norm_mul,norm_mul,hz,W_norm (by decide),one_mul,one_mul]
    exact h₁
  have h := h₂.trans (norm_sub_le_norm_sub_add_norm_sub _ 1 _)
  rw [norm_sub_rev 1] at h
  rcases le_total (4/5) ‖z*W 10 i-1‖ with h'|h'
  · exact ⟨i,hi,h'⟩
  · exact ⟨j,hj,by linarith⟩
end
end MoranCount.Minor
end

-- A001101/MinorFibre.lean
section
open Finset Real
namespace MoranCount.Minor
open Harmonic
noncomputable section

lemma deficit {s : Finset ℕ} {f : ℕ → ℝ} (hc : s.card ≤ 10)
    (hf : (∑ i ∈ s, f i ^ 2) ≤ 1) (hs : ∃ i ∈ s, f i ≤ 1/4) :
    ∑ i ∈ s, f i ≤ 999/1000 * √(s.card:ℝ) := by
  obtain ⟨i,hi,hh⟩ := hs
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  have hr := Real.sqrt_pos.mpr hp
  have hd : (s.card:ℝ) ≤ 10 := by exact_mod_cast hc
  let b := √(s.card:ℝ)
  have hb : b ≤ 16/5 := Real.sqrt_le_iff.mpr (by constructor <;> linarith)
  have h₁ : 1/25 ≤ (b*f i -1)^2 := by
    have hx : b*f i ≤ 4/5 := (mul_le_mul_of_nonneg_left hh hr.le).trans (by linarith)
    nlinarith
  have h₂ := h₁.trans (single_le_sum (s:=s) (f:=fun j => (b*f j-1)^2)
    (fun _ _ => sq_nonneg _) hi)
  have he (j : ℕ) : (b*f j-1)^2 = b^2*f j^2 - 2*b*f j + 1 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at h₂
  have h₃ : b^2 = s.card := Real.sq_sqrt hp.le
  apply (mul_le_mul_iff_right₀ (show 0 < b from hr)).mp
  change _ ≤ b * (999/1000*b)
  linarith [mul_le_mul_of_nonneg_left hf (sq_nonneg b)]

lemma mask_small {z : ℂ} (hz : ‖z‖ = 1) (hf : 4/5 ≤ ‖z-1‖) : ‖mask z‖ ≤ 1/4 := by
  have h : ‖mask z‖ * ‖z-1‖ ≤ 2/10 := by
    rw [← norm_mul,mask,div_mul_eq_mul_div,geom_sum_mul,norm_div]
    have h₁ := norm_sub_le (z^10) 1
    rw [norm_pow,hz,norm_one,one_pow] at h₁
    norm_num
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hf (norm_nonneg (mask z))]

lemma lift_bound {k g : ℕ} (hg : 0 < g) (hd : g ∣ 10^(k+1)) (hs : g < 10^(k+1))
    (a b : ℕ) {z : ℂ} (hz : ‖z‖=1) :
    ∑ i ∈ lifts (10^k) g a b, ‖mask (z*W 10 i)‖ ≤
      999/1000 * √(10*((g.gcd (10^k)):ℝ)/g) := by
  let s := lifts (10^k) g a b
  have hs' : s ⊆ range 10 := filter_subset _ _
  have h₁ : (s.card:ℝ) ≤ 10*((g.gcd (10^k)):ℝ)/g :=
    (le_div_iff₀ (by positivity)).mpr (lift_card hg (by rwa [← pow_succ']) a b)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) (by norm_num))
  rcases s.eq_empty_or_nonempty with he|hn
  · change ∑ i ∈ s, _ ≤ _
    simp [he]
  have h₂ := (sum_le_sum_of_subset_of_nonneg hs' (f:=fun i => ‖mask (z*W 10 i)‖^2)
    (fun _ _ _ => sq_nonneg _)).trans (mask_parseval hz).le
  obtain ⟨t,ht,ht'⟩ := allowed_shift hd hs
  obtain ⟨i,hi,hf⟩ := far_lift (by rwa [← pow_succ']) ht ht' hn hz
  exact deficit ((card_le_card hs').trans (card_range _).le) h₂
    ⟨i,hi,mask_small (by simp [hz,W_norm (by decide : 0<10)]) hf⟩

def fibre (y : ℂ) (k g a : ℕ) :=
  ∑ h ∈ range (10^k) with h%g=a%g, ‖F y k h‖

lemma fibre_nonneg (y : ℂ) (k g a : ℕ) : 0 ≤ fibre y k g a := by
  unfold fibre; exact sum_nonneg (fun _ _ => norm_nonneg _)

lemma fibre_full {y : ℂ} (hy : ‖y‖=1) (k a : ℕ) :
    fibre y k (10^k) a ≤ decay y ^ (k-1) := by
  have hq : 0 < 10^k := by positivity
  have hh : (range (10^k)).filter (fun h => h%10^k=a%10^k) = {a%10^k} := by
    ext i
    rw [mem_filter,mem_range,mem_singleton]
    refine ⟨fun h => (Nat.mod_eq_of_lt h.1).symm.trans h.2,?_⟩
    rintro rfl
    exact ⟨Nat.mod_lt _ hq, Nat.mod_mod _ _⟩
  rw [fibre,hh,sum_singleton,F]
  exact pol_bound hy _ (W_norm hq _)

lemma fibre_step {y : ℂ} (hy : ‖y‖=1) {k g : ℕ}
    (hg : 0 < g) (hd : g ∣ 10^(k+1)) (hs : g < 10^(k+1)) (a : ℕ) :
    fibre y (k+1) g a ≤ (999/1000 * √(10*((g.gcd (10^k)):ℝ)/g)) *
      fibre y k (g.gcd (10^k)) a := by
  unfold fibre
  rw [sum_filter,sum_filter,pow_succ,blocks,sum_comm,mul_sum]
  apply sum_le_sum
  intro b _
  let z := y * W (10^(k+1)) b
  have hz : ‖z‖ = 1 := by simp [z,hy,W_norm (show 0 < 10^(k+1) by positivity)]
  have he : (∑ i ∈ range 10, if (b+i*10^k)%g=a%g then ‖F y (k+1) (b+i*10^k)‖ else 0) =
      (∑ i ∈ lifts (10^k) g a b, ‖mask (z*W 10 i)‖)*‖F y k b‖ := by
    rw [← sum_filter,sum_mul]
    exact sum_congr rfl (fun i _ => by rw [F_lift,norm_mul])
  rw [he]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (lift_bound hg hd hs a b hz) (norm_nonneg _)
  · rw [lift_empty h,sum_empty,zero_mul,mul_zero]

theorem fibre_sq {y : ℂ} (hy : ‖y‖ = 1) {k g : ℕ} (hd : g ∣ 10^k) (a : ℕ) :
    fibre y k g a ^ 2 ≤ (10:ℝ)^k / g * decay y ^ (k-1) := by
  have hp : 0 < 10^k := by positivity
  have hg := Nat.pos_of_dvd_of_pos hd hp
  have hr := decay_pos hy
  induction k generalizing g with
  | zero =>
    have h : g=1 := Nat.eq_one_of_dvd_one hd
    rw [h]
    simpa using pow_le_pow_left₀ (fibre_nonneg y 0 1 a) (fibre_full hy 0 a) 2
  | succ k ih =>
    rcases (Nat.le_of_dvd hp hd).eq_or_lt with he|hs
    · subst g
      rw [Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity),one_mul]
      refine (pow_le_pow_left₀ (fibre_nonneg _ _ _ _) (fibre_full hy _ _) 2).trans ?_
      exact pow_le_of_le_one (by positivity) (pow_le_one₀ hr.le (decay_ub _)) (by decide)
    let d := g.gcd (10^k)
    have hdp : 0 < d := Nat.gcd_pos_of_pos_left _ hg
    have hi := ih (g:=d) (Nat.gcd_dvd_right _ _) (by positivity) hdp
    refine (pow_le_pow_left₀ (fibre_nonneg _ _ _ _) (fibre_step hy hg hd hs a) 2).trans ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    change ((999/1000:ℝ)^2 * (10*(d:ℝ)/g)) * _ ≤ _
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    have hc : (999/1000:ℝ)^2 ≤ decay y ^ 2 := pow_le_pow_left₀ (by norm_num) (decay_lb hy) _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)).trans ?_
    rw [show decay y ^ 2 * (10*(d:ℝ)/g) * (10^k / d * decay y ^ (k-1)) =
      10^(k+1) / (g:ℝ) * decay y ^ (2+(k-1)) by rw [pow_add];field_simp;ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le (decay_ub _) (by omega))
      (by positivity)
end
end MoranCount.Minor
end

-- A001101/MinorKernel.lean
section
open Finset Real
namespace MoranCount.Minor
open Harmonic
noncomputable section

def K (Q t : ℕ) := 1 / ((t%Q:ℕ)+1:ℝ) + 1 / ((Q:ℝ) - (t%Q:ℕ))
def L (q : ℕ) := 1 + Real.log q

lemma L_pos (q : ℕ) : 0 < L q := by unfold L; linarith [Real.log_natCast_nonneg q]
lemma L_mono : Monotone L := fun _ _ h => add_le_add le_rfl (Salt.MR.log_nat_mono h)
lemma K_pos {Q : ℕ} (hq : 0 < Q) (t : ℕ) : 0 ≤ K Q t := by
  have h : ((t%Q:ℕ):ℝ) < Q := by exact_mod_cast Nat.mod_lt t hq
  unfold K
  exact add_nonneg (by positivity) (by have := sub_pos.mpr h;positivity)
lemma K_zero {Q : ℕ} (hq : 0 < Q) : K Q 0 ≤ 2 := by
  have h : (1:ℝ) ≤ Q := by exact_mod_cast hq
  simp only [K,Nat.zero_mod,Nat.cast_zero,zero_add,div_one,sub_zero]
  linarith [one_div_le_one_div_of_le zero_lt_one h]

lemma reciprocal {a : ℝ} (ha : 0 < a) {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    ∑ i ∈ range n, 1 / (a+(i:ℝ)*p) ≤ 1/a + L n / p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ',Nat.cast_zero,zero_mul,add_zero,add_comm]
  apply add_le_add le_rfl
  refine le_trans (b:=∑ i ∈ range m, (1/(i+1:ℝ))/p) (sum_le_sum ?_) ?_
  · intro i _
    rw [div_div,Nat.cast_succ]
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left ha.le)
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right ((harmonic_sum m).trans (L_mono (Nat.le_succ _))) (by positivity)

lemma K_class {g Q : ℕ} (hq : 0 < Q) (hd : g ∣ Q) (b : ℕ) :
    ∑ j ∈ range Q with j%g=b%g, K Q j ≤ K g b + 2 * L Q / g := by
  have hg := Nat.pos_of_dvd_of_pos hd hq
  obtain ⟨n,rfl⟩ := hd
  have hn := Nat.pos_of_mul_pos_left hq
  have hr := Nat.mod_lt b hg
  have hr' : ((b%g:ℕ):ℝ) < g := by exact_mod_cast hr
  rw [sum_filter,blocks]
  have he (i : ℕ) (hi : i ∈ range n) :
    (∑ j ∈ range g, if (j+i*g)%g=b%g then K (g*n) (j+i*g) else 0) =
      1 / (((b%g:ℕ):ℝ)+1+(i:ℝ)*g) +
        1 / ((g:ℝ)-(b%g:ℕ) + ((n-1-i:ℕ):ℝ)*g) := by
    have hi' := mem_range.mp hi
    have hlt : b%g+i*g < g*n := by
      rw [Nat.mul_comm g n]
      exact (Nat.add_lt_add_right hr _).trans_le (by
        rw [Nat.add_comm,← Nat.succ_mul];exact Nat.mul_le_mul_right _ hi')
    rw [sum_eq_single (b%g)]
    · rw [Nat.add_mul_mod_self_right,Nat.mod_mod,if_pos rfl,K,Nat.mod_eq_of_lt hlt,
        Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      ring
    · intro j hj hne
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hj),if_neg hne]
    · exact fun h => (h (mem_range.mpr hr)).elim
  rw [sum_congr rfl he, sum_add_distrib, sum_range_reflect (fun i =>
    1/((g:ℝ)-(b%g:ℕ) + (i:ℝ)*g)) n]
  refine (add_le_add (reciprocal (by positivity) hg hn) (reciprocal (sub_pos.mpr hr') hg hn)).trans ?_
  have h := div_le_div_of_nonneg_right (L_mono (Nat.le_mul_of_pos_left n hg))
    (Nat.cast_nonneg (α:=ℝ) g)
  unfold K
  rw [mul_div_assoc 2]
  linarith

lemma K_points {Q : ℕ} (hq : 0 < Q) (a b t : ℕ) :
    ((range Q).filter (fun i => (b+a*i)%Q=t)).card ≤ a.gcd Q := by
  let g := a.gcd Q
  let r := Q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) hg
  have hr' : g*r=Q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine le_trans (card_le_card_of_injOn (t:=range g) (fun i => i/r) ?_ ?_) (card_range g).le
  · intro i hi
    rw [SetLike.mem_coe,mem_range,Nat.div_lt_iff_lt_mul hr,hr']
    exact mem_range.mp (mem_filter.mp hi).1
  · intro i hi j hj he
    have h : b+a*i ≡ b+a*j [MOD Q] := ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have hm := (Nat.ModEq.add_left_cancel' _ h).cancel_left_div_gcd hq
    rw [Nat.gcd_comm Q a] at hm
    have hh := Nat.mod_add_div i r
    rw [show i%r=j%r from hm,show i/r=j/r from he,Nat.mod_add_div] at hh
    exact hh.symm

theorem K_affine {Q : ℕ} (hq : 0 < Q) (a b : ℕ) :
    ∑ i ∈ range Q, K Q (b+a*i) ≤ (a.gcd Q:ℝ) * K (a.gcd Q) b + 2*L Q := by
  let g := a.gcd Q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have hd : g ∣ Q := Nat.gcd_dvd_right _ _
  let s := (range Q).filter (fun t => t%g=b%g)
  have he (i : ℕ) (_ : i ∈ range Q) : (b+a*i)%Q ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_⟩
    rw [Nat.mod_mod_of_dvd _ hd,Nat.add_mod,Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a Q) i),add_zero,Nat.mod_mod]
  have hu := sum_fiberwise_of_maps_to' he (K Q)
  simp only [sum_const,nsmul_eq_mul,show ∀ t, K Q (t%Q) = K Q t by intro t;simp [K]] at hu
  rw [← hu]
  refine (sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right
    (show (_:ℝ) ≤ (g:ℝ) by exact_mod_cast K_points hq a b t) (K_pos hq t))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (K_class hq hd b) (Nat.cast_nonneg _)).trans ?_
  change (g:ℝ) * (K g b + 2*L Q / g) ≤ g * K g b + 2*L Q
  rw [mul_add,mul_div_cancel₀ _ (show (g:ℝ) ≠ 0 by positivity)]
end
end MoranCount.Minor
end

-- A001101/MinorWeighted.lean
section
open Finset Real
namespace MoranCount.Minor
noncomputable section

lemma divisor_count (k : ℕ) : ((10^k:ℕ).divisors.card:ℝ) = ((k:ℝ)+1)^2 := by
  have hh := Nat.Coprime.card_divisors_mul
    ((show Nat.Coprime 2 5 by decide).pow k k)
  rw [← mul_pow,Nat.divisors_prime_pow (by decide : Nat.Prime 2),Nat.divisors_prime_pow (by decide : Nat.Prime 5),
    card_map,card_map,card_range] at hh
  have he : (10^k:ℕ).divisors.card = (k+1)*(k+1) := hh
  rw [he,sq]
  push_cast
  rfl

def slope (Q h b : ℕ) := h + (Q-b)
def peak (r g h b : ℕ) := if b%g=h%g then g * K g (h*r) else 0

lemma peak_nn {g : ℕ} (hg : 0 < g) (r h b : ℕ) : 0 ≤ peak r g h b := by
  unfold peak
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (K_pos hg _)
  · exact le_rfl

lemma K_majorant {Q b : ℕ} (hb : b ∈ range Q) (h r : ℕ) :
    ∑ i ∈ range Q, K Q (h*r+slope Q h b*i) ≤
      (∑ g ∈ Q.divisors, peak r g h b) + 2*L Q := by
  have h₁ := mem_range.mp hb
  have hq : 0 < Q := by omega
  let g := (slope Q h b).gcd Q
  have hd : g ∣ Q := Nat.gcd_dvd_right _ _
  have hm : b%g=h%g := by
    have he : b+slope Q h b = h+Q := by unfold slope;omega
    have ha := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left (slope Q h b) Q)
    have hh := congrArg (fun n => n%g) he
    change (b+slope Q h b)%g=(h+Q)%g at hh
    rw [Nat.add_mod b, Nat.add_mod h Q,Nat.mod_eq_zero_of_dvd hd,
      show slope Q h b%g=0 from ha,add_zero,add_zero,Nat.mod_mod,Nat.mod_mod] at hh
    exact hh
  refine (K_affine hq _ _).trans (add_le_add ?_ le_rfl)
  have hh := single_le_sum (s:=Q.divisors) (f:=fun e => peak r e h b)
    (fun e he => peak_nn (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hq) _ _ _)
    (Nat.mem_divisors.mpr ⟨hd,hq.ne'⟩)
  rwa [peak,if_pos hm] at hh

lemma peak_identity {g : ℕ} (hg : 0 < g) (k r : ℕ) (y : ℂ) :
    (∑ h ∈ range (10^k), ∑ b ∈ range (10^k), ‖F y k h‖ * ‖F y k b‖ * peak r g h b) =
      ∑ t ∈ range g, fibre y k g t ^ 2 * ((g:ℝ) * K g (t*r)) := by
  have hm : ∀ h ∈ range (10^k), h%g ∈ range g :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hg)
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro t ht
  rw [sq,fibre,Nat.mod_eq_of_lt (mem_range.mp ht),sum_mul,sum_mul]
  refine sum_congr rfl (fun h hh => ?_)
  rw [mul_sum,sum_mul]
  have he := (mem_filter.mp hh).2
  have hk : K g (h*r) = K g (t*r) := by
    unfold K
    rw [Nat.mul_mod h r,he,Nat.mul_mod t r,Nat.mod_eq_of_lt (mem_range.mp ht)]
  rw [sum_filter]
  apply sum_congr rfl
  intro b _
  rw [peak,he,hk]
  split <;> simp

lemma peak_bound {y : ℂ} (hy : ‖y‖ = 1) {k g r : ℕ} (hd : g ∣ 10^k) (hr : 0 < r) :
    (∑ h ∈ range (10^k), ∑ b ∈ range (10^k), ‖F y k h‖ * ‖F y k b‖ * peak r g h b) ≤
      (10:ℝ)^k * decay y ^ (k-1) * (2*r+2*L (10^k)) := by
  have hg := Nat.pos_of_dvd_of_pos hd (by positivity)
  have hgp : (0:ℝ) < g := by exact_mod_cast hg
  have hh := decay_pos hy
  have hn : (∑ t ∈ range g, K g (t*r)) ≤ 2*r+2*L (10^k) := by
    have hk := K_affine hg r 0
    simp only [zero_add,mul_comm r] at hk
    refine hk.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left
      (L_mono (Nat.le_of_dvd (by positivity) hd)) (by norm_num)))
    rw [mul_comm (2:ℝ)]
    have h₁ := Nat.gcd_pos_of_pos_right r hg
    exact mul_le_mul (by exact_mod_cast Nat.le_of_dvd hr (Nat.gcd_dvd_left r g))
      (K_zero h₁) (K_pos h₁ _) (by positivity)
  rw [peak_identity hg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  exact (mul_le_mul_of_nonneg_right (fibre_sq hy hd t)
    (mul_nonneg hgp.le (K_pos hg _))).trans (le_of_eq (by field_simp))

def weight (k r : ℕ) := ((k:ℝ)+1)^2 * (2*r+2*L (10^k)) + 2*L (10^k)

theorem kernel_bound {y : ℂ} (hy : ‖y‖ = 1) (k : ℕ) {r : ℕ} (hr : 0 < r) :
    (∑ h ∈ range (10^k), ∑ b ∈ range (10^k), ‖F y k h‖ * ‖F y k b‖ *
      ∑ i ∈ range (10^k), K (10^k) (h*r+slope (10^k) h b*i)) ≤
      (10:ℝ)^k * decay y ^ (k-1) * weight k r := by
  let Q := 10^k
  let T := (10:ℝ)^k * decay y ^ (k-1)
  have h₀ : fibre y k 1 0 = ∑ h ∈ range Q, ‖F y k h‖ := by simp [fibre,Q,Nat.mod_one]
  have h₁ : (∑ h ∈ range Q, ‖F y k h‖)^2 ≤ T := by
    rw [← h₀]
    simpa only [Nat.cast_one,div_one] using fibre_sq hy (one_dvd (10^k)) 0
  refine (sum_le_sum (fun h _ => sum_le_sum (fun b hb =>
    mul_le_mul_of_nonneg_left (K_majorant hb h r) (by positivity)))).trans ?_
  simp only [mul_add,sum_add_distrib]
  rw [weight,mul_add]
  refine add_le_add ?_ ?_
  · simp only [mul_sum]
    conv_lhs => arg 2; ext h; rw [sum_comm]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ (fun g hg =>
      peak_bound hy (Nat.mem_divisors.mp hg).1 hr)).trans ?_
    rw [nsmul_eq_mul,divisor_count]
    exact le_of_eq (by ring)
  · have hl := L_pos Q
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2*L Q))
    exact le_of_eq (by simp only [sq,mul_sum,sum_mul,Q];rw [sum_comm])
end
end MoranCount.Minor
end

-- A001101/MinorCorrelation.lean
section
open Finset Real
open scoped ComplexConjugate
namespace MoranCount.Minor
open Harmonic
noncomputable section

lemma geom {q M : ℕ} (hq : 0 < q) (hm : M ≤ q) (t : ℕ) :
    ‖∑ m ∈ range M, wave q t m‖ ≤ q * K q t := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hs : ((t%q:ℕ):ℝ) < q := by exact_mod_cast Nat.mod_lt t hq
  by_cases h : t%q=0
  · refine ((norm_sum_le _ _).trans ?_)
    simp only [wave_norm hq,sum_const,card_range,nsmul_eq_mul,mul_one]
    have h₁ : 1 ≤ K q t := by
      simp only [K,h,Nat.cast_zero,zero_add,div_one,sub_zero]
      exact le_add_of_nonneg_right (by positivity)
    exact (show (M:ℝ) ≤ q by exact_mod_cast hm).trans (le_mul_of_one_le_right hp.le h₁)
  have h₀ : (1:ℝ) ≤ (t%q:ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hc := chord (Nat.mod_lt t hq)
  have he : ‖(ζ q)⁻¹ ^ (t%q) - 1‖ = ‖ζ q ^ t -1‖ := by
    change ‖W q (t%q) - 1‖ = _
    have hu := conj_W hq t 1
    rw [pow_one,wave,pow_one] at hu
    rw [W_mod hq,← hu,← Complex.norm_conj (W q t - 1),map_sub,map_one]
  rw [he] at hc
  let S := ‖∑ m ∈ range M, wave q t m‖
  have hd : S * ‖ζ q ^ t -1‖ ≤ 2 := by
    unfold S wave
    rw [← norm_mul,geom_sum_mul]
    exact (norm_sub_le _ _).trans (by simp [norm_pow,ζ_norm hq];norm_num)
  have hS : 0 ≤ S := norm_nonneg _
  have hh := (mul_le_mul_of_nonneg_left hc hS).trans hd
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp] at hh
  change S ≤ _
  rw [K,mul_add,← mul_div_assoc,← mul_div_assoc,mul_one]
  have hx := sub_pos.mpr hs
  rcases le_total ((t%q:ℕ):ℝ) ((q:ℝ)-(t%q:ℕ)) with hl|hl
  · rw [min_eq_left hl] at hh
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [min_eq_right hl] at hh
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ hx]
    nlinarith

lemma periodic_sum {q : ℕ} (hq : 0 < q) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    (∑ n ∈ range N, f (n%q)) ≤ ((N:ℝ)/q+1)*∑ i ∈ range q, f i := by
  have hle : N ≤ q*(N/q+1) := by
    rw [mul_add,mul_one]; have := Nat.mod_lt N hq;have := Nat.div_add_mod N q;omega
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun _ _ _ => hf _)).trans ?_
  rw [blocks]
  have he (j : ℕ) : (∑ i ∈ range q, f ((i+j*q)%q)) = ∑ i ∈ range q, f i := by
    exact sum_congr rfl (fun i hi => by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hi)])
  simp only [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun i _ => hf i))
  exact add_le_add (by rw [le_div_iff₀ (by positivity)];exact_mod_cast Nat.div_mul_le_self N q) le_rfl

lemma wave_pair {q b : ℕ} (hb : b ∈ range q) (h n m r : ℕ) :
    wave q h (m*(n+r)) * conj (wave q b (m*n)) =
      wave q (h*r+slope q h b*n) m := by
  have hq : 0 < q := by have := mem_range.mp hb; omega
  have hw : conj (wave q b (m*n)) = wave q (q-b) (m*n) := by
    have hz : W q b = ζ q ^ (q-b) := by
      rw [W,inv_pow]
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hb).le,(primitive hq).pow_eq_one]
    rw [← conj_W hq b,starRingEnd_self_apply,hz,wave]
  rw [hw,wave,wave,wave,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  unfold slope
  congr 1
  ring

def tr (y : ℂ) (k x : ℕ) := y ^ S (x%10^k)
def corr (y : ℂ) (k r n M : ℕ) :=
  ∑ m ∈ range M, tr y k (m*(n+r)) * conj (tr y k (m*n))
def majorant (y : ℂ) (k r i : ℕ) :=
  ∑ h ∈ range (10^k), ∑ b ∈ range (10^k), ‖F y k h‖ * ‖F y k b‖ *
    K (10^k) (h*r+slope (10^k) h b*i)

lemma corr_bound (y : ℂ) (k r n : ℕ) {M : ℕ} (hm : M ≤ 10^k) :
    ‖corr y k r n M‖ ≤ (10:ℝ)^k * majorant y k r n := by
  let Q := 10^k
  have hq : 0 < Q := by positivity
  have he : corr y k r n M = ∑ h ∈ range Q, ∑ b ∈ range Q,
      (F y k h * conj (F y k b)) * ∑ m ∈ range M, wave Q (h*r+slope Q h b*n) m := by
    unfold corr tr
    simp only [← inverse,map_sum,map_mul,sum_mul,mul_sum,Q]
    conv_lhs => arg 2; ext m; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [sum_comm]
    refine sum_congr rfl (fun b hb => sum_congr rfl (fun m _ => ?_))
    rw [← wave_pair hb]
    ring
  rw [he,majorant,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro h _
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro b _
  rw [norm_mul,norm_mul,Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_left (geom hq hm _) (by positivity)).trans ?_
  exact le_of_eq (by unfold Q;push_cast;ring)

lemma corr_mod (y : ℂ) (k r n M : ℕ) : corr y k r n M = corr y k r (n%10^k) M := by
  apply sum_congr rfl
  intro m _
  unfold tr
  rw [Nat.mul_mod m (n+r),Nat.add_mod n r,Nat.mul_mod m n]
  simp only [Nat.mul_mod m (n%10^k+r),Nat.add_mod (n%10^k) r,Nat.mod_mod,
    Nat.mul_mod m (n%10^k)]

theorem corr_sum {y : ℂ} (hy : ‖y‖ = 1) (k N : ℕ) {r : ℕ} (hr : 0 < r)
    (M : ℕ → ℕ) (hm : ∀ n, M n ≤ 10^k) :
    ∑ n ∈ range N, ‖corr y k r n (M n)‖ ≤
      (N+10^k:ℝ)*((10:ℝ)^k * decay y^(k-1) * weight k r) := by
  have hq : 0 < 10^k := by positivity
  have hh (i : ℕ) : 0 ≤ majorant y k r i :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => mul_nonneg (by positivity) (K_pos hq _)))
  have ha (n : ℕ) (_ : n ∈ range N) :
      ‖corr y k r n (M n)‖ ≤ (10:ℝ)^k * majorant y k r (n%10^k) := by
    rw [corr_mod]; exact corr_bound _ _ _ _ (hm n)
  refine (sum_le_sum ha).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (periodic_sum hq _ hh N) (by positivity)).trans ?_
  rw [← mul_assoc,Nat.cast_pow,Nat.cast_ofNat,show (10:ℝ)^k*(N/10^k+1) = N+10^k by
    rw [mul_add,mul_div_cancel₀ _ (by positivity),mul_one]]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold majorant
  rw [sum_comm]
  conv_lhs => arg 2;ext h;rw [sum_comm]
  simp only [← mul_sum]
  exact kernel_bound hy k hr
end
end MoranCount.Minor
end

-- A001101/MinorCarry.lean
section
open Real Finset
open scoped ComplexConjugate
namespace MoranCount.Minor
noncomputable section

lemma append_sum {k a : ℕ} (ha : a < 10^k) (b : ℕ) :
    S (a+10^k*b) = S a + S b := by
  induction k generalizing a with
  | zero =>
    have h : a=0 := by simpa using ha
    simp [h,S]
  | succ k ih =>
    rw [pow_succ'] at ha ⊢
    have h := ih (Nat.div_lt_of_lt_mul ha)
    have he : S a = a%10 + S (a/10) := by
      simpa only [Nat.mod_add_div] using decimal_add (Nat.mod_lt a (by decide : 0 < 10)) (a/10)
    rw [show a + 10*10^k*b = a%10 + 10*(a/10+10^k*b) by
      rw [mul_add,← add_assoc,Nat.mod_add_div,mul_assoc]]
    rw [decimal_add (Nat.mod_lt _ (by decide)),h,he,add_assoc]

lemma split_sum (k x : ℕ) : S x = S (x%10^k) + S (x/10^k) := by
  simpa only [Nat.mod_add_div] using
    append_sum (k:=k) (Nat.mod_lt x (show 0 < 10^k by positivity)) (x/10^k)

lemma carry_point {y : ℂ} (hy : ‖y‖=1) (k : ℕ) {x z : ℕ} (hx : x ≤ z) :
    ‖y^S z * conj (y^S x) - tr y k z * conj (tr y k x)‖ ≤
      2 * (((z/10^k:ℕ):ℝ) - (x/10^k:ℕ)) := by
  rcases (show x/10^k ≤ z/10^k from Nat.div_le_div_right hx).eq_or_lt with h|h
  · rw [split_sum k z,split_sum k x,h,pow_add,pow_add,map_mul]
    have he := Complex.mul_conj (y^S (z/10^k))
    rw [Complex.normSq_eq_norm_sq,norm_pow,hy,one_pow,one_pow,Complex.ofReal_one] at he
    rw [mul_mul_mul_comm,he,mul_one,tr,tr,sub_self,norm_zero,sub_self,mul_zero]
  · refine (norm_sub_le _ _).trans ?_
    simp only [tr,norm_mul,Complex.norm_conj,norm_pow,hy,one_pow,mul_one]
    have h₁ : ((x/10^k:ℕ):ℝ) + 1 ≤ (z/10^k:ℕ) := by exact_mod_cast h
    linarith

def raw (y : ℂ) (r n M : ℕ) :=
  ∑ m ∈ range M, y^S (m*(n+r)) * conj (y^S (m*n))

lemma telescoping (f : ℕ → ℝ) (hf : Monotone f) (hn : ∀ n, 0 ≤ f n) (N r : ℕ) :
    ∑ n ∈ range N, (f (n+r) - f n) ≤ r * f (N+r) := by
  have hh : (∑ n ∈ range r, f n) + ∑ n ∈ range N, f (n+r) =
      (∑ n ∈ range N, f n) + ∑ n ∈ range r, f (N+n) := by
    rw [← sum_range_add f N r,add_comm N r,sum_range_add]
    simp only [add_comm r]
  have h := sum_le_card_nsmul (range r) (fun n => f (N+n)) (f (N+r))
    (fun n hn => hf (Nat.add_le_add_left (mem_range.mp hn).le N))
  rw [nsmul_eq_mul,card_range] at h
  rw [sum_sub_distrib]
  linarith [sum_nonneg (s:=range r) (fun n _ => hn n)]

lemma carries {y : ℂ} (hy : ‖y‖=1) (k N M r : ℕ) (B : ℕ → ℕ) (hb : ∀ n, B n ≤ M) :
    ∑ n ∈ range N, ‖raw y r n (B n) - corr y k r n (B n)‖ ≤
      M * (2*(r * ((M:ℝ)*(N+r)/10^k))) := by
  let f := fun m n : ℕ => ((m*n/10^k:ℕ):ℝ)
  have hf (m : ℕ) : Monotone (f m) :=
    fun _ _ h => by unfold f; exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left m h)
  have hh (n : ℕ) (_ : n ∈ range N) :
      ‖raw y r n (B n)-corr y k r n (B n)‖ ≤
        ∑ m ∈ range M, 2*(f m (n+r) - f m n) := by
    rw [raw,corr,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun m _ => carry_point hy k
      (Nat.mul_le_mul_left m (Nat.le_add_right n r)))).trans ?_)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (hb n)) (fun m _ _ =>
      mul_nonneg (by norm_num) (sub_nonneg.mpr (hf m (Nat.le_add_right _ _))))
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (2*((r:ℝ) * ((M:ℝ)*(N+r)/10^k))) ?_).trans
    (by rw [nsmul_eq_mul,card_range])
  intro m hm
  rw [← mul_sum]
  have h : f m (N+r) ≤ (M:ℝ)*(N+r)/10^k := by
    rw [le_div_iff₀ (by positivity)]
    unfold f
    exact_mod_cast (Nat.div_mul_le_self _ _).trans
      (Nat.mul_le_mul_right (N+r) (mem_range.mp hm).le)
  exact mul_le_mul_of_nonneg_left ((telescoping (f m) (hf m) (fun _ => Nat.cast_nonneg _) N r).trans
    (mul_le_mul_of_nonneg_left h (by positivity))) (by norm_num)

theorem raw_bound {y : ℂ} (hy : ‖y‖=1) {k r M : ℕ} (hm : M ≤ 10^k) (N : ℕ)
    (hr : 0 < r) (B : ℕ → ℕ) (hb : ∀ n, B n ≤ M) :
    ∑ n ∈ range N, ‖raw y r n (B n)‖ ≤
      M * (2*(r*((M:ℝ)*(N+r)/10^k))) +
      (N+10^k:ℝ)*((10:ℝ)^k * decay y^(k-1) * weight k r) := by
  refine (sum_le_sum (fun n _ => norm_le_norm_sub_add _ (corr y k r n (B n)))).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (carries hy k N M r B hb) (corr_sum hy k N hr B (fun n => (hb n).trans hm))
end
end MoranCount.Minor
end

-- A001101/MinorShift.lean
section
open Finset Real
open scoped ComplexConjugate
namespace MoranCount.Minor
noncomputable section

def shift (f : ℕ → ℕ → ℂ) (m n s : ℕ) := if s ≤ n then f m (n-s) else 0

lemma shift_sum {N R : ℕ} (f : ℕ → ℕ → ℂ) (hf : ∀ m n, N ≤ n → f m n = 0) (m : ℕ) :
    ∑ n ∈ range (N+R), ∑ s ∈ range R, shift f m n s =
      (R:ℂ) * ∑ n ∈ range N, f m n := by
  rw [sum_comm]
  have h (s : ℕ) (hs : s ∈ range R) :
      ∑ n ∈ range (N+R), shift f m n s = ∑ n ∈ range N, f m n := by
    have h₀ := mem_range.mp hs
    have h₁ : s+(N+R-s)=N+R := by omega
    conv_lhs => rw [← h₁,sum_range_add]
    rw [sum_eq_zero (s:=range s) (f:=fun n => shift f m n s)
      (fun n hn => if_neg (not_le.mpr (mem_range.mp hn))),zero_add]
    simp only [shift,Nat.le_add_right,if_true,Nat.add_sub_cancel_left]
    exact (sum_subset (range_mono (by omega : N ≤ N+R-s))
      (fun n _ hn => hf m n (not_lt.mp (mt mem_range.mpr hn)))).symm
  rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul]

def pair (M U : ℕ) (f : ℕ → ℕ → ℂ) (r : ℕ) :=
  ∑ n ∈ range U, ‖∑ m ∈ range M, f m (n+r) * conj (f m n)‖

def shiftedPair (M U : ℕ) (f : ℕ → ℕ → ℂ) (s t : ℕ) :=
  ∑ n ∈ range U, ‖∑ m ∈ range M, shift f m n s * conj (shift f m n t)‖

lemma pair_symm (M U : ℕ) (f : ℕ → ℕ → ℂ) (s t : ℕ) :
    shiftedPair M U f s t = shiftedPair M U f t s := by
  refine sum_congr rfl (fun n _ => ?_)
  conv_lhs => rw [← Complex.norm_conj]
  simp only [map_sum,map_mul,starRingEnd_self_apply]
  exact congrArg norm (sum_congr rfl (fun _ _ => mul_comm _ _))

lemma pair_ble {M U s t : ℕ} (f : ℕ → ℕ → ℂ) (hs : s ≤ t) (ht : t ≤ U) :
    shiftedPair M U f s t ≤ pair M U f (t-s) := by
  rw [shiftedPair]
  conv_lhs => rw [← Nat.add_sub_of_le ht,sum_range_add]
  have hz (n : ℕ) (hn : n ∈ range t) :
      ‖∑ m ∈ range M, shift f m n s * conj (shift f m n t)‖ = 0 := by
    simp [shift,not_le.mpr (mem_range.mp hn)]
  rw [sum_eq_zero hz,zero_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le U t))
    (f:=fun n => ‖∑ m ∈ range M, f m (n+(t-s))*conj (f m n)‖) (fun _ _ _ => norm_nonneg _))
  apply sum_le_sum
  intro n _
  simp only [shift,if_pos (hs.trans (Nat.le_add_right t n)),if_pos (Nat.le_add_right t n),
    Nat.add_sub_cancel_left,show t+n-s=n+(t-s) by omega,le_refl]

lemma shift_energy (M U R : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ m ∈ range M, ∑ n ∈ range U, ‖∑ s ∈ range R, shift f m n s‖ ^ 2 ≤
      ∑ s ∈ range R, ∑ t ∈ range R, shiftedPair M U f s t := by
  rw [sum_comm]
  unfold shiftedPair
  conv_rhs =>
    arg 2;ext s; rw [sum_comm]
  rw [sum_comm (s:=range R) (t:=range U)]
  apply sum_le_sum
  intro n _
  let z := fun m s => shift f m n s
  have he (m : ℕ) : ‖∑ s ∈ range R, z m s‖^2 =
      ∑ s ∈ range R, ∑ t ∈ range R, (z m s * conj (z m t)).re := by
    rw [← Complex.normSq_eq_norm_sq]
    have h := congrArg Complex.re (Complex.mul_conj (∑ s ∈ range R,z m s))
    rw [Complex.ofReal_re] at h
    conv_rhs => rw [sum_comm]
    simpa only [map_sum,sum_mul,mul_sum,Complex.re_sum] using h.symm
  simp_rw [show ∀ m, ‖∑ s ∈ range R, shift f m n s‖^2 = _ from he]
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  rw [sum_comm]
  exact sum_le_sum (fun t _ => by rw [← Complex.re_sum]; exact Complex.re_le_norm _)

lemma cs (N : ℕ) (f : ℕ → ℂ) : ‖∑ n ∈ range N, f n‖^2 ≤ N * ∑ n ∈ range N, ‖f n‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [card_range] using (sq_sum_le_card_mul_sum_sq (s:=range N) (f:=fun n => ‖f n‖))

lemma shifted_cs {M N R : ℕ} (A : ℕ → ℂ) (f : ℕ → ℕ → ℂ) {T : ℝ}
    (ha : ∀ m ∈ range M, ‖A m‖ ≤ T) (hf : ∀ m n, N ≤ n → f m n = 0) :
    ((R:ℝ) * ‖∑ m ∈ range M, A m * ∑ n ∈ range N, f m n‖)^2 ≤
      M * (T^2 * (((N+R:ℕ):ℝ) * (∑ s ∈ range R, ∑ t ∈ range R, shiftedPair M (N+R) f s t))) := by
  have he : (R:ℂ) * (∑ m ∈ range M, A m * ∑ n ∈ range N, f m n) =
      ∑ m ∈ range M, A m * ∑ n ∈ range (N+R), ∑ s ∈ range R, shift f m n s := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ => by rw [shift_sum f hf,mul_left_comm]
  rw [← Complex.norm_natCast R,← norm_mul,he]
  refine (cs _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (shift_energy M (N+R) R f) (Nat.cast_nonneg _)) (sq_nonneg T))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro m hm
  rw [norm_mul,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ha m hm) _) (cs _ _) (by positivity)
    (sq_nonneg _)

theorem differencing {M N R : ℕ} (A : ℕ → ℂ) (f : ℕ → ℕ → ℂ) {T E D : ℝ}
    (ha : ∀ m ∈ range M, ‖A m‖ ≤ T) (hf : ∀ m n, N ≤ n → f m n = 0)
    (h₀ : pair M (N+R) f 0 ≤ D) (hE : 0 ≤ E)
    (hr : ∀ r, 0 < r → r ≤ R → pair M (N+R) f r ≤ E) :
    ((R:ℝ) * ‖∑ m ∈ range M, A m * ∑ n ∈ range N, f m n‖)^2 ≤
      M * (T^2 * (((N+R:ℕ):ℝ) * (R*(D+R*E)))) := by
  refine (shifted_cs (R:=R) A f ha hf).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (sq_nonneg _)) (Nat.cast_nonneg _))
  refine (sum_le_card_nsmul _ _ (D+R*E) ?_).trans (by rw [nsmul_eq_mul,card_range])
  intro s hs
  have hs' := mem_range.mp hs
  refine le_trans (b:=∑ t ∈ range R, ((if s=t then D else 0)+E)) (sum_le_sum ?_) ?_
  · intro t ht
    have ht' := mem_range.mp ht
    rcases lt_trichotomy s t with h|rfl|h
    · rw [if_neg h.ne,zero_add]
      exact (pair_ble f h.le (by omega)).trans (hr _ (by omega) (by omega))
    · rw [if_pos rfl]
      have h := pair_ble (M:=M) (U:=N+R) f (le_refl s) (by omega)
      rw [Nat.sub_self] at h
      exact (h.trans h₀).trans (le_add_of_nonneg_right hE)
    · rw [if_neg h.ne',zero_add,pair_symm]
      exact (pair_ble f h.le (by omega)).trans (hr _ (by omega) (by omega))
  · rw [sum_add_distrib,sum_ite_eq_of_mem _ s _ hs,sum_const,card_range,nsmul_eq_mul]
end
end MoranCount.Minor
end

-- A001101/MinorBilinear.lean
section
open Finset Real
open scoped ComplexConjugate
namespace MoranCount.Minor
noncomputable section

def data (B : ℕ → ℂ) (y : ℂ) (x N m n : ℕ) :=
  if n < N ∧ m*n ≤ x then B n * y ^ S (m*n) else 0

def bill (A B : ℕ → ℂ) (y : ℂ) (x M N : ℕ) :=
  ∑ m ∈ range M, A m * ∑ n ∈ range N, data B y x N m n

variable {M N R x k : ℕ} {A B : ℕ → ℂ} {y : ℂ} {T : ℝ}

lemma diagonal (hy : ‖y‖ = 1) (ht : 0 ≤ T) (hb : ∀ n ∈ range N, ‖B n‖ ≤ T) :
    pair M (N+R) (data B y x N) 0 ≤ ((N+R:ℕ):ℝ) * (M*T^2) := by
  have hh (m n : ℕ) : ‖data B y x N m n‖ ≤ T := by
    rw [data]
    split
    · next h => rw [norm_mul,norm_pow,hy,one_pow,mul_one];exact hb _ (mem_range.mpr h.1)
    · rwa [norm_zero]
  refine (sum_le_card_nsmul _ _ (M*T^2) ?_).trans (by rw [nsmul_eq_mul,card_range])
  intro n _
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (T^2) ?_).trans (by rw [nsmul_eq_mul,card_range]))
  intro m _
  rw [Nat.add_zero,norm_mul,Complex.norm_conj,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hh m n) _

lemma offdiagonal (ht : 0 ≤ T) (hb : ∀ n ∈ range N, ‖B n‖ ≤ T) {r : ℕ} (hr : 0 < r)
    (x M U : ℕ) :
    pair M U (data B y x N) r ≤
      T^2 * ∑ n ∈ range U, ‖raw y r n (min M (x/(n+r)+1))‖ := by
  rw [pair,mul_sum]
  apply sum_le_sum
  intro n _
  by_cases h : n+r < N
  · have he : (∑ m ∈ range M, data B y x N m (n+r) * conj (data B y x N m n)) =
        (B (n+r)*conj (B n)) * raw y r n (min M (x/(n+r)+1)) := by
      have hf : range (min M (x/(n+r)+1)) =
          (range M).filter (fun m => m*(n+r) ≤ x) := by
        ext m
        simp only [mem_filter,mem_range,lt_min_iff,Nat.lt_succ_iff,
          Nat.le_div_iff_mul_le (by omega : 0 < n+r)]
      rw [raw,hf,sum_filter,mul_sum]
      apply sum_congr rfl
      intro m _
      by_cases hh : m*(n+r) ≤ x
      · have hh' := (Nat.mul_le_mul_left m (Nat.le_add_right n r)).trans hh
        simp only [data,if_pos (And.intro h hh),if_pos (And.intro (by omega : n<N) hh'),
          map_mul,if_pos hh]
        ring
      · simp [data,hh]
    rw [he,norm_mul,norm_mul,Complex.norm_conj]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [sq]
    exact mul_le_mul (hb _ (mem_range.mpr h)) (hb _ (mem_range.mpr (by omega)))
      (norm_nonneg _) ht
  · simp only [data,h,false_and,if_false,zero_mul,sum_const_zero,norm_zero]
    positivity

lemma weight_bound (hr : 120 ≤ R) (hk : k+1 ≤ R) {r : ℕ} (hs : r ≤ R) :
    weight k r ≤ (R:ℝ)^5 := by
  have h₁ : (120:ℝ) ≤ R := by exact_mod_cast hr
  have h₂ : (k:ℝ)+1 ≤ R := by exact_mod_cast hk
  have h₃ : (r:ℝ) ≤ R := by exact_mod_cast hs
  have h₄ : L (10^k) ≤ 10*(R:ℝ) := by
    rw [L,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have h₅ := L_pos (10^k)
  have hh : (R:ℝ)^3 ≤ (R:ℝ)^5/42 := by
    rw [show (R:ℝ)^5=(R:ℝ)^3*R^2 by ring,le_div_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  unfold weight
  have h₆ := mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 2)
    (show 2*(r:ℝ)+2*L (10^k) ≤ 22*R by linarith)
    (by positivity) (by positivity)
  linarith [le_self_pow₀ (show (1:ℝ) ≤ R by linarith) (by decide : 3 ≠ 0)]

structure Params (y : ℂ) (M N R k : ℕ) : Prop where
  base : 120 ≤ R
  large : R ≤ N
  ratio : M ≤ R*N
  minq : M*R^2 ≤ 10^k
  maxq : 10^k ≤ 10*M*R^2
  len : k+1 ≤ R
  saving : (R:ℝ)^12 * decay y^(k-1) ≤ 1

lemma raw_paid (hy : ‖y‖=1) (h : Params y M N R k)
    {r : ℕ} (hr : 0 < r) (hs : r ≤ R) (P : ℕ → ℕ) (hp : ∀ n, P n ≤ M) :
    ∑ n ∈ range (N+R), ‖raw y r n (P n)‖ ≤ 7*M*N/(R:ℝ) := by
  have h₁ : (120:ℝ) ≤ R := by exact_mod_cast h.base
  have h₂ : (R:ℝ) ≤ N := by exact_mod_cast h.large
  have h₃ : (r:ℝ) ≤ R := by exact_mod_cast hs
  have h₄ : (M:ℝ)*R^2 ≤ 10^k := by exact_mod_cast h.minq
  have h₅ : (10:ℝ)^k ≤ 10*M*R^2 := by exact_mod_cast h.maxq
  have h₆ : (M:ℝ) ≤ R*N := by exact_mod_cast h.ratio
  have h₇ : (0:ℝ)<R := by linarith
  have h₈ : M ≤ 10^k := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by linarith [h.base] : 0<R) (n:=2))).trans h.minq
  refine (raw_bound hy h₈ (N+R) hr P hp).trans ?_
  rw [Nat.cast_add]
  have ha : M * (2*(r*((M:ℝ)*(N+R+r)/10^k))) ≤ 6*M*N/(R:ℝ) := by
    field_simp
    have h' := mul_le_mul h₃ (show (N:ℝ)+R+r ≤ 3*N by linarith) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ (M:ℝ)^2*R by positivity),
      mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (M:ℝ)*N by positivity)]
  have h₉ := decay_pos hy
  have hu : (N:ℝ)+R+10^k ≤ 12*N*R^3 := by
    have h' := mul_le_mul_of_nonneg_right h₆ (sq_nonneg (R:ℝ))
    have h'' := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N)
      (one_le_pow₀ (show (1:ℝ) ≤ R by linarith) (n:=3))
    linarith
  have hb : (N+R+10^k:ℝ)*(10^k*decay y^(k-1)*weight k r) ≤ M*N/(R:ℝ) := by
    have hpos : 0 ≤ weight k r := by have := L_pos (10^k); unfold weight; positivity
    refine (mul_le_mul hu (mul_le_mul (mul_le_mul_of_nonneg_right h₅ (by positivity))
      (weight_bound h.base h.len hs) hpos (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [le_div_iff₀ h₇]
    refine le_trans ?_ (le_of_eq (mul_one ((M:ℝ)*N)))
    calc
      _ = M*(N:ℝ)*(120*R^11*decay y^(k-1)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h.saving) (by positivity)
        rw [show (R:ℝ)^12 = R*R^11 by ring]
        gcongr
  exact (add_le_add ha hb).trans (le_of_eq (by ring))
theorem bill_bound {P : ℕ} (hy : ‖y‖ = 1) (h : Params y M N (P^2) k)
    (ht : 0 ≤ T) (ha : ∀ m ∈ range M, ‖A m‖ ≤ T) (hb : ∀ n ∈ range N, ‖B n‖ ≤ T) (x : ℕ) :
    ‖bill A B y x M N‖ ≤ 5*T^2*M*N/P := by
  have hp : 0 < P := by nlinarith [h.base]
  have hp' : (0:ℝ)<P := by exact_mod_cast hp
  have h₀ (m n : ℕ) (hn : N ≤ n) : data B y x N m n = 0 := by simp [data,not_lt.mpr hn]
  let E := T^2 * (7*M*N/(P^2:ℕ))
  have hr (r : ℕ) (hr : 0 < r) (hs : r ≤ P^2) : pair M (N+P^2) (data B y x N) r ≤ E :=
    (offdiagonal ht hb hr x M _).trans (mul_le_mul_of_nonneg_left
      (raw_paid hy h hr hs _ (fun n => min_le_left _ _)) (sq_nonneg _))
  have hh := differencing A _ ha h₀ (diagonal hy ht hb) (by unfold E;positivity) hr
  have hn : (P:ℝ)^2 ≤ N := by exact_mod_cast h.large
  unfold E at hh
  change (((P^2:ℕ):ℝ)*‖bill A B y x M N‖)^2 ≤ _ at hh
  push_cast at hh
  rw [le_div_iff₀ hp']
  apply (mul_le_mul_iff_right₀ hp').mp
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [show (P:ℝ)*(‖bill A B y x M N‖ * P) = P^2*‖bill A B y x M N‖ by ring]
  refine hh.trans ?_
  rw [show (P:ℝ)^2*(T^2*(7*M*N/P^2)) = 7*T^2*M*N by field_simp]
  have h₂ : (N:ℝ)+P^2 ≤ 2*N := by linarith
  refine le_trans (b:=(M:ℝ) * (T^2 * (2*N * (P^2 * (2*N * (M*T^2) + 7*T^2*M*N)))))
    (by gcongr) ?_
  nlinarith [show (0:ℝ) ≤ (M:ℝ)^2*T^4*N^2*P^2 by positivity]
end
end MoranCount.Minor
end

-- A001101/MinorCollision.lean
section
open Finset Real
namespace MoranCount.Minor
open Harmonic
noncomputable section

lemma harmonic (H : ℕ) : ∑ v ∈ Icc 1 H, 1/(v:ℝ) ≤ L H := by
  rw [show Icc 1 H = Ico 1 (H+1) by ext;simp,sum_Ico_eq_sum_range]
  simpa only [L,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)] using harmonic_sum H

lemma multiple_sum {g : ℕ} (hg : 0 < g) (H : ℕ) :
    ∑ v ∈ Icc 1 H with g ∣ v, 1/(v:ℝ) ≤ L H / g := by
  have h : ((Icc 1 H).filter (g ∣ ·)) ⊆ (Icc 1 H).image (fun i => g*i) := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp h₁
    exact mem_image.mpr ⟨v/g, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₃ h₂) hg,
      (Nat.div_le_self _ _).trans h₄⟩,Nat.mul_div_cancel' h₂⟩
  refine (sum_le_sum_of_subset_of_nonneg h (by intros; positivity)).trans ?_
  rw [sum_image (fun i _ j _ he => Nat.mul_left_cancel hg he)]
  refine le_trans ?_ (div_le_div_of_nonneg_right (harmonic H) (Nat.cast_nonneg g))
  rw [Finset.sum_div]
  exact sum_le_sum (fun i _ => by rw [Nat.cast_mul,mul_comm (g:ℝ),div_div])

def common (v w g : ℕ) := if g ∣ v then if g ∣ w then (g:ℝ)/(v*w) else 0 else 0

lemma gcd_total (H : ℕ) :
    ∑ v ∈ Icc 1 H, ∑ w ∈ Icc 1 H, (v.gcd w:ℝ)/(v*w) ≤ L H ^ 3 := by
  have h (v : ℕ) (hv : v ∈ Icc 1 H) (w : ℕ) (_ : w ∈ Icc 1 H) :
      (v.gcd w:ℝ)/(v*w) ≤ ∑ g ∈ Icc 1 H, common v w g := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hv
    have he := single_le_sum (s:=Icc 1 H) (f:=common v w)
      (fun _ _ => by unfold common;split_ifs <;> positivity)
      (mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left w ha,
        (Nat.le_of_dvd ha (Nat.gcd_dvd_left v w)).trans hb⟩)
    rwa [common,if_pos (Nat.gcd_dvd_left _ _),if_pos (Nat.gcd_dvd_right _ _)] at he
  refine (sum_le_sum (fun v hv => sum_le_sum (h v hv))).trans ?_
  conv_lhs => arg 2;ext v;rw [sum_comm]
  rw [sum_comm]
  have hu (g : ℕ) (hg : g ∈ Icc 1 H) :
      (∑ v ∈ Icc 1 H, ∑ w ∈ Icc 1 H, common v w g) ≤ L H ^ 2 * (1/(g:ℝ)) := by
    have hp : 0 < g := (mem_Icc.mp hg).1
    have he : (∑ v ∈ Icc 1 H, ∑ w ∈ Icc 1 H, common v w g) =
        (g:ℝ)*(∑ v ∈ Icc 1 H with g ∣ v, 1/(v:ℝ))^2 := by
      rw [sq,mul_sum]
      simp only [sum_mul,mul_sum,sum_filter]
      apply sum_congr rfl
      intro v _
      split_ifs with hh
      · rw [mul_sum]
        exact sum_congr rfl fun w _ => by unfold common;split_ifs <;> ring
      · simp [common,hh]
    rw [he]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (multiple_sum hp H) 2) (Nat.cast_nonneg _)).trans
      (le_of_eq (by field_simp))
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (harmonic H) (sq_nonneg _)).trans (le_of_eq (by ring))

abbrev Frac := Σ _ : ℕ, ℕ
def gridPts (H : ℕ) : Finset Frac := (Icc 1 H).sigma (fun q => range q)
def same (a b : Frac) :=
  if a.2*b.1=b.2*a.1 then (1:ℝ)/((a.1:ℝ)*b.1) else 0

lemma grid_card (H : ℕ) : ((gridPts H).card:ℝ) ≤ (H:ℝ)^2 := by
  have h : (gridPts H).card ≤ H^2 := by
    rw [gridPts,card_sigma]
    refine (sum_le_card_nsmul _ _ H (fun _ h => (card_range _).le.trans (mem_Icc.mp h).2)).trans ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul,sq]
  exact_mod_cast h

lemma same_bound (H : ℕ) :
    ∑ a ∈ gridPts H, ∑ b ∈ gridPts H, same a b ≤ L H ^ 3 := by
  simp only [gridPts,sum_sigma,same]
  refine le_trans ?_ (gcd_total H)
  apply sum_le_sum
  intro v hv
  have hp : 0 < v := (mem_Icc.mp hv).1
  rw [sum_comm]
  apply sum_le_sum
  intro w hw
  have hw₀ : 0 < w := (mem_Icc.mp hw).1
  let s := (range v).filter (fun j => (0+w*j)%v=0)
  have he : s.card ≤ v.gcd w := by
    simpa only [s,Nat.gcd_comm v w] using K_points hp w 0 0
  have hi (i : ℕ) (hi : i ∈ range v) :
      ∑ j ∈ range w, (if i*w=j*v then 1/((v:ℝ)*w) else 0) ≤
        if (0+w*i)%v=0 then 1/((v:ℝ)*w) else 0 := by
    by_cases h : (0+w*i)%v=0
    · rw [if_pos h, sum_eq_single (i*w/v)]
      · split <;> first | exact le_rfl | positivity
      · intro j _ hj
        exact if_neg (fun hx => hj (by rw [hx,Nat.mul_div_cancel _ hp]))
      · intro hj
        exact (hj (mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr
          (by rw [Nat.mul_comm w v]; exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) hw₀)))).elim
    · rw [if_neg h]
      exact le_of_eq (sum_eq_zero (fun j _ => if_neg (fun hx => h (by
        rw [zero_add,mul_comm w,hx];exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)))))
  refine (sum_le_sum hi).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (s.card:ℝ) ≤ v.gcd w by exact_mod_cast he)
    (by positivity : 0 ≤ 1/((v:ℝ)*w))).trans (le_of_eq (by ring))
end
end MoranCount.Minor
end

-- A001101/MinorSieve.lean
section
open Finset Real
open scoped ComplexConjugate
namespace MoranCount.Minor
open Harmonic
noncomputable section

lemma geom_period {z : ℂ} (hz : ‖z‖=1) (hn : z ≠ 1) {q : ℕ} (hq : 0 < q)
    (he : z^q = 1) (N : ℕ) : ‖∑ i ∈ range N, z^i‖ ≤ q := by
  have hu : z^N = z^(N%q) := by
    conv_lhs => rw [← Nat.mod_add_div N q,pow_add,pow_mul,he,one_pow,mul_one]
  have h : (∑ i ∈ range N,z^i) = ∑ i ∈ range (N%q), z^i :=
    mul_right_cancel₀ (sub_ne_zero.mpr hn) (by rw [geom_sum_mul,geom_sum_mul,hu])
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_pow,hz,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt N hq).le

def ray (a : Frac) (x : ℕ) := wave a.1 a.2 x
def pt (a : Frac) := ζ a.1 ^ a.2

lemma unequal {H : ℕ} {a b : Frac} (ha : a ∈ gridPts H) (hb : b ∈ gridPts H)
    (hne : a.2*b.1 ≠ b.2*a.1) : pt a * conj (pt b) ≠ 1 := by
  have ha' : 0 < a.1 := (mem_Icc.mp (mem_sigma.mp ha).1).1
  have hb' : 0 < b.1 := (mem_Icc.mp (mem_sigma.mp hb).1).1
  have hn : ‖pt b‖=1 := by simp [pt,norm_pow,ζ_norm hb']
  have hc := Complex.mul_conj (pt b)
  rw [Complex.normSq_eq_norm_sq,hn,one_pow,Complex.ofReal_one] at hc
  intro h
  have he : pt a = pt b := mul_right_cancel₀
    (show conj (pt b) ≠ 0 from norm_ne_zero_iff.mp (by rw [Complex.norm_conj,hn];norm_num))
    (h.trans hc.symm)
  have hq := Nat.mul_pos ha' hb'
  have hu : ζ (a.1*b.1) ^ (a.2*b.1) = ζ (a.1*b.1) ^ (b.2*a.1) := by
    have e (p t j : ℕ) (hp : 0 < p) (htt : 0 < t) :
        ζ (p*t) ^ (j*t) = ζ p ^ j := by
      have hh := congrFun (wave_eq (Nat.mul_pos hp htt) hp (h:=j*t) (i:=j) (by ring)) 1
      simpa only [wave,pow_one] using hh
    rw [e _ _ _ ha' hb',Nat.mul_comm a.1 b.1,e _ _ _ hb' ha']
    exact he
  exact hne ((primitive hq).pow_inj
    (Nat.mul_lt_mul_of_pos_right (mem_range.mp (mem_sigma.mp ha).2) hb')
    (by rw [Nat.mul_comm a.1 b.1]; exact Nat.mul_lt_mul_of_pos_right (mem_range.mp (mem_sigma.mp hb).2) ha') hu)

lemma cross_ray {H : ℕ} {a b : Frac} (ha : a ∈ gridPts H) (hb : b ∈ gridPts H)
    (A : ℕ) {u v : ℂ} (hu : ‖u‖ ≤ 1/(a.1:ℝ)) (hv : ‖v‖ ≤ 1/(b.1:ℝ)) :
    ‖∑ x ∈ range A, u*ray a x * conj (v*ray b x)‖ ≤ A*same a b + 1 := by
  have ha' : 0 < a.1 := (mem_Icc.mp (mem_sigma.mp ha).1).1
  have hb' : 0 < b.1 := (mem_Icc.mp (mem_sigma.mp hb).1).1
  let z := pt a * conj (pt b)
  have hz : ‖z‖ = 1 := by simp [z,pt,norm_pow,ζ_norm ha',ζ_norm hb']
  have he (x : ℕ) : u*ray a x * conj (v*ray b x) = (u*conj v)*z^x := by
    change u*pt a^x * conj (v*pt b^x) = _
    unfold z
    rw [map_mul,map_pow,mul_pow]
    ring
  rw [sum_congr rfl (fun i _ => he i),← mul_sum,norm_mul,norm_mul,Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hu hv (norm_nonneg _) (by positivity))
    (norm_nonneg _)).trans ?_
  rw [same]
  split_ifs with h
  · have h₁ : ‖∑ x ∈ range A, z^x‖ ≤ A :=
      (norm_sum_le _ _).trans (by simp [norm_pow,hz])
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
      (by rw [div_mul_div_comm,one_mul,mul_comm];linarith)
  · have hp : z^(a.1*b.1) = 1 := by
      unfold z pt
      rw [mul_pow,pow_mul,pow_right_comm (ζ a.1) a.2 a.1,
        (primitive ha').pow_eq_one,one_pow,one_pow,one_mul,← map_pow,
        Nat.mul_comm a.1 b.1,pow_mul,pow_right_comm (ζ b.1) b.2 b.1,
        (primitive hb').pow_eq_one,one_pow,one_pow,map_one]
    have h₁ := geom_period hz (unequal ha hb h) (Nat.mul_pos ha' hb') hp A
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    rw [Nat.cast_mul,mul_zero,zero_add]
    exact le_of_eq (by field_simp)

lemma sieve_energy {H A : ℕ} (b : Frac → ℂ) (hb : ∀ a ∈ gridPts H, ‖b a‖ ≤ 1/(a.1:ℝ)) :
    (∑ x ∈ range A, ‖∑ i ∈ gridPts H, b i * ray i x‖^2) ≤ A * L H^3 + (H:ℝ)^4 := by
  have he (x : ℕ) : ‖∑ i ∈ gridPts H, b i * ray i x‖^2 =
      ∑ i ∈ gridPts H, ∑ j ∈ gridPts H, (b i*ray i x * conj (b j*ray j x)).re := by
    have h := congrArg Complex.re (Complex.mul_conj (∑ i ∈ gridPts H,b i * ray i x))
    rw [Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
    conv_rhs => rw [sum_comm]
    simpa only [map_sum,sum_mul,mul_sum,Complex.re_sum] using h.symm
  rw [sum_congr rfl (fun x _ => he x),sum_comm]
  conv_lhs => arg 2;ext i;rw [sum_comm]
  refine le_trans (b := ∑ i ∈ gridPts H, ∑ j ∈ gridPts H, (A*same i j+1)) ?_ ?_
  · exact sum_le_sum (fun i hi => sum_le_sum (fun j hj => by
      rw [← Complex.re_sum]
      exact (Complex.re_le_norm _).trans (cross_ray hi hj A (hb _ hi) (hb _ hj))))
  · simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
    rw [← sq,show (H:ℝ)^4 = ((H:ℝ)^2)^2 by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (same_bound H) (by positivity))
      (pow_le_pow_left₀ (by positivity) (grid_card H) _)

def adjust (z : ℂ) := conj z / (‖z‖:ℂ)
lemma align (z : ℂ) : adjust z * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  rw [adjust,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)]
lemma adjust_le (z : ℂ) : ‖adjust z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h,adjust]
  rw [adjust,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

def localMass (y : ℂ) (k v : ℕ) :=
  ∑ a ∈ range v, ‖pol y k (ζ v ^ a)‖/(v:ℝ)

theorem large_sieve {H k : ℕ} (hH : H^4 ≤ 10^k) {y : ℂ} (hy : ‖y‖ = 1) :
    ∑ v ∈ Icc 1 H, localMass y k v ≤ 1 + L H^3 := by
  let b := fun i : Frac => adjust (pol y k (pt i)) / (i.1:ℂ)
  have hb (i : Frac) (_ : i ∈ gridPts H) : ‖b i‖ ≤ 1/(i.1:ℝ) := by
    rw [show b i = _ from rfl,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (adjust_le _) (by positivity)
  let J := fun x => y^S x * ∑ i ∈ gridPts H, b i*ray i x
  let m := ∑ v ∈ Icc 1 H, localMass y k v
  have he : (∑ x ∈ range (10^k), J x) = (10:ℂ)^k * (m:ℂ) := by
    have e (i : Frac) :
        (∑ x ∈ range (10^k), y^S x * (b i*ray i x)) =
          (10:ℂ)^k * ((‖pol y k (pt i)‖:ℂ)/i.1) := by
      rw [← align]
      simp_rw [mul_left_comm _ (b i),← mul_sum]
      change b i * (∑ x ∈ range (10^k),y^S x * pt i^x) = _
      have h : (∑ x ∈ range (10^k), y^S x * pt i^x) = (10:ℂ)^k * pol y k (pt i) := by
        rw [pol,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (10:ℂ) ≠ 0))]
      rw [h]
      unfold b
      ring
    unfold J
    simp only [mul_sum]
    rw [sum_comm,sum_congr rfl (fun i _ => e i),← mul_sum]
    simp only [gridPts,sum_sigma,m,localMass,pt,Complex.ofReal_sum,Complex.ofReal_div,
      Complex.ofReal_natCast]
  have hm : 0 ≤ m := sum_nonneg (fun _ _ => sum_nonneg (by intros;positivity))
  have h := cs (10^k) J
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm,
    Nat.cast_pow,Nat.cast_ofNat] at h
  norm_num at h
  have hj (x : ℕ) : ‖J x‖=‖∑ i ∈ gridPts H, b i*ray i x‖ := by simp [J,hy,norm_pow]
  simp only [hj] at h
  have hs := h.trans (mul_le_mul_of_nonneg_left (sieve_energy b hb) (by positivity))
  push_cast at hs
  have hh : (H:ℝ)^4 ≤ (10:ℝ)^k := by exact_mod_cast hH
  have hu : m^2 ≤ 1+L H^3 := by
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (10^k)^2 by positivity)).mp
    linarith [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 10^k by positivity)]
  change m ≤ _
  have hl := L_pos H
  nlinarith [show 0 ≤ L H ^ 3 by positivity]
end
end MoranCount.Minor
end

-- A001101/MinorPrefix.lean
section
open Finset Real
namespace MoranCount.Minor
open Harmonic
noncomputable section

def twisted (y z : ℂ) (x : ℕ) := ∑ i ∈ range x, y^S i * z^i

lemma aligned (y z : ℂ) (k n : ℕ) :
    twisted y z (10^k*n) = twisted y z (10^k) * twisted y (z^(10^k)) n := by
  unfold twisted
  rw [blocks,mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Nat.mul_comm j,append_sum (mem_range.mp hi),pow_add,pow_add,pow_mul]
  ring

lemma twisted_norm (y z : ℂ) (k : ℕ) :
    ‖twisted y z (10^k)‖ = 10^k * ‖pol y k z‖ := by
  have he : (10:ℂ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hh : twisted y z (10^k) = (10:ℂ)^k * pol y k z := by
    rw [pol,mul_div_cancel₀ _ he]; rfl
  rw [hh,norm_mul,norm_pow];norm_num

variable {y z : ℂ}

lemma twist_bound (hy : ‖y‖=1) (hz : ‖z‖=1) (k n : ℕ) {X : ℕ} (hn : n ≤ X+1) :
    ‖twisted y z n‖ ≤ (X+1:ℝ)*decay y^(k-1)*‖pol y k z‖ + 10^(2*k) := by
  let Q := 10^(2*k)
  let a := n/Q
  let r := n%Q
  have hq : 0 < Q := by positivity
  have hdec := decay_pos hy
  have ht (t : ℂ) (ht : ‖t‖=1) (m : ℕ) : ‖twisted y t m‖ ≤ m :=
    (norm_sum_le _ _).trans (by simp [hy,ht,norm_pow])
  have ha : ‖twisted y z (Q*a)‖ ≤ (X+1:ℝ)*decay y^(k-1)*‖pol y k z‖ := by
    rw [show Q = 10^(2*k) from rfl,aligned,norm_mul]
    rw [show (2:ℕ)*k=k+k by omega,pow_add 10 k k,aligned,norm_mul,twisted_norm,twisted_norm]
    have hh := pol_bound hy k (show ‖z^(10^k)‖=1 by simp [norm_pow,hz])
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (by positivity)) (by positivity)) (ht _ (by simp [norm_pow,hz]) a)
      (norm_nonneg _) (by positivity)).trans ?_
    have h₀ : (10:ℝ)^(2*k)*a ≤ (X:ℝ)+1 := by
      exact_mod_cast (Nat.mul_div_le n Q).trans hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀
      (by positivity)) (norm_nonneg _))
    exact le_of_eq (by ring)
  have he : n = Q*a+r := (Nat.div_add_mod _ _).symm
  conv_lhs => rw [he,twisted,sum_range_add]
  refine (norm_add_le _ _).trans (add_le_add ha ?_)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_pow,hy,hz,one_pow,mul_one,sum_const,card_range,nsmul_eq_mul]
  exact_mod_cast (Nat.mod_lt n hq).le

lemma residue_identity {v : ℕ} (hv : 0 < v) (y : ℂ) (K : ℕ) :
    (v:ℂ) * ∑ m ∈ range (K+1), y^S (v*m) = ∑ a ∈ range v, twisted y (ζ v^a) (v*K+1) := by
  have hh : ((range (v*K+1)).filter (v ∣ ·)) = (range (K+1)).image (fun i => v*i) := by
    ext i
    rw [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨h,hd⟩
      refine ⟨i/v,mem_range.mpr (Nat.lt_succ_of_le ?_),Nat.mul_div_cancel' hd⟩
      exact (Nat.le_of_mul_le_mul_left (by rw [Nat.mul_div_cancel' hd];omega) hv)
    · rintro ⟨m,hm,rfl⟩
      exact ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ
        (mem_range.mp hm))),dvd_mul_right _ _⟩
  rw [← sum_image (s:=range (K+1)) (g:=fun i => v*i) (f:=fun x => y^S x)
    (fun _ _ _ _ he => Nat.mul_left_cancel hv he),← hh,sum_filter,mul_sum]
  unfold twisted
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  have h := block_orth hv i (show 0 < v from hv)
  simp only [pow_zero,one_mul,wave,← Nat.dvd_iff_mod_eq_zero] at h
  rw [h]
  split <;> ring

def cost (y : ℂ) (k X v : ℕ) :=
  (X+1:ℝ) * decay y ^ (k-1) * localMass y k v + 10^(2*k)
lemma cost_nn (hy : ‖y‖=1) (k X v : ℕ) : 0 ≤ cost y k X v := by
  have h := decay_pos hy
  have hh : 0 ≤ localMass y k v := sum_nonneg (by intros; positivity)
  unfold cost;positivity

lemma multiple_bound (hy : ‖y‖ = 1) {v : ℕ} (hv : 0 < v) (k : ℕ) {K X : ℕ} (hk : v*K ≤ X) :
    ‖∑ m ∈ range (K+1), y^S (v*m)‖ ≤ cost y k X v := by
  have hp : (0:ℝ) < v := by exact_mod_cast hv
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← Complex.norm_natCast v,← norm_mul,residue_identity hv,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun a _ => twist_bound hy
    (show ‖ζ v^a‖=1 by simp [norm_pow,ζ_norm hv]) k _ (Nat.succ_le_succ hk))).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,cost,localMass,← Finset.sum_div]
  exact le_of_eq (by field_simp)

lemma multiples_Ioc (hy : ‖y‖=1) {v : ℕ} (hv : 0 < v) (k : ℕ) {K X : ℕ} (hk : v*K ≤ X)
    {m : ℕ} (hm : m ≤ K) :
    ‖∑ i ∈ Ioc m K, y^S (v*i)‖ ≤ 2*cost y k X v := by
  have he : Ioc m K = Ico (m+1) (K+1) := by ext;simp
  rw [he,sum_Ico_eq_sub _ (Nat.succ_le_succ hm)]
  exact (norm_sub_le _ _).trans ((add_le_add (multiple_bound hy hv k hk)
    (multiple_bound hy hv k ((Nat.mul_le_mul_left v hm).trans hk))).trans (le_of_eq (by ring)))

theorem total_cost (hy : ‖y‖=1) {H k : ℕ} (hH : H^4 ≤ 10^k) (X : ℕ) :
    ∑ v ∈ Icc 1 H, cost y k X v ≤
      (X+1:ℝ)*decay y^(k-1)*(1+L H^3)+H*10^(2*k) := by
  have hh := decay_pos hy
  unfold cost
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact add_le_add (mul_le_mul_of_nonneg_left (large_sieve hH hy) (by positivity)) le_rfl
end
end MoranCount.Minor
end

-- A001101/MinorTypeI.lean
section
open Finset Real Salt.MR Salt.LS ArithmeticFunction
namespace MoranCount.Minor
noncomputable section

lemma small_factors {y : ℂ} (hy : ‖y‖=1) {d X x U : ℕ} (hd : 0 < d) (hx : d*x ≤ X)
    (hu : U ≤ x) {s : Finset ℕ} (hs : s ⊆ Icc 1 x)
    {a : ℕ → ℂ} {b : ℕ → ℝ} (ha : ∀ t ∈ s, ‖a t‖ ≤ L X)
    (hc : ∀ t ∈ s, U*U < t → a t = 0)
    (hb : Monotone b) (hb₀ : ∀ n, 0 ≤ b n) (hb₁ : b X ≤ L X) (k : ℕ) :
    ‖∑ t ∈ s, a t * ∑ m ∈ Icc 1 x with U < t*m ∧ t*m ≤ x,
        (b m:ℂ) * y^S (d*(t*m))‖ ≤ 4*L X^2 * ∑ v ∈ Icc 1 (d*(U*U)), cost y k X v := by
  have hl := L_pos X
  let r := s.filter (fun t => t ≤ U*U)
  let F := fun t => a t * ∑ m ∈ Icc 1 x with U < t*m ∧ t*m ≤ x, (b m:ℂ) * y^S (d*(t*m))
  have he : (∑ t ∈ s, F t) = ∑ t ∈ r, F t := by
    symm
    exact sum_subset (filter_subset _ _) (fun t ht h => by
      have h₁ : U*U < t := lt_of_not_ge (fun e => h (mem_filter.mpr ⟨ht,e⟩))
      simp [F,hc t ht h₁])
  have hpt (t : ℕ) (ht : t ∈ r) : ‖F t‖ ≤ 4*L X^2*cost y k X (d*t) := by
    have ht' := (mem_filter.mp ht).1
    have hp : 0 < t := (mem_Icc.mp (hs ht')).1
    have hp' := Nat.mul_pos hd hp
    have hf (K : ℕ) (h₁ : U/t ≤ K) (h₂ : K ≤ x/t) :
        ‖∑ m ∈ Ioc (U/t) K, y^S (d*(t*m))‖ ≤ 2*cost y k X (d*t) := by
      have he' : d*t*K ≤ X := by
        rw [mul_assoc]
        exact (Nat.mul_le_mul_left d ((Nat.mul_le_mul_left t h₂).trans (Nat.mul_div_le _ _))).trans hx
      simpa only [Nat.mul_assoc] using multiples_Ioc hy hp' k he' h₁
    have h₁ : x/t ≤ X := (Nat.div_le_self _ _).trans ((Nat.le_mul_of_pos_left x hd).trans hx)
    have hw := norm_sum_Ioc_weighted_le (Nat.div_le_div_right hu)
      (mul_nonneg (by norm_num) (cost_nn hy k X (d*t))) hb (hb₀ _) ((hb h₁).trans hb₁) hf
    unfold F
    rw [inner_range_eq hp,norm_mul]
    exact (mul_le_mul (ha t ht') hw (norm_nonneg _) hl.le).trans (le_of_eq (by ring))
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum hpt).trans ?_)
  rw [← mul_sum,← sum_image (s:=r) (f:=cost y k X) (g:=fun t => d*t)
    (fun _ _ _ _ h => Nat.mul_left_cancel hd h)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => cost_nn hy _ _ _)
  intro v hv
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  exact mem_Icc.mpr ⟨Nat.mul_pos hd (mem_Icc.mp (hs (mem_filter.mp ht).1)).1,
    Nat.mul_le_mul_left _ (mem_filter.mp ht).2⟩

def highSum (y : ℂ) (d U x : ℕ) :=
  ∑ t ∈ Ioc U x, (moebius t:ℂ) *
    ∑ m ∈ Icc 1 x with U < t*m ∧ t*m ≤ x, (typeIIData U m:ℂ) * y^S (d*(t*m))

lemma head {y : ℂ} (hy : ‖y‖=1) (d x : ℕ) :
    ‖∑ n ∈ Icc 1 x, (vonMangoldt n:ℂ) * y^S (d*n)‖ ≤ x*Real.log x := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (Real.log x) ?_).trans
    (by rw [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]))
  intro n hn
  rw [norm_mul,norm_pow,hy,one_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg,mul_one]
  exact vonMangoldt_le_log.trans (log_nat_mono (mem_Icc.mp hn).2)

theorem lambda_cut {y : ℂ} (hy : ‖y‖=1) {d X x U : ℕ} (hd : 0 < d) (hx : d*x ≤ X)
    (hu : U ≤ x) (hu' : 1 ≤ U) (k : ℕ) :
    ‖∑ n ∈ Icc 1 x, (vonMangoldt n:ℂ) * y^S (d*n)‖ ≤
      U*Real.log U + 8*L X^2*(∑ v ∈ Icc 1 (d*(U*U)), cost y k X v) + ‖highSum y d U x‖ := by
  have he : Icc 1 x = Ioc 0 x := by ext; simp only [mem_Icc,mem_Ioc];omega
  have he' : Ioc 0 U = Icc 1 U := by ext; simp only [mem_Icc,mem_Ioc];omega
  have hl : 1 ≤ L X := by unfold L;linarith [Real.log_natCast_nonneg X]
  have hxu := (Nat.le_mul_of_pos_left x hd).trans hx
  have h₁ := small_factors hy hd hx hu
    (filter_subset (fun t => t ≤ U) (Icc 1 x))
    (a:=fun t => (moebius t:ℂ)) (b:=fun i => Real.log i)
    (fun t _ => (norm_moebius_le t).trans hl)
    (fun t ht h => False.elim ((not_le.mpr h) ((mem_filter.mp ht).2.trans
      (Nat.le_mul_of_pos_left U hu')))) log_nat_monotone Real.log_natCast_nonneg
    (by unfold L;linarith) k
  have h₂ := small_factors hy hd hx hu
    (subset_refl (Icc 1 x)) (a:=fun t => (typeICoeff U U t:ℂ)) (b:=fun _ => 1)
    (fun t ht => (norm_typeICoeff_le _ _ t).trans ((log_nat_mono
      ((mem_Icc.mp ht).2.trans hxu)).trans (by unfold L;linarith)))
    (fun _ _ h => by rw [typeICoeff_eq_zero h,Complex.ofReal_zero])
    monotone_const (fun _ => zero_le_one) hl k
  simp only [Complex.ofReal_one,one_mul] at h₂
  rw [he,← sum_Ioc_consecutive _ (Nat.zero_le U) hu,he',
    tail_decomp hu' hu' x (fun n => y^S (d*n))]
  refine (norm_add_le _ _).trans ((add_le_add (head hy d U) ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) le_rfl))).trans ?_)
  exact le_of_eq (by unfold highSum;ring)
end
end MoranCount.Minor
end

-- A001101/MinorBlocks.lean
section
open Finset Real Salt.MR Salt.LS ArithmeticFunction
namespace MoranCount.Minor
noncomputable section

def box (A B : ℕ → ℂ) (y : ℂ) (d x M N : ℕ) :=
  ∑ m ∈ range M, A m * ∑ n ∈ range N, if m*n ≤ x then B n * y^S (d*(m*n)) else 0
def lifted (A : ℕ → ℂ) (d i : ℕ) := if d ∣ i then A (i/d) else 0

variable {A B : ℕ → ℂ} {y : ℂ} {d M N U P X x : ℕ}

lemma swap (A B : ℕ → ℂ) (y : ℂ) (d x M N : ℕ) :
    box A B y d x M N = box B A y d x N M := by
  simp only [box,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  rw [Nat.mul_comm n m]
  split_ifs <;> ring

lemma lift_box (hd : 0 < d) :
    box A B y d x M N = bill (lifted A d) B y (d*x) (d*M) N := by
  let f (i : ℕ) := lifted A d i * ∑ n ∈ range N, data B y (d*x) N i n
  have hi : (range M).image (fun m => d*m) ⊆ range (d*M) := by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hm) hd)
  have hz (i : ℕ) (hi : i ∈ range (d*M)) (hn : i ∉ (range M).image (fun m => d*m)) :
      f i = 0 := by
    have he : ¬d ∣ i := by
      rintro ⟨m,rfl⟩
      exact hn (mem_image.mpr ⟨m,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hi)),rfl⟩)
    simp [f,lifted,he]
  change box _ _ _ _ _ _ _ = ∑ i ∈ range (d*M), f i
  rw [← sum_subset hi hz,sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hd h)]
  apply sum_congr rfl
  intro m _
  unfold f
  rw [lifted,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hd]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [data,mul_assoc]
  simp only [mem_range.mp hn,true_and,mul_le_mul_iff_right₀ hd]

def AllBlocks (y : ℂ) (d U X P : ℕ) : Prop :=
  ∀ m n : ℕ, U ≤ m → U ≤ n → m*n ≤ 6*X → m ≤ d*n → ∃ k, Params y m n (P^2) k

lemma box_bound (hy : ‖y‖ = 1) (hd : 0 < d) (h : AllBlocks y d U X P) (hm : U ≤ M)
    (hn : U ≤ N) (hx : d*M*N ≤ 6*X) (ha : ∀ m ∈ range M, ‖A m‖ ≤ L X)
    (hb : ∀ n ∈ range N, ‖B n‖ ≤ L X) (x : ℕ) :
    ‖box A B y d x M N‖ ≤ 30 * L X^2*X/P := by
  have hh {I J : ℕ} {f g : ℕ → ℂ} (hi : U ≤ I) (hj : U ≤ J) (h₀ : d*I*J ≤ 6*X)
      (hf : ∀ m ∈ range I, ‖f m‖ ≤ L X) (hg : ∀ n ∈ range J, ‖g n‖ ≤ L X)
      (hle : I ≤ J) : ‖box f g y d x I J‖ ≤ 30*L X^2*X/P := by
    obtain ⟨k,hk⟩ := h _ _ (hi.trans (Nat.le_mul_of_pos_left _ hd)) hj h₀ (Nat.mul_le_mul_left d hle)
    have hf' (i : ℕ) (hii : i ∈ range (d*I)) : ‖lifted f d i‖ ≤ L X := by
      rw [lifted]
      split
      · exact hf _ (mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp hii)))
      · rw [norm_zero];exact (L_pos _).le
    rw [lift_box hd]
    refine (bill_bound hy hk (L_pos _).le hf' hg _).trans ?_
    rw [mul_assoc _ ((d*I:ℕ):ℝ)]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (show ((d*I:ℕ):ℝ)*J ≤ 6*X by exact_mod_cast h₀) (by positivity)).trans
      (le_of_eq (by ring))) (by positivity)
  rcases le_total M N with h₁|h₁
  · exact hh hm hn hx ha hb h₁
  · rw [swap]
    exact hh hn hm (by rwa [mul_right_comm]) hb ha h₁

def row (y : ℂ) (d U x t : ℕ) :=
  (moebius t:ℂ) * ∑ m ∈ Icc 1 x with U < t*m ∧ t*m ≤ x, (typeIIData U m:ℂ) * y^S (d*(t*m))

def first (D E t : ℕ) := if t ∈ Ioc D E then (moebius t:ℂ) else 0

lemma row_eq {D E : ℕ} (hd : 0 < D) :
    (∑ t ∈ Ioc D E, row y d U x t) =
      box (first D E) (fun n => (typeIIData U n:ℂ)) y d x (E+1) (x/D+1) := by
  have h₁ : Ioc D E = (range (E+1)).filter (fun t => t ∈ Ioc D E) := by
    ext t; simp only [mem_Ioc,mem_filter,mem_range];omega
  rw [box]
  conv_lhs => rw [h₁,sum_filter]
  apply sum_congr rfl
  intro t _
  rw [first]
  split_ifs with ht
  · obtain ⟨hD,_⟩ := mem_Ioc.mp ht
    have hp := hd.trans hD
    rw [row]
    congr 1
    have hs : ((Icc 1 x).filter (fun m => U < t*m ∧ t*m ≤ x)) ⊆ range (x/D+1) := by
      intro m hm
      rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hd,mul_comm]
      exact (Nat.mul_le_mul_right _ hD.le).trans (mem_filter.mp hm).2.2
    apply sum_subset_zero_on_sdiff hs
    · intro n hn
      rw [mem_sdiff] at hn
      split_ifs with h
      · have h₀ : n ≤ U := by
          by_contra! h₀
          have ht₀ := Nat.le_mul_of_pos_left n hp
          exact hn.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ht₀.trans h⟩,h₀.trans_le ht₀,h⟩)
        rw [typeIIData_eq_zero_of_le h₀,Complex.ofReal_zero,zero_mul]
      · rfl
    · exact fun n hn => (if_pos (mem_filter.mp hn).2.2).symm
  · exact (zero_mul _).symm

theorem row_block (hy : ‖y‖ = 1) (hd : 0 < d) (h : AllBlocks y d U X P)
    (hu : 1 ≤ U) (hx : d*x ≤ X) {D E : ℕ} (huD : U ≤ D) (hD : D ≤ E)
    (hE : E ≤ x) (he : E ≤ 2*D) :
    ‖∑ t ∈ Ioc D E, row y d U x t‖ ≤ 30*L X^2*X/P := by
  have hp : 0 < D := hu.trans huD
  rw [row_eq hp]
  by_cases h₀ : U ≤ x/D + 1
  · have hq := Nat.div_mul_le_self x D
    have h₁ : (E+1)*(x/D+1) ≤ 6*x := by
      have h₂ : E+1 ≤ 3*D := by omega
      refine (Nat.mul_le_mul_right _ h₂).trans ?_
      nlinarith
    have hz : d*(E+1)*(x/D+1) ≤ 6*X := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ h₁).trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hx)
    refine box_bound hy hd h (by omega) h₀ hz ?_ ?_ x
    · intro m _
      unfold first
      have h₃ : 1 ≤ L X := by unfold L;linarith [Real.log_natCast_nonneg X]
      split
      · exact (norm_moebius_le _).trans h₃
      · rw [norm_zero];exact (L_pos _).le
    · intro n hn
      have h₃ : n ≤ X := (Nat.le_of_lt_succ (mem_range.mp hn)).trans
        ((Nat.div_le_self x D).trans ((Nat.le_mul_of_pos_left _ hd).trans hx))
      exact (norm_typeIIData_le _ _).trans ((log_nat_mono h₃).trans (by unfold L;linarith))
  · unfold box
    rw [sum_eq_zero,norm_zero]
    · positivity
    · intro m _
      rw [sum_eq_zero,mul_zero]
      intro n hn
      have h₁ : n ≤ U := by have := mem_range.mp hn;omega
      simp [typeIIData_eq_zero_of_le h₁]
theorem high_bound (hy : ‖y‖ = 1) (hd : 0 < d) (h : AllBlocks y d U X P)
    (hu : 1 ≤ U) (hux : U ≤ x) (hx : d*x ≤ X) :
    ‖highSum y d U x‖ ≤ 4*(len X:ℝ)*(30*L X^2*X/P) := by
  let C (j : ℕ) := min x (U * 2^j)
  have hc : Monotone C := fun _ _ h₁ => min_le_min le_rfl
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h₁))
  have h₀ : C 0 = U := by simp [C,min_eq_right hux]
  have h₁ : C (4*len X) = x := by
    apply min_eq_left
    have h₂ : x ≤ 2^(4*len X) := by
      rw [pow_mul]
      refine ((Nat.le_mul_of_pos_left x hd).trans hx).trans ?_
      exact (pow_above X).le.trans (Nat.pow_le_pow_left (by decide) _)
    exact h₂.trans (Nat.le_mul_of_pos_left _ hu)
  have hh (j : ℕ) : ‖∑ t ∈ Ioc (C j) (C (j+1)), row y d U x t‖ ≤ 30*L X^2*X/P := by
    refine row_block hy hd h hu hx (h₀ ▸ hc (Nat.zero_le j))
      (hc (Nat.le_succ _)) (min_le_left _ _) ?_
    unfold C
    by_cases h₂ : x ≤ U*2^j
    · rw [min_eq_left h₂]; exact (min_le_left _ _).trans (by omega)
    · rw [min_eq_right (by omega : U*2^j ≤ x)]
      exact (min_le_right _ _).trans (le_of_eq (by ring))
  have h₂ := Vaughan.interval_cost _ hc (4*len X) _ hh
  rw [h₀,h₁,Nat.cast_mul,Nat.cast_ofNat] at h₂
  exact h₂
end
end MoranCount.Minor
end

-- A001101/MinorParams.lean
section
open Finset Real
namespace MoranCount.Minor
open Harmonic
noncomputable section

def short (X : ℕ) := len X / 100
def cutoff (X : ℕ) := 10^short X
def P (X : ℕ) := len X^10
def R (X : ℕ) := P X ^ 2
def mesh (X d : ℕ) := d * (cutoff X * cutoff X)
def Strong (X : ℕ) (y : ℂ) : Prop :=
  ‖y‖=1 ∧ decay y ≤ 1-(l X)^4/(20*len X)

variable {X d : ℕ} {y : ℂ}

lemma cutoff_pos (X : ℕ) : 0 < cutoff X := by unfold cutoff; positivity
lemma P_pos (X : ℕ) : 0 < P X := by have := len_pos X;unfold P;positivity
lemma R_eq (X : ℕ) : R X = len X^20 := by rw [R,P,← pow_mul]
lemma R_large (g : Good X) : 9*len X ≤ R X := by
  rw [R_eq]
  exact (Nat.mul_le_mul_right _ (show 9 ≤ len X by linarith [g.lenmin])).trans
    ((sq (len X)).ge.trans (Nat.pow_le_pow_right (len_pos _) (by decide)))

lemma short_big (g : Good X) : len X ≤ 200*(short X-1) := by
  have hl := g.logmin
  have hk : (1000:ℝ) ≤ len X := by
    have hh : u X ≤ len X := by rw [← u_four];exact le_self_pow₀ (u_ge _) (by decide)
    linarith [g.large,one_le_pow₀ (show 1 ≤ l X by linarith) (n:=7)]
  have h : 1000 ≤ len X := by exact_mod_cast hk
  unfold short
  omega

lemma R_small (g : Good X) : R X ≤ cutoff X := by
  suffices ((len X:ℝ)^20) ≤ (10:ℝ)^short X by
    rw [R_eq,cutoff]
    exact_mod_cast this
  have hk : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have hs : (len X:ℝ) ≤ 200 * short X := by
    exact_mod_cast (short_big g).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hl : 1000*l X^7 ≤ len X :=
    g.large.trans (by rw [← u_four];exact le_self_pow₀ (u_ge _) (by decide))
  have he : l X*8 ≤ l X^7 := by
    have h₁ : 1 ≤ l X := by linarith [g.logmin]
    nlinarith [g.logmin,pow_le_pow_right₀ h₁ (show 2 ≤ 7 by decide)]
  have ht : 1/2 ≤ Real.log 10 := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤10),Real.log_two_gt_d9]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  change 20*l X ≤ _
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (short X))]

lemma P_small (g : Good X) : P X ≤ cutoff X :=
  (show P X ≤ R X by rw [R];exact le_self_pow₀ (P_pos _) (by decide)).trans (R_small g)

lemma cutoff_power (g : Good X) : cutoff X^99 ≤ X := by
  rw [cutoff,← pow_mul]
  apply Nat.pow_le_of_le_log (by linarith [g.base] : X ≠ 0)
  have h := g.lenmin
  unfold short len at *
  omega

lemma cutoff_le (g : Good X) : cutoff X ≤ X :=
  (le_self_pow₀ (cutoff_pos X) (by decide : 99 ≠ 0)).trans (cutoff_power g)

lemma mesh_size (g : Good X) (hd : d ∈ centre X) :
    mesh X d ≤ cutoff X^3 := by
  have he : d ≤ 9*len X := (mem_Icc.mp (mem_filter.mp hd).1).2
  have hh := he.trans ((R_large g).trans (R_small g))
  rw [mesh,pow_succ',sq]
  exact Nat.mul_le_mul_right _ hh

lemma mesh_four (g : Good X) (hd : d ∈ centre X) :
    mesh X d ^ 4 ≤ 10^(24*short X) := by
  refine (Nat.pow_le_pow_left (mesh_size g hd) 4).trans ?_
  rw [← pow_mul,cutoff,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma mesh_error (g : Good X) (hd : d ∈ centre X) :
    mesh X d * 10^(2*(24*short X)) * P X ≤ X := by
  refine le_trans ?_ (cutoff_power g)
  have he : (10:ℕ)^(2*(24*short X)) = cutoff X^48 := by
    rw [cutoff,← pow_mul,show 2*(24*short X)=short X*48 by ring]
  rw [he]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (mesh_size g hd)) (P_small g)).trans ?_
  rw [← pow_add,← pow_succ]
  exact Nat.pow_le_pow_right (cutoff_pos X) (by decide)

lemma decay_paid (g : Good X) (hy : Strong X y) {k : ℕ} (hk : short X ≤ k) :
    (R X:ℝ)^12 * decay y^(k-1) ≤ 1 := by
  have h₀ := decay_pos hy.1
  have hp : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have h₁ : (len X:ℝ) ≤ 200*((k-1:ℕ):ℝ) := by
    exact_mod_cast (short_big g).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hk 1))
  have h₂ := hy.2.trans ((le_of_eq (show 1-(l X)^4/(20*len X) =
    -((l X)^4/(20*len X))+1 by ring)).trans (Real.add_one_le_exp _))
  have h₃ : 960000*l X ≤ (l X)^4 := by
    have hl := g.logmin
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hl 3
    nlinarith [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ l X)]
  have he : (R X:ℝ)^12 = Real.exp (240*l X) := by
    rw [R_eq,Nat.cast_pow,← pow_mul]
    rw [show (240:ℝ) = ↑(20*12:ℕ) by norm_num, Real.exp_nat_mul,l,Real.exp_log hp]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le h₂ _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff,mul_neg,← sub_eq_add_neg,
    sub_nonpos,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) (k-1))
  linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ l X by linarith [g.logmin])]

theorem all_blocks (g : Good X) (hy : Strong X y) (hd : d ∈ centre X) :
    AllBlocks y d (cutoff X) X (P X) := by
  intro m n hm hn hmn hratio
  have hR := R_large g
  have hs := R_small g
  have hl := g.lenmin
  have hd' : d ≤ R X := ((mem_Icc.mp (mem_filter.mp hd).1).2).trans hR
  have hp := (cutoff_pos X).trans_le hm
  have hq := (cutoff_pos X).trans_le hn
  have hr : 0 < R X := by omega
  let Z := m * R X^2
  have hz : 0 < Z := by unfold Z; positivity
  have hm' : m ≤ Z := Nat.le_mul_of_pos_right m (Nat.pow_pos hr (n:=2))
  let k := len Z
  have hk : short X ≤ k := (Nat.le_log_of_pow_le (by decide : 1 < 10)
    (hm.trans hm')).trans (Nat.le_succ _)
  have htop : Z < 10^(2*len X) := by
    have h₁ : m < 10^(len X+1) := by
      rw [pow_succ']
      linarith [(Nat.le_mul_of_pos_right m hq).trans hmn,pow_above X]
    have h₂ : R X^2 ≤ 10^(short X*2) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hs _
    exact ((Nat.mul_lt_mul_of_pos_right h₁ (Nat.pow_pos hr (n:=2))).trans_le
      (Nat.mul_le_mul_left _ h₂)).trans_le
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold short;omega))
  have hlk : k ≤ 2*len X := Nat.log_lt_of_lt_pow hz.ne' htop
  refine ⟨k,?_⟩
  change Params y m n (R X) k
  refine ⟨by omega,hs.trans hn,hratio.trans (Nat.mul_le_mul_right _ hd'),(pow_above Z).le,
      ?_,by omega,decay_paid g hy hk⟩
  have hh : 10^k ≤ 10*Z := by exact_mod_cast pow_below hz
  exact hh.trans (le_of_eq (by unfold Z;ring))
end
end MoranCount.Minor
end

-- A001101/MinorLambda.lean
section
open Real Finset
open ArithmeticFunction
namespace MoranCount.Minor
open Harmonic
noncomputable section

variable {X x d : ℕ} {y : ℂ}

lemma L_cap (X : ℕ) : L X ≤ 20*(len X:ℝ) := Vaughan.log_bound le_rfl

lemma cost_bound (g : Good X) (hy : Strong X y) (hd : d ∈ centre X) :
    ∑ v ∈ Icc 1 (mesh X d), cost y (24*short X) X v ≤
      20000*(len X:ℝ)^3*X/P X := by
  have hp : (0:ℝ) < P X := by exact_mod_cast P_pos X
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have h₀ : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by linarith [g.base])
  have h₁ : mesh X d ≤ X := (mesh_size g hd).trans
    ((Nat.pow_le_pow_right (cutoff_pos X) (by decide : 3 ≤ 99)).trans (cutoff_power g))
  have hl : L (mesh X d) ≤ 20*(len X:ℝ) := (L_mono h₁).trans (L_cap X)
  have hl' := L_pos (mesh X d)
  have h₂ : decay y^(24*short X-1) ≤ 1/(P X:ℝ) := by
    rw [le_div_iff₀ hp,mul_comm]
    have h₃ : P X ≤ R X^12 :=
      (le_self_pow₀ (P_pos X) (by decide : 2 ≠ 0)).trans
        (le_self_pow₀ (show 1 ≤ R X from (P_pos X).trans_le (le_self_pow₀ (P_pos X)
          (by decide : 2 ≠ 0))) (by decide : 12 ≠ 0))
    have hp' := decay_pos hy.1
    exact (mul_le_mul_of_nonneg_right (show (P X:ℝ) ≤ (R X:ℝ)^12 by exact_mod_cast h₃)
      (by positivity)).trans (decay_paid g hy (by omega))
  have hm : (mesh X d:ℝ)*10^(2*(24*short X)) ≤ (X:ℝ)/P X := by
    rw [le_div_iff₀ hp]
    exact_mod_cast mesh_error g hd
  have h₄ := decay_pos hy.1
  have h₅ : 1 + L (mesh X d)^3 ≤ 9000*(len X:ℝ)^3 := by
    linarith [pow_le_pow_left₀ hl'.le hl 3,one_le_pow₀ hk (n:=3)]
  refine (total_cost hy.1 (mesh_four g hd) X).trans ?_
  refine (add_le_add (mul_le_mul (mul_le_mul (show (X:ℝ)+1 ≤ 2*X by linarith) h₂
    (by positivity) (by positivity)) h₅ (by positivity) (by positivity)) hm).trans ?_
  field_simp
  linarith [one_le_pow₀ hk (n:=3)]

lemma small_head (g : Good X) (hx : x ≤ cutoff X) :
    x*Real.log x ≤ 20*(len X:ℝ)^5*X/P X := by
  have hp : (0:ℝ) < P X := by exact_mod_cast P_pos X
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hh : x*P X ≤ X := (Nat.mul_le_mul hx (P_small g)).trans
    ((sq (cutoff X)).ge.trans ((Nat.pow_le_pow_right (cutoff_pos X)
      (by decide : 2 ≤ 99)).trans (cutoff_power g)))
  have hx' : (x:ℝ) ≤ X/(P X:ℝ) := (le_div_iff₀ hp).mpr (by exact_mod_cast hh)
  have hl : Real.log x ≤ 20*(len X:ℝ)^5 := by
    linarith [Vaughan.log_len (hx.trans (cutoff_le g)),le_self_pow₀ hk (by decide : 5≠0)]
  exact (mul_le_mul hx' hl (Real.log_natCast_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem lambda_bound (g : Good X) (hy : Strong X y) (hd : d ∈ centre X) (hx : d*x ≤ X) :
    ‖∑ n ∈ Icc 1 x, (vonMangoldt n:ℂ) * y^S (d*n)‖ ≤
      100000000 * X / (len X:ℝ)^5 := by
  have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hp : (0:ℝ) < P X := by exact_mod_cast P_pos X
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hk' : (0:ℝ) < len X := by linarith
  have he : 100000000*(X:ℝ)/(len X:ℝ)^5 = 100000000*(len X:ℝ)^5*X/P X := by
    rw [P,Nat.cast_pow]; field_simp
  rw [he]
  rcases le_total x (cutoff X) with h|h
  · exact ((head hy.1 d x).trans (small_head g h)).trans (by gcongr;norm_num)
  have hb := high_bound hy.1 hd' (all_blocks g hy hd) (cutoff_pos _) h hx
  have hc := cost_bound g hy hd
  refine (lambda_cut hy.1 hd' hx h (cutoff_pos _) (24*short X)).trans ?_
  refine (add_le_add (add_le_add (small_head g le_rfl)
    (mul_le_mul_of_nonneg_left hc (by positivity))) hb).trans ?_
  have hl := L_pos X
  have h₁ := pow_le_pow_left₀ hl.le (L_cap X) 2
  have h₂ : 4*(len X:ℝ)*(30*L X^2*X/P X) ≤ 48000*(len X:ℝ)^5*X/P X := by
    refine le_trans (b:=4*(len X:ℝ)*(30*(20*(len X:ℝ))^2*X/P X)) (by gcongr) ?_
    rw [show 4*(len X:ℝ)*(30*(20*(len X:ℝ))^2*X/P X) = 48000*(len X:ℝ)^3*X/P X by ring]
    gcongr
    norm_num
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤8)) (by positivity))) h₂).trans ?_
  rw [show 20*(len X:ℝ)^5*X/P X+8*(20*(len X:ℝ))^2*(20000*(len X:ℝ)^3*X/P X)+
    48000*(len X:ℝ)^5*X/P X = 64048020*(len X:ℝ)^5*X/P X by ring]
  gcongr
  norm_num

theorem digit_prime_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, Good X → ∀ d ∈ centre X, ∀ y : ℂ, Strong X y →
      ‖∑ p ∈ range (X/d+1) with p.Prime, y^S (d*p)‖ ≤ C*X/(len X:ℝ)^5 := by
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hc (x : ℝ) : Chebyshev.psi x-Chebyshev.theta x ≤ |K| * √x :=
    (hK x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  refine ⟨2*(100000000+|K|),by positivity,?_⟩
  intro X g d hd y hy
  have hk : (0:ℝ)<len X := by exact_mod_cast len_pos X
  have hh (i : ℕ) : ‖y^S (d*i)‖=1 := by rw [norm_pow,hy.1,one_pow]
  have hl : (len X:ℝ)^5 ≤ √X := by
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul]
    exact_mod_cast (P_small g).trans (cutoff_le g)
  have hs : √(X:ℝ) ≤ X/(len X:ℝ)^5 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)).trans
      (Real.mul_self_sqrt (by positivity)).le
  refine (Vaughan.primes_of_lambda hh (by positivity) (abs_nonneg K) hc (Nat.div_le_self X d)
    (fun x hx => lambda_bound g hy hd ((Nat.mul_le_mul_left d hx).trans
      (Nat.mul_div_le _ _)))).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_of_eq (by ring))
end
end MoranCount.Minor
end

-- A001101/MinorFinal.lean
section
open Real Finset Filter
namespace MoranCount.Minor
open Harmonic
noncomputable section

def shiftedRoot (X j r : ℕ) := root X ^ j * ζ 9 ^ r

lemma shifted_strong {X j : ℕ} (hj : j ∈ minor X) (r : ℕ) :
    Strong X (shiftedRoot X j r) := by
  have h₉ : 0 < 9 := by decide
  have h₁ : ‖root X‖=1 := (root_primitive X).norm'_eq_one (modulus_pos X).ne'
  have h₂ : ‖shiftedRoot X j r‖=1 := by simp [shiftedRoot,norm_pow,h₁,ζ_norm h₉]
  refine ⟨h₂,minor_decay hj h₂ ?_⟩
  rw [shiftedRoot,mul_pow,pow_right_comm (ζ 9) r 9,(primitive h₉).pow_eq_one,one_pow,mul_one]

lemma shifted_sum (X j x d : ℕ) :
    (∑ r ∈ range 9, shiftedRoot X j r ^ S x / shiftedRoot X j r ^ d) =
      9 * (if x%9=d%9 then phase X d j x else 0) := by
  have he (r : ℕ) : shiftedRoot X j r ^ S x / shiftedRoot X j r ^ d =
      phase X d j x * (wave 9 r (S x) / wave 9 r d) := by
    rw [shiftedRoot,mul_pow,mul_pow,phase,div_pow,pow_right_comm (root X) (S x) j,
      pow_right_comm (root X) d j,div_mul_div_comm]
    rfl
  rw [sum_congr rfl (fun r _ => he r),← mul_sum,mod_nine,
    show S x%9=x%9 from (Nat.modEq_nine_digits_sum x).symm]
  split <;> ring

lemma filtered {X j d : ℕ} (hj : j ∈ minor X) {E : ℝ}
    (h : ∀ y : ℂ, Strong X y → ‖∑ p ∈ range (X/d+1) with p.Prime, y^S (d*p)‖ ≤ E) :
    ‖∑ p ∈ candidates X d, phase X d j (d*p)‖ ≤ E := by
  let s := (range (X/d+1)).filter Nat.Prime
  have hs : candidates X d = s.filter (fun p => d*p%9=d%9) := by rw [candidates,show s=_ from rfl,filter_filter]
  have he : (9:ℂ) * (∑ p ∈ candidates X d, phase X d j (d*p)) =
      ∑ r ∈ range 9, (∑ p ∈ s, shiftedRoot X j r ^ S (d*p)) / shiftedRoot X j r ^ d := by
    simp only [Finset.sum_div]
    rw [hs,sum_filter,mul_sum,sum_comm]
    exact sum_congr rfl (fun p _ => (shifted_sum _ _ _ _).symm)
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<9)).mp
  rw [show (9:ℝ) = ‖(9:ℂ)‖ by norm_num,← norm_mul,he]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _r ∈ range 9, E) ?_ (by simp))
  apply sum_le_sum
  intro r _
  have hy := shifted_strong hj r
  rw [norm_div,norm_pow,hy.1,one_pow,div_one]
  exact h _ hy

theorem minor_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, MinorFor primeSpectrum C X := by
  obtain ⟨C,hC,h⟩ := digit_prime_bound
  refine ⟨81*C,by positivity,?_⟩
  filter_upwards [eventually_good] with X g
  intro d hd j hj
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0 < X by linarith [g.base])
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hk' : (0:ℝ)<len X := by linarith
  have hu := u_pos X
  have hl : 1 ≤ l X := by linarith [g.logmin]
  have hs : scale X ≤ 81*(len X:ℝ)^2/X := by
    unfold scale
    exact div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ (Real.log_natCast_nonneg X) (Vaughan.log_len (le_refl X)) 2).trans
        (le_of_eq (by ring))) hx.le
  rw [primeSpectrum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (scale_nn X)]
  refine (mul_le_mul hs (filtered hj (h X g d hd)) (norm_nonneg _) (by positivity)).trans ?_
  have hh : u X ≤ len X := by rw [← u_four]; exact le_self_pow₀ (u_ge X) (by decide)
  refine le_trans (b:=81*C/(len X:ℝ)^3) (le_of_eq (by field_simp)) ?_
  exact div_le_div₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
    (by positivity) (pow_le_pow_left₀ hu.le hh _)
end
end MoranCount.Minor

namespace MoranCount

theorem moran_asymptotic : (type_of% @OMA.S_oeis_a001101.main) := by
  obtain ⟨C,hC,h⟩ := Minor.minor_estimate
  exact from_minor hC.le h
end MoranCount
end

theorem OMA.solution : type_of% @OMA.S_oeis_a001101.main :=
  MoranCount.moran_asymptotic
