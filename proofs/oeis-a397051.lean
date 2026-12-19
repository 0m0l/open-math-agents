import OMAStatements.S_oeis_a397051

-- Problem: A397051, primes in the decimal digit-sum sieve.
-- Credit: @wzwzwz9394
/- The proof compares digit sums over primes with the distribution over
   all integers, normalized separately in each residue class modulo 9.
   A two-dimensional sieve bounds the loss from pairs near the square
   root. The remaining central mass admits a comparison across lengths.
   Differences of cumulative prime counts give the required ratio.

   This file includes adapted sections (Apache 2.0) from
   https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5
   https://github.com/jyh/salt/tree/520c2ac8a6653427d746434001517b0e0d9d84f9
   with unused declarations omitted, explicit estimates and changes
   to imports, notation, attributes and proofs for this toolchain.
   The variable-frequency argument shares lemmas with our proof of
   A001101 (https://lefttosolve.com/r/110246). Background on digit sums:
   https://www.dmg.tuwien.ac.at/drmota/DMRcomp2.pdf
   The frequency grouping was inspired by the parity proof at
   https://github.com/lefttosolve2/open-math-agents/blob/691bc30d77ca1c749fffe7d0c127daec6f23e8a6/proofs/oeis-a397047.R1.H1.lean
   All required estimates are established in this file. -/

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

lemma eK_add (x y : ℝ) : eK (x + y) = eK x * eK y := by
  simp only [eK, ← Complex.exp_add]
  congr 1
  push_cast; ring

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

noncomputable def wK (s : ℝ) : ℂ := (1 - eK s)⁻¹

lemma wK_re (s : ℝ) (hs : Real.sin (π * s) ≠ 0) : (wK s).re = 1 / 2 := by
  rw [wK, Complex.inv_re, normSq_one_sub_eK, one_sub_eK_re]
  have : Real.sin (π * s) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp
  ring

lemma wK_im (s : ℝ) (hs : Real.sin (π * s) ≠ 0) :
    (wK s).im = Real.cos (π * s) / (2 * Real.sin (π * s)) := by
  rw [wK, Complex.inv_im, normSq_one_sub_eK, one_sub_eK_im]
  field_simp
  ring

lemma norm_wK (s : ℝ) : ‖wK s‖ = 1 / (2 * |Real.sin (π * s)|) := by
  rw [wK, norm_inv, norm_one_sub_eK, inv_eq_one_div]

lemma sin_pi_mul_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < Real.sin (π * s) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith only [h1, Real.pi_pos]

lemma sin_pi_mul_ge {δ s : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hs1 : δ ≤ s)
    (hs2 : s ≤ 1 - δ) : 2 * δ ≤ Real.sin (π * s) := by
  have hkey : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 2 * t ≤ Real.sin (π * t) := by
    intro t ht0 ht1
    have hj := Real.mul_le_sin (x := π * t) (by positivity) (by nlinarith [Real.pi_pos])
    have hid : 2 / π * (π * t) = 2 * t := by field_simp
    linarith [hid ▸ hj]
  by_cases h : s ≤ 1 / 2
  · exact le_trans (by linarith) (hkey s (by linarith) h)
  · replace h := not_le.mp h
    have hsym : Real.sin (π * s) = Real.sin (π * (1 - s)) := by
      rw [show π * (1 - s) = π - π * s by ring, Real.sin_pi_sub]
    rw [hsym]
    exact le_trans (by linarith) (hkey (1 - s) (by linarith) (by linarith))

lemma wK_im_antitone {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ < 1) :
    Real.cos (π * s₂) / (2 * Real.sin (π * s₂))
      ≤ Real.cos (π * s₁) / (2 * Real.sin (π * s₁)) := by
  have hs1 : 0 < Real.sin (π * s₁) := sin_pi_mul_pos h1 (lt_of_le_of_lt h12 h2)
  have hs2 : 0 < Real.sin (π * s₂) := sin_pi_mul_pos (lt_of_lt_of_le h1 h12) h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsin : 0 ≤ Real.sin (π * s₂ - π * s₁) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith only [h12, Real.pi_pos]
    · nlinarith only [h2, h12, h1, Real.pi_pos, mul_pos Real.pi_pos h1]
  rw [Real.sin_sub] at hsin
  linarith only [hsin]

lemma norm_eq_abs_im_of_re_eq_zero {z : ℂ} (h : z.re = 0) : ‖z‖ = |z.im| := by
  rw [Complex.norm_def, Complex.normSq_apply, h, zero_mul, zero_add, ← sq,
    Real.sqrt_sq_eq_abs]

lemma abel_range (C B : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range (N + 1), C k * (B k - B (k + 1))
      = C 0 * B 0 - C N * B (N + 1) + ∑ k ∈ range N, (C (k + 1) - C k) * B (k + 1) := by
  induction N with
  | zero => simp; ring
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

theorem kusmin_landau {f : ℕ → ℝ} {a b : ℕ} {δ : ℝ} {m : ℤ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hg_lb : ∀ n, a < n → n ≤ b → (m : ℝ) + δ ≤ f (n + 1) - f n)
    (hg_ub : ∀ n, a < n → n ≤ b → f (n + 1) - f n ≤ (m : ℝ) + 1 - δ)
    (hmono : ∀ n, a < n → n < b → f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) :
    ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖ ≤ 1 / δ := by
  rcases Nat.lt_or_ge a b with hab | hab
  ·
    set N : ℕ := b - a - 1 with hNdef
    have hbN : b = a + 1 + N := by omega

    have hIoc : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_Ico_eq_sum_range, show b + 1 - (a + 1) = N + 1 by omega]

    set σ : ℕ → ℝ := fun k => f (a + 1 + k + 1) - f (a + 1 + k) - (m : ℝ) with hσdef
    set B : ℕ → ℂ := fun k => eK (f (a + 1 + k)) with hBdef
    set W : ℕ → ℂ := fun k => wK (σ k) with hWdef

    have hσ_range : ∀ k, k ≤ N → δ ≤ σ k ∧ σ k ≤ 1 - δ := by
      intro k hk
      have h1 : a < a + 1 + k := by omega
      have h2 : a + 1 + k ≤ b := by omega
      have hlb := hg_lb (a + 1 + k) h1 h2
      have hub := hg_ub (a + 1 + k) h1 h2
      simp only [hσdef]; constructor <;> [linarith; linarith]
    have hsin_pos : ∀ k, k ≤ N → 0 < Real.sin (π * σ k) := by
      intro k hk
      obtain ⟨hl, hu⟩ := hσ_range k hk
      exact sin_pi_mul_pos (by linarith) (by linarith)
    have hsin_ge : ∀ k, k ≤ N → 2 * δ ≤ Real.sin (π * σ k) := by
      intro k hk
      obtain ⟨hl, hu⟩ := hσ_range k hk
      exact sin_pi_mul_ge hδ0 hδ hl hu
    have hσ_mono : ∀ k, k < N → σ k ≤ σ (k + 1) := by
      intro k hk
      have h1 : a < a + 1 + k := by omega
      have h2 : a + 1 + k < b := by omega
      have := hmono (a + 1 + k) h1 h2
      simp only [hσdef]
      have he : a + 1 + (k + 1) = a + 1 + k + 1 := by ring
      have he2 : a + 1 + k + 1 + 1 = a + 1 + k + 2 := by ring
      rw [he, he2]; linarith

    have hWre : ∀ k, k ≤ N → (W k).re = 1 / 2 := by
      intro k hk; simp only [hWdef]; exact wK_re _ (ne_of_gt (hsin_pos k hk))
    have hWim : ∀ k, k ≤ N →
        (W k).im = Real.cos (π * σ k) / (2 * Real.sin (π * σ k)) := by
      intro k hk; simp only [hWdef]; exact wK_im _ (ne_of_gt (hsin_pos k hk))
    have hWmono : ∀ k, k < N → (W (k + 1)).im ≤ (W k).im := by
      intro k hk
      rw [hWim (k + 1) (by omega), hWim k (by omega)]
      obtain ⟨hl, _⟩ := hσ_range k (by omega)
      obtain ⟨_, hu⟩ := hσ_range (k + 1) (by omega)
      exact wK_im_antitone (by linarith) (hσ_mono k hk) (by linarith)
    have hWimabs : ∀ k, k ≤ N → |(W k).im| ≤ 1 / (4 * δ) := by
      intro k hk
      have hs := hsin_pos k hk
      have hsg := hsin_ge k hk
      rw [hWim k hk, abs_div, abs_of_pos (mul_pos (by norm_num) hs)]
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hs) (by positivity)]
      have hcos : |Real.cos (π * σ k)| ≤ 1 := Real.abs_cos_le_one _
      linarith only [hsg,
          mul_le_mul_of_nonneg_right hcos (by positivity : (0 : ℝ) ≤ 4 * δ)]
    have hWnorm : ∀ k, k ≤ N → ‖W k‖ ≤ 1 / (4 * δ) := by
      intro k hk
      simp only [hWdef, norm_wK]
      have hs := hsin_pos k hk
      have hsg := hsin_ge k hk
      rw [abs_of_pos hs]
      apply one_div_le_one_div_of_le (by positivity)
      linarith

    have hid : ∀ k, k ≤ N → W k * (B k - B (k + 1)) = B k := by
      intro k hk
      have hne : 1 - eK (σ k) ≠ 0 := by
        intro hzero
        rw [← norm_eq_zero, norm_one_sub_eK] at hzero
        have hs := hsin_pos k hk
        have : |Real.sin (π * σ k)| = 0 := by linarith [abs_nonneg (Real.sin (π * σ k))]
        rw [abs_eq_zero] at this; linarith
      have hBrec : B (k + 1) = B k * eK (σ k) := by
        simp only [hBdef]
        rw [show f (a + 1 + (k + 1)) = f (a + 1 + k) + (σ k + (m : ℝ)) by
              simp only [hσdef]; ring]
        rw [eK_add, eK_add_intCast]
      rw [hBrec]
      have hfac : B k - B k * eK (σ k) = B k * (1 - eK (σ k)) := by ring
      rw [hfac]
      simp only [hWdef, wK]
      rw [mul_comm (B k) (1 - eK (σ k)), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

    have hsumeq : ∑ k ∈ Finset.range (N + 1), B k
        = ∑ k ∈ Finset.range (N + 1), W k * (B k - B (k + 1)) :=
      Finset.sum_congr rfl fun k hk => (hid k (by simpa using Finset.mem_range.mp hk)).symm
    have hBnorm : ∀ k, ‖B k‖ = 1 := fun k => by simp only [hBdef]; exact eK_norm _
    rw [hsumeq, abel_range W B N]

    have hvar : ∀ k, k < N → ‖W (k + 1) - W k‖ = (W k).im - (W (k + 1)).im := by
      intro k hk
      have hre : (W (k + 1) - W k).re = 0 := by
        rw [Complex.sub_re, hWre (k + 1) (by omega), hWre k (by omega)]; ring
      rw [norm_eq_abs_im_of_re_eq_zero hre, Complex.sub_im,
        abs_of_nonpos (by linarith [hWmono k hk])]; ring
    have hvarsum : ∑ k ∈ Finset.range N, ‖W (k + 1) - W k‖ = (W 0).im - (W N).im := by
      rw [Finset.sum_congr rfl fun k hk => hvar k (Finset.mem_range.mp hk)]
      exact Finset.sum_range_sub' (fun k => (W k).im) N
    calc ‖W 0 * B 0 - W N * B (N + 1)
              + ∑ k ∈ Finset.range N, (W (k + 1) - W k) * B (k + 1)‖
        ≤ ‖W 0 * B 0 - W N * B (N + 1)‖
            + ‖∑ k ∈ Finset.range N, (W (k + 1) - W k) * B (k + 1)‖ := norm_add_le _ _
      _ ≤ (‖W 0 * B 0‖ + ‖W N * B (N + 1)‖)
            + ∑ k ∈ Finset.range N, ‖(W (k + 1) - W k) * B (k + 1)‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = (‖W 0‖ + ‖W N‖) + ∑ k ∈ Finset.range N, ‖W (k + 1) - W k‖ := by
          simp only [norm_mul, hBnorm, mul_one]
      _ = (‖W 0‖ + ‖W N‖) + ((W 0).im - (W N).im) := by rw [hvarsum]
      _ ≤ (1 / (4 * δ) + 1 / (4 * δ)) + (1 / (4 * δ) + 1 / (4 * δ)) := by
          gcongr
          · exact hWnorm 0 (by omega)
          · exact hWnorm N (by omega)
          · have h0 := le_trans (le_abs_self (W 0).im) (hWimabs 0 (by omega))
            have hN := le_trans (neg_le_abs (W N).im) (hWimabs N (by omega))
            linarith
      _ = 1 / δ := by field_simp; ring
  ·
    rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity

end Salt.ExpSum
end

-- Salt/Salt/ExpSum/VdCorput2.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.ExpSum

open Real Finset

lemma step_accum {g : ℕ → ℝ} {a b : ℕ} {β : ℝ}
    (hstep : ∀ n, a < n → n < b → g (n + 1) - g n ≤ β)
    (p : ℕ) (hp : a < p) :
    ∀ q, p ≤ q → q ≤ b → g q - g p ≤ ((q : ℝ) - p) * β := by
  intro q hpq
  induction q, hpq using Nat.le_induction with
  | base => intro _; simp
  | succ q hpq ih =>
      intro hqb
      have h1 := ih (by omega)
      have h2 := hstep q (by omega) (by omega)
      have hexp : ((q + 1 : ℕ) : ℝ) - p = ((q : ℝ) - p) + 1 := by push_cast; ring
      rw [hexp, add_mul, one_mul]
      linarith

lemma fibre_is_interval {g : ℕ → ℝ} {a b : ℕ}
    (hmono : ∀ p q, a < p → p < q → q ≤ b → g p < g q) (u v : ℝ) :
    ∃ a' b' : ℕ, a ≤ a' ∧ b' ≤ b ∧
      (Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n ≤ v) = Finset.Ioc a' b' := by
  set T := (Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n ≤ v) with hTdef
  rcases T.eq_empty_or_nonempty with he | hne
  · exact ⟨a, 0, le_refl a, Nat.zero_le b, by rw [he, Finset.Ioc_eq_empty (by omega)]⟩
  · have hn0mem : T.min' hne ∈ T := T.min'_mem hne
    have hn1mem : T.max' hne ∈ T := T.max'_mem hne
    set n0 := T.min' hne with hn0def
    set n1 := T.max' hne with hn1def
    obtain ⟨hn0Ioc, hn0lb, hn0ub⟩ := Finset.mem_filter.mp hn0mem
    obtain ⟨hn1Ioc, hn1lb, hn1ub⟩ := Finset.mem_filter.mp hn1mem
    obtain ⟨ha0, hb0⟩ := Finset.mem_Ioc.mp hn0Ioc
    obtain ⟨ha1, hb1⟩ := Finset.mem_Ioc.mp hn1Ioc
    refine ⟨n0 - 1, n1, by omega, hb1, ?_⟩
    ext x
    simp only [Finset.mem_Ioc]
    constructor
    · intro hx
      have hx0 : n0 ≤ x := Finset.min'_le T x hx
      have hx1 : x ≤ n1 := Finset.le_max' T x hx
      omega
    · rintro ⟨hlt, hle⟩
      have hx0 : n0 ≤ x := by omega
      have hxa : a < x := by omega
      have hxb : x ≤ b := le_trans hle hb1
      have hgx_lb : u ≤ g x := by
        rcases eq_or_lt_of_le hx0 with h | h
        · rw [← h]; exact hn0lb
        · exact le_trans hn0lb (le_of_lt (hmono n0 x ha0 h hxb))
      have hgx_ub : g x ≤ v := by
        rcases eq_or_lt_of_le hle with h | h
        · rw [h]; exact hn1ub
        · exact le_trans (le_of_lt (hmono x n1 hxa h hb1)) hn1ub
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hxa, hxb⟩, hgx_lb, hgx_ub⟩

lemma count_window {g : ℕ → ℝ} {a b : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hacc : ∀ p q, a < p → p ≤ q → q ≤ b → ((q : ℝ) - p) * lam ≤ g q - g p)
    (u w : ℝ) (hw : 0 ≤ w) :
    (((Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n < u + w)).card : ℝ)
      ≤ w / lam + 1 := by
  set T := (Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n < u + w) with hTdef
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ w / lam := div_nonneg hw (le_of_lt hlam)
    linarith
  · have hn0mem : T.min' hne ∈ T := T.min'_mem hne
    have hn1mem : T.max' hne ∈ T := T.max'_mem hne
    set n0 := T.min' hne with hn0def
    set n1 := T.max' hne with hn1def
    obtain ⟨hn0Ioc, hn0lb, hn0ub⟩ := Finset.mem_filter.mp hn0mem
    obtain ⟨hn1Ioc, hn1lb, hn1ub⟩ := Finset.mem_filter.mp hn1mem
    obtain ⟨ha0, hb0⟩ := Finset.mem_Ioc.mp hn0Ioc
    obtain ⟨ha1, hb1⟩ := Finset.mem_Ioc.mp hn1Ioc
    have hn01 : n0 ≤ n1 := T.min'_le_max' hne
    have hsub : T ⊆ Finset.Icc n0 n1 := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨Finset.min'_le T x hx, Finset.le_max' T x hx⟩
    have hcard : T.card ≤ (Finset.Icc n0 n1).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcardR : (T.card : ℝ) ≤ (n1 : ℝ) - n0 + 1 := by
      calc (T.card : ℝ) ≤ ((n1 + 1 - n0 : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = (n1 : ℝ) - n0 + 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hspread : ((n1 : ℝ) - n0) * lam ≤ g n1 - g n0 := hacc n0 n1 ha0 hn01 hb1
    have hgdiff : g n1 - g n0 < w := by linarith
    have hn1n0 : (n1 : ℝ) - n0 ≤ w / lam := by
      rw [le_div_iff₀ hlam]; linarith
    linarith

theorem vdC_second_derivative {f : ℕ → ℝ} {a b : ℕ} {lam c : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hc : 1 ≤ c)
    (h2nd_lb : ∀ n, a < n → n < b →
        lam ≤ (f (n + 1 + 1) - f (n + 1)) - (f (n + 1) - f n))
    (h2nd_ub : ∀ n, a < n → n < b →
        (f (n + 1 + 1) - f (n + 1)) - (f (n + 1) - f n) ≤ c * lam) :
    ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
      ≤ 8 * (c * ((b : ℝ) - a) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  set g : ℕ → ℝ := fun n => f (n + 1) - f n with hgdef
  set δ := Real.sqrt lam with hδdef
  have hδpos : 0 < δ := Real.sqrt_pos.mpr hlam
  have hne : δ ≠ 0 := ne_of_gt hδpos

  have hstep_lb : ∀ n, a < n → n < b → lam ≤ g (n + 1) - g n := by
    intro n h1 h2; have := h2nd_lb n h1 h2; simpa only [hgdef] using this
  have hstep_ub : ∀ n, a < n → n < b → g (n + 1) - g n ≤ c * lam := by
    intro n h1 h2; have := h2nd_ub n h1 h2; simpa only [hgdef] using this

  have hacc_hi : ∀ p q, a < p → p ≤ q → q ≤ b → g q - g p ≤ ((q : ℝ) - p) * (c * lam) := by
    intro p q hp hpq hqb; exact step_accum hstep_ub p hp q hpq hqb
  have hacc_lo : ∀ p q, a < p → p ≤ q → q ≤ b → ((q : ℝ) - p) * lam ≤ g q - g p := by
    intro p q hp hpq hqb
    have hstep' : ∀ n, a < n → n < b → (fun m => -g m) (n + 1) - (fun m => -g m) n ≤ -lam := by
      intro n hn1 hn2; dsimp only; linarith [hstep_lb n hn1 hn2]
    have key : -g q - -g p ≤ ((q : ℝ) - p) * (-lam) :=
      step_accum (g := fun m => -g m) hstep' p hp q hpq hqb
    rw [mul_neg] at key; linarith
  have hstrictmono : ∀ p q, a < p → p < q → q ≤ b → g p < g q := by
    intro p q hp hpq hqb
    have h := hacc_lo p q hp (le_of_lt hpq) hqb
    have hpos : (0 : ℝ) < ((q : ℝ) - p) * lam := by
      apply mul_pos _ hlam
      have : (p : ℝ) < q := by exact_mod_cast hpq
      linarith
    linarith
  by_cases hsmall : lam ≤ 1 / 4
  ·
    have hδhalf : δ ≤ 1 / 2 := by
      rw [hδdef, show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hsmall
    have hδsq : lam = δ ^ 2 := by rw [hδdef]; exact (Real.sq_sqrt (le_of_lt hlam)).symm
    have hδlam : δ / lam = 1 / δ := by rw [hδsq, sq]; field_simp
    rcases eq_or_lt_of_le hab with hEq | haltb
    ·
      have hEq2 : b = a := hEq.symm
      subst hEq2
      rw [Finset.Ioc_self, Finset.sum_empty, norm_zero]
      simp only [sub_self, mul_zero, zero_mul, zero_add]
      positivity
    ·
      have hLpos : (0 : ℝ) < (b : ℝ) - a := by
        have : (a : ℝ) < b := by exact_mod_cast haltb
        linarith
      have hLnn : (0 : ℝ) ≤ (b : ℝ) - a := le_of_lt hLpos
      set φ : ℕ → ℤ := fun n => ⌊g n⌋ with hφdef
      set K := (Finset.Ioc a b).image φ with hKdef
      have hmaps : ∀ n ∈ Finset.Ioc a b, φ n ∈ K := fun n hn => Finset.mem_image_of_mem φ hn

      have hStep1 : ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
          ≤ ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => eK (f n))]
        exact norm_sum_le _ _

      have hfibre : ∀ k ∈ K,
          ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ ≤ 3 / δ + 2 := by
        intro k _
        set Fk := (Finset.Ioc a b).filter (fun n => φ n = k) with hFkdef
        set Gk := (Finset.Ioc a b).filter
          (fun n => (k : ℝ) + δ ≤ g n ∧ g n ≤ (k : ℝ) + 1 - δ) with hGkdef
        have hGsub : Gk ⊆ Fk := by
          intro n hn
          rw [hGkdef, Finset.mem_filter] at hn
          obtain ⟨hnIoc, hlb, hub⟩ := hn
          rw [hFkdef, Finset.mem_filter]
          refine ⟨hnIoc, ?_⟩
          rw [hφdef]
          exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        have hsplit : ∑ n ∈ Fk, eK (f n)
            = (∑ n ∈ Fk \ Gk, eK (f n)) + (∑ n ∈ Gk, eK (f n)) :=
          (Finset.sum_sdiff hGsub).symm
        rw [hsplit]
        refine le_trans (norm_add_le _ _) ?_

        have hgood : ‖∑ n ∈ Gk, eK (f n)‖ ≤ 1 / δ := by
          obtain ⟨a', b', ha', hb', hGeq⟩ :=
            fibre_is_interval hstrictmono ((k : ℝ) + δ) ((k : ℝ) + 1 - δ)
          have hGkeq : Gk = Finset.Ioc a' b' := by rw [hGkdef]; exact hGeq
          rw [hGkeq]
          apply kusmin_landau hδpos hδhalf
          · intro n hn1 hn2
            have hnmem : n ∈ Gk := by rw [hGkeq]; exact Finset.mem_Ioc.mpr ⟨hn1, hn2⟩
            rw [hGkdef, Finset.mem_filter] at hnmem
            exact hnmem.2.1
          · intro n hn1 hn2
            have hnmem : n ∈ Gk := by rw [hGkeq]; exact Finset.mem_Ioc.mpr ⟨hn1, hn2⟩
            rw [hGkdef, Finset.mem_filter] at hnmem
            exact hnmem.2.2
          · intro n hn1 hn2
            exact le_of_lt (hstrictmono n (n + 1) (by omega) (by omega) (by omega))

        have hbad : ‖∑ n ∈ Fk \ Gk, eK (f n)‖ ≤ 2 / δ + 2 := by
          have hcardbound : ((Fk \ Gk).card : ℝ) ≤ 2 / δ + 2 := by
            set Left := (Finset.Ioc a b).filter
              (fun n => (k : ℝ) ≤ g n ∧ g n < (k : ℝ) + δ) with hLeftdef
            set Right := (Finset.Ioc a b).filter
              (fun n => (k : ℝ) + 1 - δ ≤ g n ∧ g n < (k : ℝ) + 1 - δ + δ) with hRightdef
            have hsubLR : Fk \ Gk ⊆ Left ∪ Right := by
              intro n hn
              rw [Finset.mem_sdiff] at hn
              obtain ⟨hnFk, hnGk⟩ := hn
              rw [hFkdef, Finset.mem_filter] at hnFk
              obtain ⟨hnIoc, hφk⟩ := hnFk
              rw [hφdef] at hφk
              obtain ⟨hgk1, hgk2⟩ := Int.floor_eq_iff.mp hφk
              rw [hGkdef, Finset.mem_filter, not_and] at hnGk
              have hnotpred := hnGk hnIoc
              rw [not_and_or] at hnotpred
              rw [Finset.mem_union]
              rcases hnotpred with h | h
              · left
                rw [hLeftdef, Finset.mem_filter]
                rw [not_le] at h
                exact ⟨hnIoc, hgk1, h⟩
              · right
                rw [hRightdef, Finset.mem_filter]
                rw [not_le] at h
                refine ⟨hnIoc, le_of_lt h, ?_⟩
                have he : (k : ℝ) + 1 - δ + δ = (k : ℝ) + 1 := by ring
                rw [he]; exact hgk2
            have hcLR : (Fk \ Gk).card ≤ Left.card + Right.card :=
              le_trans (Finset.card_le_card hsubLR) (Finset.card_union_le Left Right)
            have hLeftC : (Left.card : ℝ) ≤ δ / lam + 1 :=
              count_window hlam hacc_lo (k : ℝ) δ (le_of_lt hδpos)
            have hRightC : (Right.card : ℝ) ≤ δ / lam + 1 :=
              count_window hlam hacc_lo ((k : ℝ) + 1 - δ) δ (le_of_lt hδpos)
            rw [hδlam] at hLeftC hRightC
            have hcast : ((Fk \ Gk).card : ℝ) ≤ (Left.card : ℝ) + (Right.card : ℝ) := by
              exact_mod_cast hcLR
            have hbridge : (2 : ℝ) / δ = 1 / δ + 1 / δ := by ring
            linarith [hcast, hLeftC, hRightC, hbridge]
          calc ‖∑ n ∈ Fk \ Gk, eK (f n)‖
              ≤ ∑ n ∈ Fk \ Gk, ‖eK (f n)‖ := norm_sum_le _ _
            _ = ∑ n ∈ Fk \ Gk, (1 : ℝ) := by simp [eK_norm]
            _ = ((Fk \ Gk).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ 2 / δ + 2 := hcardbound
        have hbridge : (3 : ℝ) / δ = 2 / δ + 1 / δ := by ring
        linarith [hgood, hbad, hbridge]

      have hStep2 : ∑ k ∈ K,
          ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖
          ≤ (K.card : ℝ) * (3 / δ + 2) := by
        calc ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖
            ≤ ∑ _k ∈ K, (3 / δ + 2) := Finset.sum_le_sum hfibre
          _ = (K.card : ℝ) * (3 / δ + 2) := by rw [Finset.sum_const, nsmul_eq_mul]

      have hKcard : (K.card : ℝ) ≤ c * lam * ((b : ℝ) - a) + 2 := by
        have hφmono : ∀ n ∈ Finset.Ioc a b, φ (a + 1) ≤ φ n ∧ φ n ≤ φ b := by
          intro n hn
          obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn
          simp only [hφdef]
          refine ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hna) with h | h
            · exact le_of_eq (congrArg g h)
            · exact le_of_lt (hstrictmono (a + 1) n (by omega) h hnb)
          · rcases eq_or_lt_of_le hnb with h | h
            · exact le_of_eq (congrArg g h)
            · exact le_of_lt (hstrictmono n b hna h (le_refl b))
        have hKsub : K ⊆ Finset.Icc (φ (a + 1)) (φ b) := by
          intro z hz
          rw [hKdef, Finset.mem_image] at hz
          obtain ⟨n, hn, rfl⟩ := hz
          rw [Finset.mem_Icc]
          exact hφmono n hn
        have hmemA : a + 1 ∈ Finset.Ioc a b :=
          Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have hφab : φ (a + 1) ≤ φ b := (hφmono (a + 1) hmemA).2
        have hcardZ : (K.card : ℤ) ≤ φ b + 1 - φ (a + 1) := by
          have h1 : K.card ≤ (Finset.Icc (φ (a + 1)) (φ b)).card := Finset.card_le_card hKsub
          have h2 : ((Finset.Icc (φ (a + 1)) (φ b)).card : ℤ) = φ b + 1 - φ (a + 1) := by
            rw [Int.card_Icc, Int.toNat_of_nonneg (show (0 : ℤ) ≤ φ b + 1 - φ (a + 1) by omega)]
          calc (K.card : ℤ) ≤ ((Finset.Icc (φ (a + 1)) (φ b)).card : ℤ) := by exact_mod_cast h1
            _ = φ b + 1 - φ (a + 1) := h2
        have hKR : (K.card : ℝ) ≤ (φ b : ℝ) + 1 - (φ (a + 1) : ℝ) := by
          calc (K.card : ℝ) = ((K.card : ℤ) : ℝ) := by push_cast; ring
            _ ≤ ((φ b + 1 - φ (a + 1) : ℤ) : ℝ) := by exact_mod_cast hcardZ
            _ = (φ b : ℝ) + 1 - (φ (a + 1) : ℝ) := by push_cast; ring
        have hfb : (φ b : ℝ) ≤ g b := by rw [hφdef]; exact Int.floor_le (g b)
        have hfa : g (a + 1) - 1 < (φ (a + 1) : ℝ) := by
          rw [hφdef]; exact Int.sub_one_lt_floor (g (a + 1))
        have hgub := hacc_hi (a + 1) b (by omega) (by omega) (le_refl b)
        have hclam : (0 : ℝ) ≤ c * lam := mul_nonneg (by linarith) (le_of_lt hlam)
        have hgub2 : g b - g (a + 1) ≤ c * lam * ((b : ℝ) - a) := by
          have hstep : ((b : ℝ) - (a + 1)) * (c * lam) ≤ c * lam * ((b : ℝ) - a) := by
            linarith only [hclam]
          push_cast at hgub
          linarith [hgub, hstep]
        linarith [hKR, hfb, hfa, hgub2]

      have hfinal : (K.card : ℝ) * (3 / δ + 2) ≤ 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := by
        have hcleared : (c * lam * ((b : ℝ) - a) + 2) * (3 + 2 * δ)
            ≤ 8 * (c * ((b : ℝ) - a) * δ) * δ + 8 := by
          rw [hδsq]
          linarith only
              [hδhalf, mul_nonneg
              (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c) hLnn) (sq_nonneg δ))
              (by linarith : (0 : ℝ) ≤ 5 - 2 * δ)]
        have e1 : (c * lam * ((b : ℝ) - a) + 2) * (3 / δ + 2)
            = ((c * lam * ((b : ℝ) - a) + 2) * (3 + 2 * δ)) / δ := by field_simp
        have e2 : 8 * (c * ((b : ℝ) - a) * δ + 1 / δ)
            = (8 * (c * ((b : ℝ) - a) * δ) * δ + 8) / δ := by field_simp
        calc (K.card : ℝ) * (3 / δ + 2)
            ≤ (c * lam * ((b : ℝ) - a) + 2) * (3 / δ + 2) :=
              mul_le_mul_of_nonneg_right hKcard (by positivity)
          _ = ((c * lam * ((b : ℝ) - a) + 2) * (3 + 2 * δ)) / δ := e1
          _ ≤ (8 * (c * ((b : ℝ) - a) * δ) * δ + 8) / δ :=
              (div_le_div_iff_of_pos_right hδpos).mpr hcleared
          _ = 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := e2.symm
      calc ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
          ≤ ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ := hStep1
        _ ≤ (K.card : ℝ) * (3 / δ + 2) := hStep2
        _ ≤ 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := hfinal
  ·
    have hbig : (1 : ℝ) / 4 < lam := not_le.mp hsmall
    have hδhalf : (1 : ℝ) / 2 < δ := by
      rw [hδdef, show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) hbig
    have hL : (0 : ℝ) ≤ (b : ℝ) - a := by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    have hnorm : ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖ ≤ (b : ℝ) - a := by
      calc ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
          ≤ ∑ n ∈ Finset.Ioc a b, ‖eK (f n)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ioc a b, (1 : ℝ) := by simp [eK_norm]
        _ = ((Finset.Ioc a b).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (b : ℝ) - a := by rw [Nat.card_Ioc, Nat.cast_sub hab]
    have hcδ : (1 : ℝ) / 2 ≤ c * δ := by
      linarith only [hδhalf, mul_nonneg (sub_nonneg.mpr hc) (le_of_lt hδpos)]
    have hbound : (b : ℝ) - a ≤ 8 * (c * ((b : ℝ) - a) * δ) := by
      linarith only [hL, mul_nonneg hL (by linarith [hcδ] : (0 : ℝ) ≤ c * δ - 1 / 2)]
    have h1δ : (0 : ℝ) ≤ 1 / δ := by positivity
    calc ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖ ≤ (b : ℝ) - a := hnorm
      _ ≤ 8 * (c * ((b : ℝ) - a) * δ) := hbound
      _ ≤ 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := by linarith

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

-- A001101/Fibres.lean
section
open Finset
namespace MoranCount

def S (u : ℕ) := (Nat.digits 10 u).sum

def width (X : ℕ) := 9 * (Nat.log 10 X + 1)

lemma digit_bound {u X : ℕ} (hu : u ≤ X) : S u ≤ width X := by
  by_cases h : u = 0
  · simp [S,h]
  have h₀ := (Nat.digits 10 u).sum_le_card_nsmul 9 (fun _ ha =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) ha))
  rw [Nat.length_digits _ _ (by decide) h, smul_eq_mul, mul_comm] at h₀
  exact h₀.trans (Nat.mul_le_mul_left 9 (Nat.add_le_add_right (Nat.log_mono_right hu) 1))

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

lemma ref_le (X : ℕ) : refSize X ≤ X := Nat.mul_div_le X 9

end
end MoranCount
end

-- A001101/Moments.lean
section
open Finset Real
namespace MoranCount
noncomputable section

def dev (k d : ℕ) : ℝ := 2*(d : ℝ) - 9*(k : ℝ)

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

end
end MoranCount
end

-- A001101/Tails.lean
section
open Finset Filter Real Topology
namespace MoranCount
noncomputable section

def len (X : ℕ) := Nat.log 10 X + 1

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

lemma coeff_pos : 0 < coeff := by
  have : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold coeff
  positivity

theorem lenR_tendsto : Tendsto (fun X => (len X : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp len_tendsto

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

def spectralFor (gap : ℕ → ℕ → ℕ → ℂ) (X d : ℕ) : ℝ :=
  (∑ j ∈ range (modulus X), ‖gap X d j‖) / modulus X

variable {gap : ℕ → ℕ → ℕ → ℂ}

end
end MoranCount
end

-- A001101/Balanced.lean
section
open Finset Real Filter Topology
namespace MoranCount
noncomputable section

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

end
end MoranCount.Decimal

namespace MoranCount
open Decimal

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

end
end MoranCount.Harmonic
end

-- A001101/DigitSample.lean
section

open Finset Real
namespace MoranCount.Harmonic
noncomputable section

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

end
end MoranCount.Harmonic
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

end
end MoranCount.Minor

namespace MoranCount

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
end
end MoranCount.AP
end
-- A397051/Transfer.lean
section

open Filter OMA.S_oeis_a397051
namespace A397051Transfer

private theorem digit_bounds (x : ℕ) :
    (Nat.digits 10 x).sum ≤ x ∧ (x ≠ 0 → 0 < (Nat.digits 10 x).sum) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · simp [h]
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < x), List.sum_cons]
    have := ih (x / 10) (by omega)
    omega

def allowed (T : Set ℕ) (k : ℕ) : Prop := 0 < k ∧ ∀ d ∈ T, ¬ d ∣ k

theorem sieve_iff {T : Set ℕ} (hT : IsSieve T) {x : ℕ} (hx : 10 ≤ x) :
    x ∈ T ↔ allowed T (Nat.digits 10 x).sum := by
  have hsum : (Nat.digits 10 x).sum < x := by
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < x), List.sum_cons]
    have := digit_bounds (x / 10)
    omega
  have hp := (digit_bounds x).2 (by omega)
  rw [hT x]
  constructor
  · exact fun h => ⟨hp, fun d hd dvd => h.2 d hd
        (lt_of_le_of_lt (Nat.le_of_dvd hp dvd) hsum) dvd⟩
  · exact fun h => ⟨by omega, fun d hd _ => h.2 d hd⟩

def cumulativeSet (T : Set ℕ) (n : ℕ) : Set ℕ :=
  {p | p ∈ T ∧ p.Prime ∧ p < 10 ^ n}

noncomputable def P (T : Set ℕ) (n : ℕ) : ℝ := (cumulativeSet T n).ncard

theorem count_identity (T : Set ℕ) (n : ℕ) :
    (cnt T (n+1) : ℝ) = P T (n+1) - P T n := by
  let V := {p : ℕ | p ∈ T ∧ p.Prime ∧ (Nat.digits 10 p).length = n + 1}
  have fin (m : ℕ) : (cumulativeSet T m).Finite :=
    (Set.finite_Iio (10 ^ m : ℕ)).subset fun _ h => h.2.2
  have eq : cumulativeSet T (n+1) = cumulativeSet T n ∪ V := by
    ext p
    simp only [cumulativeSet, V, Set.mem_ofPred_eq, Set.mem_union,
      ← Nat.digits_length_le_iff (by decide : 1 < 10)]
    grind
  have disj : Disjoint (cumulativeSet T n) V := by
    apply Set.disjoint_left.mpr
    intro p hp hv
    have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr hp.2.2
    rw [hv.2.2] at hl
    omega
  have fv : V.Finite := (fin (n+1)).subset (by rw [eq]; exact Set.subset_union_right)
  change (V.ncard : ℝ) = _
  unfold P
  rw [eq, Set.ncard_union_eq disj (fin n) fv, Nat.cast_add]
  ring

private theorem ratio_calc (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ((z/y)*(y/x)-y/x)/(y/x-1) = (z-y)/(y-x) := by
  rw [div_mul_div_cancel₀ hy, ← sub_div, div_sub_one hx,
    div_div_div_cancel_right₀ hx]

theorem from_cumulative
    (h : ∀ T : Set ℕ, IsSieve T →
      (∀ᶠ n in atTop, 0 < P T n) ∧
      Tendsto (fun n => P T (n+1) / P T n) atTop (nhds 10)) :
    (type_of% @OMA.S_oeis_a397051.main) := by
  intro T hT
  obtain ⟨hp, hr⟩ := h T hT
  have hs := hr.comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have ht := ((hs.mul hr).sub hr).div (hr.sub hc) (by norm_num)
  norm_num at ht
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine ht.congr' ?_
  filter_upwards [hp, (tendsto_add_atTop_nat 1).eventually hp] with n h0 h1
  change ((P T (n+1+1) / P T (n+1)) * (P T (n+1) / P T n) - P T (n+1) / P T n) /
    (P T (n+1) / P T n - 1) = (cnt T (n+1+1) : ℝ) / cnt T (n+1)
  rw [count_identity, count_identity]
  exact ratio_calc _ _ _ h0.ne' h1.ne'

end A397051Transfer
end

-- A397051/Moment.lean
section

open Finset Real
namespace A397051Transfer
noncomputable section

def ds (m : ℕ) := (Nat.digits 10 m).sum
def centered (n k : ℕ) : ℝ := 2 * (k : ℝ) - 9 * n

private lemma ds_step (m d : ℕ) (hd : d < 10) : ds (10 * m + d) = ds m + d := by
  by_cases h : d ≠ 0 ∨ m ≠ 0
  · unfold ds
    rw [Nat.add_comm, Nat.digits_add 10 (by decide) _ _ hd h, List.sum_cons, Nat.add_comm]
  push Not at h
  simp [h.1,h.2]

private lemma range_split (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ range (10 * N), f m =
    ∑ m ∈ range N, ∑ d ∈ range 10, f (10 * m + d) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, sum_range_add, ih, Finset.sum_range_succ _ N]

private lemma one_digit {t : ℝ} (ht : 9 * |t| ≤ 1) :
    ∑ d ∈ range 10, exp (t * (2 * (d : ℝ) - 9)) ≤ 10 * exp (81 * t^2) := by
  have h : ∀ d ∈ range 10, exp (t * (2 * (d : ℝ) - 9)) ≤
      1 + t * (2 * (d : ℝ) - 9) + 81 * t^2 := by
    intro d hd
    have hd' : (d : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hd)
    have h₁ : |2*(d:ℝ)-9| ≤ 9 := abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) d])
    have h₂ : |t * (2*(d:ℝ)-9)| ≤ 9 * |t| := by
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
    have h₃ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h₂.trans ht))).2
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs, mul_pow 9, sq_abs] at h₄
    linarith
  refine (Finset.sum_le_sum h).trans ?_
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_sub_distrib]
  have hd : ∑ i ∈ range 10, (i:ℝ) = 45 := by norm_num [Finset.sum_range_succ]
  rw [hd]
  norm_num
  linarith [Real.add_one_le_exp (81 * t^2)]

theorem digit_mgf (n : ℕ) {t : ℝ} (ht : 9 * |t| ≤ 1) :
    ∑ m ∈ range (10 ^ n), exp (t * centered n (ds m)) ≤
    (10 : ℝ)^n * exp (n * (81 * t^2)) := by
  induction n with
  | zero => simp [ds,centered]
  | succ n ih =>
    rw [pow_succ',range_split]
    calc
      _ = ∑ m ∈ range (10 ^ n), exp (t * centered n (ds m)) *
            ∑ d ∈ range 10, exp (t * (2 * (d : ℝ) - 9)) := by
        refine sum_congr rfl ?_
        intro m _
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro d hd
        rw [ds_step _ _ (mem_range.mp hd), ← Real.exp_add]
        unfold centered
        push_cast
        ring_nf
      _ ≤ ((10:ℝ)^n * exp (n * (81 * t^2))) * (10 * exp (81*t^2)) := by
        rw [← sum_mul]
        exact mul_le_mul ih (one_digit ht) (by positivity) (by positivity)
      _ = _ := by
        rw [pow_succ, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
        ring

theorem tail_bound (n : ℕ) (U : Finset ℕ) {w t : ℝ} (ht : 0 ≤ t) (ht' : 9 * t ≤ 1)
    (hr : U ⊆ range (10^n)) (hw : ∀ m ∈ U, w ≤ |centered n (ds m)|) :
    (U.card:ℝ) ≤ 2 * 10^n * exp (n * (81*t^2) - t*w) := by
  have H (m : ℕ) (hm : m ∈ U) :
      exp (t*w) ≤ exp (t * centered n (ds m)) + exp (-t * centered n (ds m)) := by
    rcases le_abs.mp (hw m hm) with h|h
    · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)) (exp_pos _).le
    · apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [neg_mul, ← mul_neg]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
  have sums := (sum_le_sum H).trans (sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => by positivity))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at sums
  have hi := digit_mgf n (t:=t) (by rwa [abs_of_nonneg ht])
  have lo := digit_mgf n (t:=-t) (by rwa [abs_neg, abs_of_nonneg ht])
  rw [neg_sq] at lo
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  linarith
end
end A397051Transfer
end

-- A397051/Slices.lean
section
open Filter Finset Real OMA.S_oeis_a397051
namespace A397051Transfer
noncomputable section
open scoped Classical

theorem allowed_coprime {T : Set ℕ} (hT : IsSieve T) {k : ℕ} (hk : allowed T k) :
    Nat.Coprime k 9 := by
  have h3 : 3 ∈ T := by
    rw [hT 3]
    refine ⟨by decide, fun j hj hj3 => ?_⟩
    have := ((hT j).mp hj).1
    have : j = 2 := by omega
    subst j
    decide
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr (hk.2 3 h3)).symm.pow_right 2

def band (T : Set ℕ) (n : ℕ) (w : ℝ) : Finset ℕ :=
  (range (5*n+1)).filter fun k => allowed T k ∧ |centered n k| ≤ w

theorem mem_band {T : Set ℕ} {n k : ℕ} {w : ℝ} (hw : w ≤ n) :
    k ∈ band T n w ↔ allowed T k ∧ |centered n k| ≤ w := by
  simp only [band,mem_filter,mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  have : (k:ℝ) ≤ 5 * n := by
    have u := (abs_le.mp h.2).2
    unfold centered at u
    linarith
  exact Nat.lt_succ_of_le (by exact_mod_cast this)

theorem band_card (T : Set ℕ) (n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ((band T n w).card : ℝ) ≤ w + 1 := by
  by_cases he : (band T n w).Nonempty
  · let a := (band T n w).min' he
    let b := (band T n w).max' he
    have ha : a ∈ band T n w := min'_mem _ he
    have hb : b ∈ band T n w := max'_mem _ he
    have hab : a ≤ b := le_max' _ _ ha
    have hsub : band T n w ⊆ Icc a b := fun x hx =>
      mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hc' : (band T n w).card + a ≤ b + 1 := by omega
    have hd : ((band T n w).card:ℝ) + a ≤ (b:ℝ) + 1 := by exact_mod_cast hc'
    have h₁ := (abs_le.mp (mem_filter.mp ha).2.2).1
    have h₂ := (abs_le.mp (mem_filter.mp hb).2.2).2
    unfold centered at h₁ h₂
    linarith
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp
    linarith

def primeSlice (m k : ℕ) : ℝ :=
  (((range (10^m)).filter fun p => p.Prime ∧ ds p = k).card : ℝ)

def selected (T : Set ℕ) (m : ℕ) : Finset ℕ :=
  (range (10^m)).filter fun p => p ∈ T ∧ p.Prime

theorem selected_count (T : Set ℕ) (m : ℕ) : ((selected T m).card : ℝ) = P T m := by
  have eq : cumulativeSet T m = ↑(selected T m) := by
    ext p
    simp only [selected,cumulativeSet,Set.mem_ofPred_eq,mem_coe,mem_filter,mem_range]
    tauto
  rw [P,eq,Set.ncard_coe_finset]

def inside (T : Set ℕ) (m : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (selected T m).filter fun p => ds p ∈ A

theorem slice_sum {T : Set ℕ} (hT : IsSieve T) (m : ℕ) (A : Finset ℕ)
    (hA : ∀ k ∈ A, allowed T k) :
    ∑ k ∈ A, primeSlice m k = ((inside T m A).card : ℝ) := by
  have hf := sum_fiberwise_of_maps_to
    (s:=inside T m A) (t:=A) (g:=ds) (fun _ hp => (mem_filter.mp hp).2) (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hf
  refine Eq.trans ?_ hf
  apply sum_congr rfl
  intro k hk
  have eq : ((range (10^m)).filter fun p => p.Prime ∧ ds p = k) =
      (inside T m A).filter fun p => ds p = k := by
    ext p
    simp only [inside,selected,mem_filter]
    refine ⟨fun ⟨hr,hp,hd⟩ => ⟨⟨⟨hr,?_,hp⟩,hd ▸ hk⟩,hd⟩,
      fun ⟨⟨⟨hr,_,hp⟩,_⟩,hd⟩ => ⟨hr,hp,hd⟩⟩
    exact (hT p).mpr ⟨hp.two_le,fun d hd' _ => by
        change ¬ d ∣ ds p
        rw [hd]
        exact (hA k hk).2 d hd'⟩
  rw [primeSlice,eq]

theorem band_error {T : Set ℕ} (hT : IsSieve T) {m n : ℕ} {w r t : ℝ}
    (hw : w ≤ n) (hcover : ∀ k, |centered m k| < r → |centered n k| ≤ w)
    (ht : 0 ≤ t) (ht' : 9*t ≤ 1) :
    |P T m - ∑ k ∈ band T n w, primeSlice m k| ≤
    10 + 2 * 10^m * exp (m * (81*t^2) - t*r) := by
  let A := band T n w
  let V := (selected T m).filter fun p => ds p ∉ A
  let U := V.filter fun p => 10 ≤ p
  have hr : U ⊆ range (10^m) := fun _ hp =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hu : ∀ p ∈ U, r ≤ |centered m (ds p)| := by
    intro p hp
    obtain ⟨hv,hl⟩ := mem_filter.mp hp
    obtain ⟨hs,hnot⟩ := mem_filter.mp hv
    have ha := (sieve_iff hT hl).mp (mem_filter.mp hs).2.1
    by_contra! hlt
    exact hnot ((mem_band hw).mpr ⟨ha,hcover _ hlt⟩)
  have hs : V ⊆ range 10 ∪ U := by
    intro p hp
    by_cases h : 10 ≤ p
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have hcard := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hcard
  have hc : (V.card:ℝ) ≤ 10 + (U.card:ℝ) := by exact_mod_cast hcard
  have hc' : (inside T m A).card + V.card = (selected T m).card :=
    card_filter_add_card_filter_not _
  have he : ((inside T m A).card:ℝ) + (V.card:ℝ) = P T m := by
    rw [← selected_count]
    exact_mod_cast hc'
  rw [slice_sum hT _ _ (fun _ hk => (mem_filter.mp hk).2.1), ← he, add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg _)]
  exact hc.trans (by gcongr; exact tail_bound m U ht ht' hr hu)
end
end A397051Transfer
end

-- A397051/Gaussian.lean
section
open Filter Finset Real OMA.S_oeis_a397051
namespace A397051Transfer
noncomputable section
open scoped Classical

def u (n : ℕ) : ℝ := (n:ℝ) ^ (1/16 : ℝ)
lemma u_pow (n : ℕ) : u n ^ 16 = n := by
  unfold u
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem u_tendsto : Tendsto u atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp tendsto_natCast_atTop_atTop

def CentralMass (T : Set ℕ) : Prop :=
  ∀ᶠ n in atTop, u n ^ 6 ≤ ((band T n (5 * u n ^ 8)).card:ℝ)

end
end A397051Transfer
end

-- A397051/Tail.lean
section
open Filter Finset Real OMA.S_oeis_a397051
namespace A397051Transfer
noncomputable section

theorem exp_tail_small :
    ∀ᶠ n in atTop, 8 * u n ^ 32 * exp (-(u n / 4)) ≤ 1 := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 32).comp
    (u_tendsto.atTop_div_const (by norm_num : (0:ℝ) < 4))).const_mul (8 * (4:ℝ)^32)
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hn
  change 8 * (4:ℝ)^32 * ((u n / 4)^32 * exp (-(u n / 4))) ≤ 1 at hn
  convert hn using 1
  ring

end
end A397051Transfer
end

-- A397051/SieveCount.lean
section
open Filter Finset Real OMA.S_oeis_a397051
namespace A397051Transfer
noncomputable section
open scoped Classical

def recip (D : Finset ℕ) := ∑ d ∈ D, 1 / (d:ℝ)
def budget (y : ℕ) := 1 + ∑ k ∈ Icc 2 y, 1 / (k:ℝ)
private def potential (D : Finset ℕ) (i : ℕ) := ∑ d ∈ D, 1 / ((max i d : ℕ) : ℝ)

private lemma potential_step (D : Finset ℕ) (i : ℕ) :
    potential D i - potential D (i+1) =
    ((D.filter (· ≤ i)).card:ℝ) * (1/(i:ℝ) - 1/((i+1:ℕ):ℝ)) := by
  unfold potential
  rw [← sum_sub_distrib]
  let c := 1/(i:ℝ) - 1/((i+1:ℕ):ℝ)
  calc
    _ = ∑ d ∈ D, if d ≤ i then c else 0 := by
      apply sum_congr rfl
      intro d _
      by_cases hd : d ≤ i
      · simp only [if_pos hd, max_eq_left hd,max_eq_left (Nat.le_succ_of_le hd),c]
      · have he : i+1 ≤ d := by omega
        simp only [if_neg hd,max_eq_right he,max_eq_right (Nat.le_of_succ_le he),sub_self]
    _ = _ := by rw [← sum_filter, sum_const,nsmul_eq_mul]

theorem recip_bound {D : Finset ℕ} {y : ℕ} (hy : 1 ≤ y)
    (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ y)
    {A : ℝ} (hc : ∀ i : ℕ, 1 ≤ i → i ≤ y →
        ((D.filter (· ≤ i)).card:ℝ) ≤ A*i) :
    recip D ≤ A * budget y := by
  have aux : ∀ m : ℕ, 1 ≤ m → m ≤ y →
      potential D 1 ≤ potential D m + A * ∑ k ∈ Icc 2 m, 1/(k:ℝ) := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      intro hiy
      have ih' := ih (by omega)
      have hip : (0:ℝ) < i := by exact_mod_cast hi
      have hpos : 0 ≤ 1/(i:ℝ) - 1/((i+1:ℕ):ℝ) := by
        apply sub_nonneg.mpr
        exact one_div_le_one_div_of_le hip (by push_cast; linarith)
      have step : potential D i - potential D (i+1) ≤ A * (1/((i+1:ℕ):ℝ)) := by
        rw [potential_step]
        apply le_trans (mul_le_mul_of_nonneg_right (hc i hi (by omega)) hpos)
        push_cast
        apply le_of_eq
        field_simp
        ring
      rw [sum_Icc_succ_top (by omega : 2 ≤ i+1)]
      linarith only [step,ih']
  have e1 : potential D 1 = recip D := by
    exact sum_congr rfl (fun d hd => by rw [max_eq_right (hD d hd).1])
  have ey : potential D y ≤ A := by
    have c := hc y hy le_rfl
    rw [filter_true_of_mem (fun d hd => (hD d hd).2)] at c
    have hpos : (0:ℝ) < y := by exact_mod_cast hy
    calc
      _ = ∑ _ ∈ D, 1/(y:ℝ) :=
        sum_congr rfl (fun d hd => by rw [max_eq_left (hD d hd).2])
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hpos]
        exact c
  unfold budget
  rw [← e1]
  linarith only [ey,aux y hy le_rfl]

def Rough (z m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p

theorem rough_of_dvd {z k d : ℕ} (hk : Rough z k) (hd : d ∣ k) : Rough z d :=
  ⟨Nat.pos_of_dvd_of_pos hd hk.1,fun p hp h => hk.2 p hp (dvd_trans h hd)⟩

def short (n : ℕ) : Finset ℕ :=
  (range (5*n+1)).filter fun k => 0 < k ∧ |centered n k| ≤ 5 * u n^8
def pool (n z : ℕ) : Finset ℕ := (short n).filter (Rough z)
def small (z y : ℕ) : Finset ℕ := (Icc 1 y).filter (Rough z)
def fibre (n z d : ℕ) : Finset ℕ :=
  (range (5*n+1)).filter fun b => Rough z b ∧ d*b ∈ short n
def marked (T : Set ℕ) (D : Finset ℕ) : Finset ℕ := D.filter (· ∈ T)
def middle (n z y : ℕ) : Finset ℕ :=
  (pool n z).filter fun k => ∃ a b : ℕ, y < a ∧ y < b ∧ k = a*b
def cover (D : Finset ℕ) (f : ℕ → Finset ℕ) : Finset ℕ :=
  D.biUnion fun d => (f d).image (d * ·)

theorem cover_bound {D : Finset ℕ} {f : ℕ → Finset ℕ} {C : ℝ}
    (h : ∀ d ∈ D, ((f d).card:ℝ) ≤ C / d) :
    ((cover D f).card:ℝ) ≤ C * recip D := by
  have s : (cover D f).card ≤ ∑ d ∈ D, (f d).card :=
    card_biUnion_le.trans (sum_le_sum (fun d _ => card_image_le))
  have s' : ((cover D f).card:ℝ) ≤ ∑ d ∈ D, ((f d).card:ℝ) := by exact_mod_cast s
  apply s'.trans
  unfold recip
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  simpa only [← mul_div_assoc,mul_one] using h d hd

theorem split_bad (T : Set ℕ) (n z y : ℕ) :
    pool n z ⊆ band T n (5 * u n ^ 8) ∪ middle n z y ∪
      cover (marked T (small z y)) (fibre n z) ∪
      cover (small z y) (fun b => marked T (fibre n z b)) := by
  intro k hk
  obtain ⟨hJ,hr⟩ := mem_filter.mp hk
  obtain ⟨hk5,hk0,hw⟩ := mem_filter.mp hJ
  by_cases h : allowed T k
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hk5,h,hw⟩)))
  have bad : ¬ ∀ d ∈ T, ¬ d ∣ k := fun a => h ⟨hk0,a⟩
  push Not at bad
  obtain ⟨d,hT,b,rfl⟩ := bad
  have hd := rough_of_dvd hr (dvd_mul_right d b)
  have hb := rough_of_dvd hr (dvd_mul_left b d)
  have hd' := Nat.le_of_dvd hk0 (dvd_mul_right d b)
  have hb' := Nat.le_of_dvd hk0 (dvd_mul_left b d)
  by_cases hy : d ≤ y
  · apply mem_union_left
    apply mem_union_right
    refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd.1,hy⟩,hd⟩,hT⟩,?_⟩
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_range.mpr
      (lt_of_le_of_lt hb' (mem_range.mp hk5)),hb,hJ⟩,rfl⟩
  by_cases hy' : b ≤ y
  · apply mem_union_right
    refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.1,hy'⟩,hb⟩,?_⟩
    rw [mul_comm d b] at hJ
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (lt_of_le_of_lt hd' (mem_range.mp hk5)),hd,hJ⟩,hT⟩,mul_comm _ _⟩
  exact mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_filter.mpr ⟨hk,d,b,by omega,by omega,rfl⟩)))
end
end A397051Transfer
end

-- A397051/SieveBridge.lean
section
open Filter Finset Real OMA.S_oeis_a397051
namespace A397051Transfer
noncomputable section
open scoped Classical

def Thin (D : Finset ℕ) (y : ℕ) (K : ℝ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ y →
    ((D.filter (· ≤ i)).card:ℝ) * budget y ≤ K * i

lemma budget_pos (y : ℕ) : 0 < budget y := by
  unfold budget
  positivity

theorem thin_recip {D : Finset ℕ} {y : ℕ} {K : ℝ}
    (hy : 1 ≤ y) (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ y)
    (hc : Thin D y K) : recip D ≤ K := by
  have hp := budget_pos y
  have h : ∀ i : ℕ, 1 ≤ i → i ≤ y →
       ((D.filter (· ≤ i)).card:ℝ) ≤ K/budget y*i := by
    intro i hi hi'
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact hc i hi hi'
  simpa only [div_mul_cancel₀ _ hp.ne'] using recip_bound hy hD h

structure RoughEstimates (T : Set ℕ) (n z y : ℕ) (Q K : ℝ) : Prop where
  y_pos : 1 ≤ y
  K_pos : 0 < K
  Q_large : u n ^ 6 ≤ Q
  pool_lower : 4 * Q ≤ ((pool n z).card:ℝ)
  middle_upper : ((middle n z y).card:ℝ) ≤ Q
  small_upper : Thin ((small z y).erase 1) y (K - 1)
  marked_upper : Thin (marked T (small z y)) y (1/K)
  fibre_upper : ∀ d ∈ small z y, ((fibre n z d).card:ℝ) ≤ Q * K / d
  marked_fibre : ∀ d ∈ small z y, ((marked T (fibre n z d)).card:ℝ) ≤ Q / K / d

theorem mass_of_rough {T : Set ℕ} {n z y : ℕ} {Q K : ℝ}
    (h : RoughEstimates T n z y Q K) :
    u n ^ 6 ≤ ((band T n (5*u n^8)).card:ℝ) := by
  let D := small z y
  let E := marked T D
  let A := band T n (5*u n^8)
  let B := middle n z y
  let C := cover E (fibre n z)
  let F := cover D (fun d => marked T (fibre n z d))
  have hK := h.K_pos
  have hQ : 0 ≤ Q := le_trans (by positivity) h.Q_large
  have hd : ∀ d ∈ D, 1 ≤ d ∧ d ≤ y :=
    fun d hi => mem_Icc.mp (mem_filter.mp hi).1
  have he : E ⊆ D := filter_subset _ _
  have hD : recip D ≤ K := by
    have hu := thin_recip (D:=D.erase 1) h.y_pos
      (fun d hi => hd d (mem_of_mem_erase hi)) h.small_upper
    have h1 : 1 ∈ D := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,h.y_pos⟩,Nat.one_pos,?_⟩
      intro p hp hdv
      exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one hdv))
    have he1 : recip (D.erase 1) + 1 = recip D := by
      simpa only [recip,Nat.cast_one,div_one] using
        (Finset.sum_erase_add _ (fun d : ℕ => 1/(d:ℝ)) h1)
    linarith only [he1,hu]
  have hE := thin_recip (D:=E) h.y_pos (fun d hi => hd _ (he hi)) h.marked_upper
  have hC : (C.card:ℝ) ≤ Q := by
    calc
      _ ≤ Q * K * recip E := cover_bound (fun d hi => h.fibre_upper d (he hi))
      _ ≤ Q * K * (1 / K) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = Q := by field_simp
  have hF : (F.card:ℝ) ≤ Q := by
    calc
      _ ≤ Q / K * recip D := cover_bound h.marked_fibre
      _ ≤ Q / K * K := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = Q := div_mul_cancel₀ _ hK.ne'
  have hs : (pool n z).card ≤ A.card + B.card + C.card + F.card := by
    have h₀ : (pool n z).card ≤ (A ∪ B ∪ C ∪ F).card :=
      card_le_card (split_bad T n z y)
    have h₁ := card_union_le A B
    have h₂ := card_union_le (A ∪ B) C
    have h₃ := card_union_le (A ∪ B ∪ C) F
    omega
  have hs' : ((pool n z).card:ℝ) ≤ (A.card:ℝ) + B.card + C.card + F.card := by
    exact_mod_cast hs
  have hm : (B.card:ℝ) ≤ Q := h.middle_upper
  change _ ≤ (A.card:ℝ)
  linarith only [hs',hC,hF,h.pool_lower,hm,h.Q_large]

end
end A397051Transfer
end

-- A397051/Hyperbola.lean
section

open Real Finset Salt.ExpSum
namespace A397051Transfer
noncomputable section

theorem reciprocal_difference (Y : ℝ) {m : ℕ} (hm : 0 < m) :
    (Y/((m+1+1:ℕ):ℝ) - Y/((m+1:ℕ):ℝ)) -
      (Y/((m+1:ℕ):ℝ) - Y/(m:ℝ)) =
    2*Y / ((m:ℝ) * ((m:ℝ)+1) * ((m:ℝ)+2)) := by
  have h : (0:ℝ)< m := by exact_mod_cast hm
  push_cast
  rw [show (m:ℝ)+1+1=(m:ℝ)+2 by ring]
  field_simp
  ring

end
end A397051Transfer
end

-- A397051/PairBound.lean
section

open Finset Real
namespace A397051Transfer
noncomputable section

def phase (x : ℝ) : ℂ := Real.fourierChar x

@[simp] theorem phase_zero : phase 0 = 1 := by
  simp [phase,AddChar.map_zero_eq_one]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,AddChar.map_add_eq_mul]

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Circle.norm_coe _

theorem phase_one_iff (x : ℝ) : phase x = 1 ↔ ∃ k : ℤ, x = k := by
  rw [phase,Circle.coe_eq_one,Real.fourierChar_apply',Circle.exp_eq_one]
  constructor
  · rintro ⟨k,hk⟩
    rw [mul_comm (k:ℝ)] at hk
    exact ⟨k,mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hk⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,mul_comm _ _⟩

def delta (x : ℝ) : ℝ := ‖1 - phase x‖
theorem delta_nonneg (x : ℝ) : 0 ≤ delta x := norm_nonneg _

theorem delta_two (x : ℝ) : delta x ≤ 2 := by
  unfold delta
  simpa [one_add_one_eq_two] using norm_sub_le (1:ℂ) (phase x)

theorem delta_diff (x y : ℝ) : delta (x-y) ≤ delta x + delta y := by
  have he : (1 - phase (x-y)) * phase y = phase y - phase x := by
    rw [sub_mul,one_mul,←phase_add,sub_add_cancel]
  unfold delta
  calc
    _ = ‖(1-phase (x-y)) * phase y‖ := by rw [norm_mul,phase_norm,mul_one]
    _ = ‖phase y - phase x‖ := by rw [he]
    _ ≤ ‖phase y-1‖ + ‖1-phase x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [norm_sub_rev (phase y),add_comm]

theorem delta_nat (x : ℝ) (n : ℕ) : delta ((n:ℝ)*x) ≤ n * delta x := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    have h' := delta_diff ((n:ℝ)*x) (-x)
    have he : delta (-x) ≤ delta x := by
      simpa [show delta 0 = 0 by simp [delta]] using delta_diff 0 x
    rw [show (n:ℝ)*x - -x = ((n:ℝ)+1)*x by ring] at h'
    push_cast
    linarith only [he,h',ih]

def kernel10 (x : ℝ) : ℂ := ∑ d ∈ range 10, phase (x*d)

theorem kernel_loss (x : ℝ) : ‖kernel10 x‖ ≤ 10 - delta x ^ 2 / 4 := by
  have hpar := parallelogram_law_with_norm ℝ (1:ℂ) (phase x)
  rw [norm_one,phase_norm] at hpar
  have hsmall : ‖1 + phase x‖ ≤ 2 - delta x ^ 2 / 4 := by
    unfold delta
    linarith only [hpar,sq_nonneg (‖1 + phase x‖ - 2)]
  have hrest : ‖∑ i ∈ range 8, phase (x*((2+i:ℕ):ℝ))‖ ≤ 8 :=
    (norm_sum_le _ _).trans (by simp)
  unfold kernel10
  rw [show (10:ℕ)=2+8 by decide,sum_range_add]
  have hfirst : ∑ d ∈ range 2, phase (x*d) = 1 + phase x := by
    simp [Finset.sum_range_succ]
  rw [hfirst]
  exact (norm_add_le _ _).trans (by linarith only [hsmall,hrest])

theorem kernel_le (x : ℝ) : ‖kernel10 x‖ ≤ 10 :=
  (kernel_loss x).trans (by linarith only [sq_nonneg (delta x)])

def contraction (θ : ℝ) : ℝ := 1 - delta (9*θ)^2/16000

theorem contraction_pos (θ : ℝ) : 0 < contraction θ := by
  unfold contraction
  nlinarith [delta_nonneg (9*θ),delta_two (9*θ)]

theorem contraction_lt_one {θ : ℝ} (hθ : ¬ ∃ k : ℤ, 9*θ=k) :
    contraction θ < 1 := by
  have hn : phase (9*θ) ≠ 1 := mt (phase_one_iff _).mp hθ
  have hd : 0 < delta (9*θ) := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  unfold contraction
  linarith [sq_pos_of_pos hd]

theorem kernel_pair (θ t : ℝ) :
    ‖kernel10 (θ+t)‖ * ‖kernel10 (θ+10*t)‖ ≤ 100 * contraction θ := by
  let a := θ+t
  let b := θ+10*t
  have hd : delta (9*θ) ≤ 10 * delta a + delta b := by
    have h := delta_diff (10*a) b
    rw [show 10*a-b=9*θ by unfold a b; ring] at h
    have hn : delta (10*a) ≤ 10 * delta a := by
      simpa using delta_nat a 10
    exact h.trans (by gcongr)
  have hd' := pow_le_pow_left₀ (delta_nonneg _) hd 2
  have h₁ := mul_le_mul_of_nonneg_left (kernel_le b) (norm_nonneg (kernel10 a))
  have h₂ := mul_le_mul_of_nonneg_right (kernel_le a) (norm_nonneg (kernel10 b))
  change ‖kernel10 a‖ * ‖kernel10 b‖ ≤ _
  unfold contraction
  linarith only [hd',sq_nonneg (10 * delta a - delta b),sq_nonneg (delta b),
    kernel_loss a,kernel_loss b,h₁,h₂]
end
end A397051Transfer
end

-- A397051/Block.lean
section
open Finset Real Filter
namespace A397051Transfer
noncomputable section

def block (h w : ℕ) (θ t : ℝ) : ℂ :=
  ∑ m ∈ range (10^h), phase (θ * ds (10^h*w + m) + t * (10^h*w + m : ℕ))

private lemma decade (f : ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ range (10*N), f m = ∑ m ∈ range N, ∑ d ∈ range 10, f (10*m+d) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ,sum_range_add,ih,Finset.sum_range_succ _ N]

private lemma last_digit (m d : ℕ) (hd : d < 10) : ds (10*m+d) = ds m + d := by
  by_cases h : d ≠ 0 ∨ m ≠ 0
  · unfold ds
    rw [Nat.add_comm,Nat.digits_add 10 (by decide) _ _ hd h,List.sum_cons,Nat.add_comm]
  push Not at h
  simp [h.1,h.2]

theorem block_zero (w : ℕ) (θ t : ℝ) :
    block 0 w θ t = phase (θ * ds w + t * w) := by simp [block]

theorem block_step (h w : ℕ) (θ t : ℝ) :
    block (h+1) w θ t = block h w θ (10*t) * kernel10 (θ+t) := by
  unfold block kernel10
  rw [pow_succ',decade,sum_mul]
  refine sum_congr rfl ?_
  intro m _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro d hd
  rw [show 10 * 10^h * w + (10*m+d) = 10*(10^h*w+m)+d by ring,
    last_digit _ _ (mem_range.mp hd),← phase_add]
  push_cast
  congr 1
  ring

theorem block_product (h w : ℕ) (θ t : ℝ) :
    block h w θ t =
      phase (θ*ds w + (10:ℝ)^h*t*w) *
        ∏ i ∈ range h, kernel10 (θ + (10:ℝ)^i*t) := by
  induction h generalizing t with
  | zero => simp [block_zero]
  | succ h ih =>
    rw [block_step,ih,prod_range_succ']
    simp_rw [pow_succ, mul_assoc]
    simp

theorem block_halves (h w : ℕ) (θ t : ℝ) :
    block (h+h) w θ t = phase (θ*ds w + (10:ℝ)^(h+h)*t*w) *
      (block h 0 θ t * block h 0 θ ((10:ℝ)^h*t)) := by
  rw [block_product,block_product,block_product,prod_range_add]
  simp only [Nat.cast_zero,mul_zero,add_zero,ds,Nat.digits_zero,List.sum_nil,phase_zero,
    one_mul,pow_add]
  congr 2
  apply prod_congr rfl
  intro i _
  congr 1
  ring

theorem block_bound (h w : ℕ) (θ t : ℝ) :
    ‖block h w θ t‖ ≤ (10:ℝ)^h * contraction θ ^ (h/2) := by
  induction h using Nat.strong_induction_on generalizing t with
  | h h ih =>
    match h with
    | 0 => simp [block_zero]
    | 1 =>
      rw [block_step,block_zero,norm_mul,phase_norm,one_mul]
      simpa using kernel_le (θ+t)
    | k+2 =>
      rw [block_step,block_step,norm_mul,norm_mul,mul_assoc]
      have hb := ih k (by omega) (10*(10*t))
      have hpair := kernel_pair θ t
      rw [mul_comm ‖kernel10 (θ+10*t)‖]
      refine (mul_le_mul hb hpair (by positivity)
        (mul_nonneg (by positivity) (pow_nonneg (contraction_pos θ).le _))).trans ?_
      rw [show (k+2)/2 = k/2 + 1 by omega,pow_add,pow_succ (contraction θ)]
      exact le_of_eq (by ring)

theorem block_even_bound (h w : ℕ) (θ t : ℝ) :
    ‖block (h+h) w θ t‖ / (10:ℝ)^(h+h) ≤ contraction θ ^ h := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  simpa only [show (h+h)/2=h by omega] using block_bound (h+h) w θ t

end
end A397051Transfer
end

-- A397051/DigitalSaving.lean
section
open Filter Finset Real
namespace A397051Transfer
noncomputable section

theorem phase_pow (x : ℝ) (n : ℕ) : phase x ^ n = phase (x*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,phase_add]

lemma digit_resonance {θ : ℝ} (hθ : ∃ k : ℤ, 9*θ = k) (t : ℝ) (m : ℕ) :
    phase (θ*ds m + t*m) = phase ((θ+t)*m) := by
  obtain ⟨k,hk⟩ := hθ
  obtain ⟨b,hb⟩ := (Nat.modEq_nine_digits_sum m).dvd
  have he : (ds m:ℝ) - m = 9*b := by unfold ds; exact_mod_cast hb
  have hphase : phase ((θ*ds m+t*m)-(θ+t)*m) = 1 := by
    apply (phase_one_iff _).mpr
    refine ⟨k*b,?_⟩
    push_cast
    rw [← hk]
    linarith only [congrArg (fun y : ℝ => θ*y) he]
  have hh := congrArg (fun z : ℂ => z * phase ((θ+t)*m)) hphase
  simpa only [←phase_add,sub_add_cancel,one_mul] using hh

theorem resonant_geom {θ : ℝ} (hθ : ∃ k : ℤ, 9*θ = k) (t : ℝ) (h w : ℕ) :
    block h w θ t = phase ((θ+t)*(10^h*w : ℕ)) *
      ∑ j ∈ range (10^h), phase (θ+t)^j := by
  unfold block
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro m _
  rw [digit_resonance hθ,phase_pow,Nat.cast_add,mul_add,phase_add]

theorem resonant_bound {θ t : ℝ} (hθ : ∃ k : ℤ, 9*θ = k)
    (hne : ¬ ∃ k : ℤ, θ+t = k) {r : ℕ} (hr : 0 < r) (hper : ∃ a : ℤ, t*r = a)
    (h w : ℕ) : ‖block h w θ t‖ ≤ 9 * (r:ℝ) := by
  have hu : phase (θ+t) ≠ 1 := mt (phase_one_iff _).mp hne
  rw [resonant_geom hθ,norm_mul,phase_norm,one_mul]
  have hp : phase (θ+t)^(9*r) = 1 := by
    rw [phase_pow,phase_one_iff]
    obtain ⟨a,ha⟩ := hper
    obtain ⟨b,hb⟩ := hθ
    refine ⟨b*r + 9*a,?_⟩
    push_cast
    rw [← hb,← ha]
    ring
  rw [geom_sum_eq hu,pow_eq_pow_mod (10^h) hp,← geom_sum_eq hu]
  have hr' : (0:ℕ)<9*r := by omega
  apply le_trans (norm_sum_le _ _)
  simp only [norm_pow,phase_norm,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt (10^h) hr').le
end
end A397051Transfer
end

-- A397051/SmallDenominator.lean
section
open Finset Filter Real
namespace A397051Transfer
noncomputable section

theorem no_cancel {θ t : ℝ} {r : ℕ} (hr : r.Coprime 9)
    (hθ : ∃ k : ℤ, 9*θ = k) (ht : ∃ k : ℤ, t*r = k)
    (hn : ¬ ((∃ k : ℤ, θ = k) ∧ ∃ k : ℤ, t = k)) :
    ¬ ∃ k : ℤ, θ+t = k := by
  rintro ⟨k,hk⟩
  obtain ⟨a,ha⟩ := hθ
  obtain ⟨b,hb⟩ := ht
  have h9 : t*9 = ↑(9*k-a : ℤ) := by push_cast; linarith
  have hbez : (1:ℝ) = (r:ℝ)*↑(Nat.gcdA r 9) + 9*↑(Nat.gcdB r 9) := by
    have h := Nat.gcd_eq_gcd_ab r 9
    rw [hr.gcd_eq_one] at h
    exact_mod_cast h
  let q := b * Nat.gcdA r 9 + (9*k-a) * Nat.gcdB r 9
  have hq : t = (q:ℝ) := by
    unfold q
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul (9*k-a),←hb,←h9]
    linear_combination t * hbez
  apply hn
  refine ⟨⟨k-q,?_⟩,⟨q,hq⟩⟩
  rw [Int.cast_sub]
  linarith only [hk,hq]

theorem small_denominator (θ : ℝ) (A B : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ (r w : ℕ) (t : ℝ), 0 < r → r ≤ h^B → r.Coprime 9 →
      (∃ a : ℤ, t*r = a) → (¬ ((∃ k : ℤ, θ=k) ∧ ∃ k : ℤ, t=k)) →
      (h:ℝ)^A * ‖block (h+h) w θ t‖ ≤ (10:ℝ)^(h+h) := by
  by_cases he : ∃ k : ℤ, 9*θ = k
  · have hz := (tendsto_pow_const_mul_const_pow_of_lt_one (A+B)
        (by norm_num : (0:ℝ) ≤ (100:ℝ)⁻¹) (by norm_num)).const_mul 9
    rw [mul_zero] at hz
    filter_upwards [hz.eventually_le_const (by norm_num : (0:ℝ) < 1)] with h hh
    intro r w t hr hsmall h9 ht hn
    have hs := resonant_bound he (no_cancel h9 he ht hn) hr ht (h+h) w
    have hs' : (r:ℝ) ≤ (h:ℝ)^B := by exact_mod_cast hsmall
    change 9 * ((h:ℝ)^(A+B) * (100⁻¹:ℝ)^h) ≤ 1 at hh
    rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hh
    calc
      _ ≤ (h:ℝ)^A * (9 * (h:ℝ)^B) := mul_le_mul_of_nonneg_left
          (hs.trans (by gcongr)) (by positivity)
      _ = 9 * (h:ℝ)^(A+B) := by rw [pow_add]; ring
      _ ≤ (100:ℝ)^h := hh
      _ = _ := by rw [show (100:ℝ)=10^2 by norm_num,← pow_mul,two_mul]
  · have hz := tendsto_pow_const_mul_const_pow_of_lt_one A
      (contraction_pos θ).le (contraction_lt_one he)
    filter_upwards [hz.eventually_le_const (by norm_num : (0:ℝ)<1)] with h hh
    intro r w t _ _ _ _ _
    have hu := (div_le_iff₀ (by positivity : 0 < (10:ℝ)^(h+h))).mp
      (block_even_bound h w θ t)
    calc
      _ ≤ (h:ℝ)^A * (contraction θ ^ h * 10 ^ (h+h)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hh

theorem fixed_modulus_small (Q A B : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ j ∈ range Q, ∀ (r w : ℕ) (t : ℝ),
      0 < r → r ≤ h^B → r.Coprime 9 → (∃ a : ℤ, t*r = a) →
      (¬ ((∃ k : ℤ, (j:ℝ)/Q=k) ∧ ∃ k : ℤ, t=k)) →
      (h:ℝ)^A * ‖block (h+h) w (j/Q) t‖ ≤ (10:ℝ)^(h+h) := by
  apply (Finset.eventually_all (range Q)).mpr
  intro j _
  exact small_denominator ((j:ℝ)/Q) A B
end
end A397051Transfer
end

-- A397051/SmallSum.lean
section
open Finset Filter Real
namespace A397051Transfer
noncomputable section

private lemma integral_fraction {a b : ℕ} (hab : a < b)
    (he : ∃ k : ℤ, (a:ℝ)/b = k) : a = 0 := by
  obtain ⟨k,hk⟩ := he
  have hb : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0<b)
  have hk₁ : 0 ≤ (k:ℝ) := by rw [←hk]; positivity
  have hk₂ : (k:ℝ) < 1 := by
    rw [←hk,div_lt_one hb]
    exact_mod_cast hab
  have h₁ : (0:ℤ) ≤ k := by exact_mod_cast hk₁
  have h₂ : k < (1:ℤ) := by exact_mod_cast hk₂
  rw [show k=0 by omega,Int.cast_zero,div_eq_iff hb.ne',zero_mul] at hk
  exact_mod_cast hk

def smallPairs (h B j : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (h^B) ×ˢ range (h^B)).filter
    (fun ra => ra.2 < ra.1 ∧ ra.1.Coprime 9 ∧ (j ≠ 0 ∨ ra.2 ≠ 0))

theorem small_sum (Q A B : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ j ∈ range Q, ∀ w : ℕ,
      (h:ℝ)^A * (harmonic (10^(h+h)):ℝ) *
       ∑ ra ∈ smallPairs h B j, ‖block (h+h) w (j/Q) (ra.2/ra.1)‖ ≤
      (1+2*log 10) * (10:ℝ)^(h+h) := by
  filter_upwards [fixed_modulus_small Q (A+1+2*B) B,eventually_ge_atTop 1] with h hs hh
  intro j hj w
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h0 : 0 < (h:ℝ) := by linarith
  let S := smallPairs h B j
  let f := fun ra : ℕ × ℕ => ‖block (h+h) w (j/Q) (ra.2/ra.1)‖
  have hc : S.card ≤ h^(2*B) := by
    apply (card_filter_le _ _).trans
    rw [card_product,card_range,Nat.card_Icc, two_mul,pow_add]
    simp
  have hsum : (h:ℝ)^(A+1+2*B) * ∑ ra ∈ S, f ra ≤
      (h:ℝ)^(2*B) * (10:ℝ)^(h+h) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ S, (10:ℝ)^(h+h) := by
        apply sum_le_sum
        rintro ⟨r,a⟩ hmem
        obtain ⟨hr,har,h9,hne⟩ := mem_filter.mp hmem
        obtain ⟨hr1,hr2⟩ := mem_Icc.mp (mem_product.mp hr).1
        have hr' : (0:ℝ)<r := by exact_mod_cast hr1
        apply hs j hj r w (a/(r:ℝ)) hr1 hr2 h9
        · exact ⟨a,by rw [div_mul_cancel₀ _ hr'.ne']; norm_cast⟩
        · rintro ⟨hj',ha'⟩
          exact hne.elim (fun h => h (integral_fraction (mem_range.mp hj) hj'))
            (fun h => h (integral_fraction har ha'))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  rw [pow_add,mul_right_comm] at hsum
  have hs' := le_of_mul_le_mul_left (show (h:ℝ)^(2*B) *
      ((h:ℝ)^(A+1) * ∑ ra ∈ S, f ra) ≤ (h:ℝ)^(2*B) * (10:ℝ)^(h+h) from
      (by rw [mul_comm ((h:ℝ)^(2*B))]; exact hsum))
      (by positivity : (0:ℝ) < (h:ℝ)^(2*B))
  have H : (harmonic (10^(h+h)):ℝ) ≤ (1+2*log 10)*h := by
    have hH := harmonic_le_one_add_log (10^(h+h))
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add] at hH
    linarith
  change (h:ℝ)^A * (harmonic (10^(h+h)):ℝ) * (∑ ra ∈ S, f ra) ≤ _
  have hf : 0 ≤ ∑ ra ∈ S, f ra := sum_nonneg (fun _ _ => norm_nonneg _)
  have hL := log_pos (by norm_num : (1:ℝ)<10)
  calc
    _ ≤ (h:ℝ)^A * ((1+2*log 10)*h) * (∑ ra ∈ S, f ra) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity)) hf
    _ = (1+2*log 10) * ((h:ℝ)^(A+1) * ∑ ra ∈ S, f ra) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs' (by positivity)
end
end A397051Transfer
end

-- A397051/FiniteBessel.lean
section

open Finset Real
open scoped ComplexConjugate
namespace A397051Transfer
noncomputable section
variable {ι κ : Type*}

private theorem cauchy_card (A : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ A, f i)^2 ≤ (A.card:ℝ) * ∑ i ∈ A, f i ^ 2 := by
  simpa using (sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) f)

theorem energy_repr (A : Finset ι) (f : ι → ℂ) :
    ∑ i ∈ A, ‖f i‖^2 = ‖∑ i ∈ A, f i * conj (f i)‖ := by
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_sum,
    Complex.norm_real]
  exact (Real.norm_of_nonneg (by positivity)).symm

theorem gram_bound [DecidableEq ι] {A : Finset ι} {V : Finset κ}
    (F : ι → κ → ℂ) (b : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hgram : ∀ i ∈ A, ∀ j ∈ A, ‖∑ m ∈ V, F i m * conj (F j m)‖ ≤
      B + if i=j then (V.card:ℝ) else 0) :
    ∑ m ∈ V, ‖∑ i ∈ A, b i * F i m‖^2 ≤
    ((V.card:ℝ) + A.card * B) * ∑ i ∈ A, ‖b i‖^2 := by
  let G := fun i j => ∑ m ∈ V, F i m * conj (F j m)
  let f := fun m => ∑ i ∈ A, b i * F i m
  have eq : ∑ m ∈ V, f m * conj (f m) =
      ∑ i ∈ A, ∑ j ∈ A, (b i * conj (b j)) * G i j := by
    simp only [f,map_sum,map_mul,sum_mul_sum]
    simp only [G,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun m _ => ?_))
    ring
  have row (i : ι) (hi : i ∈ A) : ‖∑ j ∈ A, (b i * conj (b j)) * G i j‖ ≤
      (∑ j ∈ A, ‖b i‖ * ‖b j‖ * B) + ‖b i‖ ^ 2 * (V.card:ℝ) := by
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ j ∈ A, (‖b i‖ * ‖b j‖ * B + if i=j then ‖b i‖ ^ 2 * (V.card:ℝ) else 0) := by
        refine sum_le_sum (fun j hj => ?_)
        rw [norm_mul,norm_mul,Complex.norm_conj]
        refine (mul_le_mul_of_nonneg_left (hgram i hi j hj) (by positivity)).trans ?_
        by_cases h : i=j
        · subst j
          simp only [if_true]
          exact le_of_eq (by ring)
        · simp [h]
      _ = _ := by rw [sum_add_distrib]; simp [hi]
  have hr := (norm_sum_le A (fun i => ∑ j ∈ A, (b i * conj (b j)) * G i j)).trans
      (sum_le_sum row)
  rw [energy_repr V f,eq]
  refine hr.trans ?_
  rw [sum_add_distrib]
  simp_rw [← sum_mul]
  rw [← sum_mul_sum,← sq]
  have hc := mul_le_mul_of_nonneg_right (cauchy_card A (fun i => ‖b i‖)) hB
  linarith only [hc]

theorem finite_bessel [DecidableEq ι] {A : Finset ι} {V : Finset κ}
    (F : ι → κ → ℂ) (f : κ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hgram : ∀ i ∈ A, ∀ j ∈ A, ‖∑ m ∈ V, F i m * conj (F j m)‖ ≤
      B + if i=j then (V.card:ℝ) else 0) (hf : ∀ m ∈ V, ‖f m‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ m ∈ V, f m * F i m‖^2 ≤
      (V.card:ℝ) * (V.card + A.card * B) := by
  let c := fun i => ∑ m ∈ V, f m * F i m
  let K := ∑ i ∈ A, ‖c i‖^2
  let g := fun m => ∑ i ∈ A, conj (c i) * F i m
  have heq : ∑ i ∈ A, c i * conj (c i) = ∑ m ∈ V, f m * g m := by
    simp only [c,g,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun _ _ => ?_))
    ring
  have hK : K ≤ ∑ m ∈ V, ‖g m‖ := by
    rw [show K = _ from energy_repr A c,heq]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun m hm => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf m hm)
  have hg : ∑ m ∈ V, ‖g m‖^2 ≤ ((V.card:ℝ)+A.card*B)*K := by
    simpa only [g,K,Complex.norm_conj] using gram_bound F (fun i => conj (c i)) hB hgram
  have hk0 : 0 ≤ K := by unfold K; positivity
  have hsq : K^2 ≤ (V.card:ℝ) * ((V.card + A.card * B)*K) :=
    (pow_le_pow_left₀ hk0 hK 2).trans
      ((cauchy_card V (fun m => ‖g m‖)).trans (mul_le_mul_of_nonneg_left hg (by positivity)))
  change K ≤ _
  by_cases h : K=0
  · rw [h]; positivity
  have hp := lt_of_le_of_ne hk0 (Ne.symm h)
  rw [sq,←mul_assoc] at hsq
  exact le_of_mul_le_mul_right hsq hp
end
end A397051Transfer
end

-- A397051/RationalPhases.lean
section
open Finset Real
open scoped ComplexConjugate
namespace A397051Transfer
noncomputable section

def reduced (D : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 D ×ˢ range D).filter
    fun x => x.2 < x.1 ∧ x.1.Coprime 30 ∧ x.1.Coprime x.2

theorem mem_reduced {D : ℕ} {x : ℕ×ℕ} :
    x ∈ reduced D ↔ x.1 ≤ D ∧ x.2 < x.1 ∧ x.1.Coprime 30 ∧ x.1.Coprime x.2 := by
  simp only [reduced,mem_filter,mem_product,mem_range,mem_Icc]
  grind

theorem card_reduced (D : ℕ) : (reduced D).card ≤ D^2 := by
  apply (card_filter_le _ _).trans
  rw [card_product,Nat.card_Icc,card_range,sq]
  simp

def ratPhase (x : ℕ×ℕ) : ℝ := (x.2:ℝ)/x.1

private lemma twomults {x : ℝ} {M N : ℕ} (hc : M.Coprime N)
    (hm : ∃ a : ℤ, (M:ℝ)*x = a) (hn : ∃ b : ℤ, (N:ℝ)*x = b) :
    ∃ k : ℤ, x=k := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hn
  have hbez : (1:ℝ) = (M:ℝ)*↑(Nat.gcdA M N)+(N:ℝ)*↑(Nat.gcdB M N) := by
    have h := Nat.gcd_eq_gcd_ab M N
    rw [hc.gcd_eq_one] at h
    exact_mod_cast h
  refine ⟨a * Nat.gcdA M N + b * Nat.gcdB M N,?_⟩
  push_cast
  rw [←ha,←hb]
  linear_combination x * hbez

lemma reduced_period {D : ℕ} {x y : ℕ×ℕ} (hx : x ∈ reduced D) (hy : y ∈ reduced D) :
    ∃ k : ℤ, ((x.1*y.1:ℕ):ℝ)*(ratPhase x - ratPhase y) = k := by
  have hp : (0:ℝ)<x.1 := by exact_mod_cast (Nat.zero_lt_of_lt (mem_reduced.mp hx).2.1)
  have hq : (0:ℝ)<y.1 := by exact_mod_cast (Nat.zero_lt_of_lt (mem_reduced.mp hy).2.1)
  refine ⟨(x.2:ℤ)*y.1-(y.2:ℤ)*x.1,?_⟩
  unfold ratPhase
  push_cast
  field_simp

theorem reduced_unique {D : ℕ} {x y : ℕ×ℕ} (hx : x ∈ reduced D) (hy : y ∈ reduced D)
    (he : ratPhase x = ratPhase y) : x = y := by
  obtain ⟨_,hx,hx30,hxa⟩ := mem_reduced.mp hx
  obtain ⟨_,hy,hy30,hya⟩ := mem_reduced.mp hy
  have hp : (0:ℝ)<x.1 := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hq : (0:ℝ)<y.1 := by exact_mod_cast Nat.zero_lt_of_lt hy
  unfold ratPhase at he
  rw [div_eq_div_iff hp.ne' hq.ne'] at he
  have h : x.2*y.1=y.2*x.1 := by exact_mod_cast he
  have h₁ : x.1 ∣ y.1 := hxa.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_left _ _)
  have h₂ : y.1 ∣ x.1 := hya.dvd_of_dvd_mul_left (h ▸ dvd_mul_left _ _)
  have hd := Nat.dvd_antisymm h₁ h₂
  rw [hd] at h
  exact Prod.ext hd (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hy) h)

theorem distinct_mod_one {D M : ℕ} {x y : ℕ×ℕ} (hx : x ∈ reduced D)
    (hy : y ∈ reduced D) (hc : M.Coprime (x.1*y.1)) (hne : x ≠ y) :
    ¬ ∃ k : ℤ, (M:ℝ)*(ratPhase x-ratPhase y) = k := by
  intro h
  obtain ⟨k,hk⟩ := twomults hc h (reduced_period hx hy)
  have ht : ∀ a ∈ reduced D, 0 ≤ ratPhase a ∧ ratPhase a < 1 := by
    intro a ha
    have hlt := (mem_reduced.mp ha).2.1
    have hp : (0:ℝ) < a.1 := by exact_mod_cast Nat.zero_lt_of_lt hlt
    exact ⟨by unfold ratPhase; positivity, (div_lt_one hp).mpr (by exact_mod_cast hlt)⟩
  have h1 : (-1:ℝ)<k := by linarith [ht x hx,ht y hy]
  have h2 : (k:ℝ)<1 := by linarith [ht x hx,ht y hy]
  have h1' : (-1:ℤ)<k := by exact_mod_cast h1
  have h2' : k < 1 := by exact_mod_cast h2
  rw [show k = 0 by omega,Int.cast_zero] at hk
  exact hne (reduced_unique hx hy (sub_eq_zero.mp hk))

lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg,phase_add]
  simp only [phase,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

lemma geom_period {x : ℝ} {r : ℕ} (hr : 0<r) (h : ∃ k : ℤ, (r:ℝ)*x=k)
    (hn : ¬ ∃ k : ℤ, x=k) (N : ℕ) :
    ‖∑ m ∈ range N, phase (x*m)‖ ≤ (r:ℝ) := by
  have hne : phase x ≠ 1 := mt (phase_one_iff x).mp hn
  have he : phase x^r = 1 := by rw [phase_pow,phase_one_iff,mul_comm]; exact h
  simp_rw [←phase_pow]
  rw [geom_sum_eq hne,pow_eq_pow_mod N he,←geom_sum_eq hne]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_pow,phase_norm,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt N hr).le

def twister (M : ℕ) (x : ℕ×ℕ) (m : ℕ) := phase (M*ratPhase x*m)

theorem rational_gram {D M : ℕ} (N : ℕ) {x y : ℕ×ℕ}
    (hx : x ∈ reduced D) (hy : y ∈ reduced D) (hc : M.Coprime (x.1*y.1)) :
    ‖∑ m ∈ range N, twister M x m * conj (twister M y m)‖ ≤
      (D:ℝ)^2 + if x=y then ((range N).card:ℝ) else 0 := by
  by_cases he : x=y
  · subst y
    rw [if_pos rfl]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_conj,twister,phase_norm,mul_one,sum_const,nsmul_eq_mul]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [if_neg he,add_zero]
  have hi : ∃ k : ℤ, ((x.1*y.1:ℕ):ℝ) * (M*(ratPhase x-ratPhase y)) = k := by
    obtain ⟨k,hk⟩ := reduced_period hx hy
    refine ⟨M*k,?_⟩
    rw [Int.cast_mul,Int.cast_natCast,←hk]
    ring
  have hp := Nat.mul_pos (Nat.zero_lt_of_lt (mem_reduced.mp hx).2.1)
      (Nat.zero_lt_of_lt (mem_reduced.mp hy).2.1)
  have hs : (x.1*y.1:ℕ) ≤ D^2 := by
    rw [sq]
    exact Nat.mul_le_mul (mem_reduced.mp hx).1 (mem_reduced.mp hy).1
  simp only [twister,←phase_sub,←sub_mul,←mul_sub]
  exact (geom_period hp hi (distinct_mod_one hx hy hc he) N).trans (by exact_mod_cast hs)
end
end A397051Transfer
end

-- A397051/LargeSieve.lean
section
open Finset Real Filter
namespace A397051Transfer
noncomputable section

theorem rational_large_sieve {D h : ℕ} (hD : D^4 ≤ 10^h) (θ : ℝ) (l : ℕ) :
    ∑ x ∈ reduced D, ‖block h 0 θ ((10:ℝ)^l * ratPhase x)‖^2 ≤
      2*(10:ℝ)^(h+h) := by
  let f := fun m : ℕ => phase (θ*ds m)
  have hgram : ∀ x ∈ reduced D, ∀ y ∈ reduced D,
      ‖∑ m ∈ range (10^h), twister (10^l) x m * (starRingEnd ℂ) (twister (10^l) y m)‖ ≤
        (D:ℝ)^2 + if x=y then ((range (10^h)).card:ℝ) else 0 := by
    intro x hx y hy
    apply rational_gram _ hx hy
    have cop (a : ℕ × ℕ) (ha : a ∈ reduced D) : (10:ℕ).Coprime a.1 :=
      ((mem_reduced.mp ha).2.2.1.of_dvd_right (by decide : (10:ℕ) ∣ 30)).symm
    exact ((cop _ hx).mul_right (cop _ hy)).pow_left _
  have H := finite_bessel (twister (10^l)) f (sq_nonneg _) hgram
    (fun _ _ => (phase_norm _).le)
  have id (x : ℕ×ℕ) : block h 0 θ ((10:ℝ)^l * ratPhase x) =
      ∑ m ∈ range (10^h), f m * twister (10^l) x m := by
    simp only [block, f, twister,phase_add,mul_zero,zero_add,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [id]
  refine H.trans ?_
  rw [card_range]
  push_cast
  have hAux : ((reduced D).card:ℝ) * (D:ℝ)^2 ≤ (10:ℝ)^h := by
    have hs : (reduced D).card * D^2 ≤ 10^h := by
      calc
        _ ≤ D^2 * D^2 := Nat.mul_le_mul_right _ (card_reduced D)
        _ = D^4 := by ring
        _ ≤ _ := hD
    exact_mod_cast hs
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_left hAux (by positivity : 0 ≤ (10:ℝ)^h)]

theorem paired_large_sieve {D h : ℕ} (hD : D^4 ≤ 10^h) (w : ℕ) (θ : ℝ) :
    ∑ x ∈ reduced D, ‖block (h+h) w θ (ratPhase x)‖ ≤ 2*(10:ℝ)^(h+h) := by
  have H₀ := rational_large_sieve hD θ 0
  simp only [pow_zero,one_mul] at H₀
  have H₁ := rational_large_sieve hD θ h
  let g := fun x => ‖block h 0 θ (ratPhase x)‖
  let k := fun x => ‖block h 0 θ ((10:ℝ)^h*ratPhase x)‖
  have hi : 2 * ∑ x ∈ reduced D, ‖block (h+h) w θ (ratPhase x)‖ ≤
      ∑ x ∈ reduced D, (g x^2 + k x^2) := by
    rw [mul_sum]
    refine sum_le_sum (fun x _ => ?_)
    rw [block_halves,norm_mul,phase_norm,one_mul,norm_mul]
    change 2*(g x*k x) ≤ _
    linarith only [sq_nonneg (g x-k x)]
  rw [sum_add_distrib] at hi
  change (∑ x ∈ reduced D, g x^2) ≤ _ at H₀
  change (∑ x ∈ reduced D, k x^2) ≤ _ at H₁
  linarith only [hi,H₀,H₁]

def highDen (h D A : ℕ) := (reduced D).filter fun x => h^(A+1) < x.1

theorem large_denominator_sum {D h : ℕ} (hD : D^4 ≤ 10^h) (hh : 1 ≤ h)
    (A w : ℕ) (θ : ℝ) :
    (h:ℝ)^A * (harmonic (10^(h+h)):ℝ) *
      ∑ x ∈ highDen h D A, ‖block (h+h) w θ (ratPhase x)‖ / x.1 ≤
      2*(1 + 2*log 10) * (10:ℝ)^(h+h) := by
  let F := fun x => ‖block (h+h) w θ (ratPhase x)‖
  have H : (harmonic (10^(h+h)):ℝ) ≤ (1+2*log 10)*h := by
    have hH := harmonic_le_one_add_log (10^(h+h))
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add] at hH
    linarith [show (1:ℝ) ≤ h by exact_mod_cast hh]
  have h₁ : (h:ℝ)^(A+1) * ∑ x ∈ highDen h D A, F x / x.1 ≤ 2*(10:ℝ)^(h+h) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ x ∈ highDen h D A, F x := by
        refine sum_le_sum (fun x hx => ?_)
        have hlt := (mem_filter.mp hx).2
        have hp : (0:ℝ) < x.1 := by exact_mod_cast Nat.zero_lt_of_lt hlt
        rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) (norm_nonneg _)
      _ ≤ ∑ x ∈ reduced D, F x := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := paired_large_sieve hD w θ
  have hp : 0 < log 10 := log_pos (by norm_num)
  calc
    _ ≤ (h:ℝ)^A * ((1+2*log 10)*h) *
        ∑ x ∈ highDen h D A, F x / x.1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity))
        (sum_nonneg (fun _ _ => div_nonneg (norm_nonneg _) (by positivity)))
    _ = (1+2*log 10) * ((h:ℝ)^(A+1) * ∑ x ∈ highDen h D A, F x / x.1) := by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+2*log 10)]

end
end A397051Transfer
end

-- A397051/FractionSum.lean
section
open Finset Real Filter
namespace A397051Transfer
noncomputable section

def moduli (D : ℕ) := (Icc 1 D).filter fun d => d.Coprime 30
def rawPairs (D : ℕ) := ((moduli D) ×ˢ range D).filter fun x => x.2 < x.1

theorem sum_pairs (D : ℕ) (f : ℕ×ℕ → ℝ) :
    ∑ x ∈ rawPairs D, f x = ∑ d ∈ moduli D, ∑ a ∈ range d, f (d,a) := by
  rw [rawPairs,sum_filter,sum_product]
  apply sum_congr rfl
  intro d hd
  have h : d≤D := (mem_Icc.mp (mem_filter.mp hd).1).2
  have he : (range D).filter (fun a => a<d) = range d := by
    ext x
    simp only [mem_filter,mem_range]
    omega
  simp only
  rw [←sum_filter,he]

def expandPair (p : (ℕ×ℕ)×ℕ) : ℕ×ℕ := (p.1.1 * p.2, p.1.2 * p.2)

theorem reduce_all {D N : ℕ} (hD : D ≤ N) :
    rawPairs D ⊆ (reduced D ×ˢ Icc 1 N).image expandPair := by
  rintro ⟨d,a⟩ h
  obtain ⟨hpair,ha⟩ := mem_filter.mp h
  obtain ⟨hi,hc⟩ := mem_filter.mp (mem_product.mp hpair).1
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hi
  obtain ⟨r,b,hcop,hr,hb⟩ := Nat.exists_coprime d a
  have hdiv : r ∣ d := ⟨_,hr⟩
  have hrD := (Nat.le_of_dvd (show 0<d from hd) hdiv).trans hd'
  have hbr : b < r := Nat.lt_of_mul_lt_mul_right
    (show b*d.gcd a < r*d.gcd a by rw [← hb, ← hr]; exact ha)
  have hred : (r,b) ∈ reduced D := mem_reduced.mpr ⟨hrD,hbr,hc.of_dvd_left hdiv,hcop⟩
  have hM : d.gcd a ∈ Icc 1 N :=
    mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left a hd,(Nat.gcd_le_left a hd).trans (hd'.trans hD)⟩
  exact mem_image.mpr ⟨((r,b),d.gcd a),mem_product.mpr ⟨hred,hM⟩,Prod.ext hr.symm hb.symm⟩

theorem harmonic_reduction {D N : ℕ} (hD : D ≤ N) (f : ℕ×ℕ → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (hscale : ∀ x : ℕ×ℕ, ∀ m : ℕ, 0 < m → f (expandPair (x,m)) = f x / m) :
    ∑ x ∈ rawPairs D, f x ≤ (harmonic N:ℝ) * ∑ x ∈ reduced D, f x := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (reduce_all hD) (fun x _ _ => hf x))
  apply le_trans (sum_image_le_of_nonneg (fun x _ => hf x))
  rw [sum_product,mul_sum,harmonic_eq_sum_Icc,Rat.cast_sum]
  apply sum_le_sum
  intro x _
  rw [sum_mul]
  apply sum_le_sum
  intro m hm
  rw [hscale x m (mem_Icc.mp hm).1,Rat.cast_inv,Rat.cast_natCast,div_eq_inv_mul]

def spectralWeight (h w Q j : ℕ) (x : ℕ×ℕ) : ℝ :=
  if j=0 ∧ x.2=0 then 0 else ‖block (h+h) w (j/Q) (ratPhase x)‖ / (x.1:ℝ)

lemma weight_nonneg (h w Q j : ℕ) (x : ℕ×ℕ) : 0 ≤ spectralWeight h w Q j x := by
  unfold spectralWeight
  split <;> positivity

theorem weight_scale (h w Q j : ℕ) (x : ℕ×ℕ) (m : ℕ) (hm : 0 < m) :
    spectralWeight h w Q j (expandPair (x,m)) = spectralWeight h w Q j x / m := by
  have hp : (m:ℝ)≠0 := by positivity
  have h0 : x.2*m=0 ↔ x.2=0 := by simp [hm.ne']
  have he : ratPhase (expandPair (x,m)) = ratPhase x := by
    simp only [expandPair,ratPhase,Nat.cast_mul]
    exact mul_div_mul_right _ _ hp
  unfold spectralWeight
  rw [he]
  simp only [expandPair,h0,Nat.cast_mul]
  split <;> simp [div_div]

end
end A397051Transfer
end

-- A397051/AllFrequencies.lean
section
open Finset Real Filter
namespace A397051Transfer
noncomputable section

lemma low_subset (h D A j : ℕ) :
    ((reduced D).filter fun x => ¬ h^(A+1) < x.1 ∧ (j ≠ 0 ∨ x.2 ≠ 0))
      ⊆ smallPairs h (A+1) j := by
  intro x hx
  obtain ⟨hr,hl,hj⟩ := mem_filter.mp hx
  obtain ⟨_,ha,h30,_⟩ := mem_reduced.mp hr
  have h9 : x.1.Coprime 9 := by
    have h3 := h30.of_dvd_right (by decide : 3 ∣ 30)
    exact h3.pow_right 2
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨Nat.zero_lt_of_lt ha,not_lt.mp hl⟩,
      mem_range.mpr (lt_of_lt_of_le ha (not_lt.mp hl))⟩,ha,h9,hj⟩

theorem split_weights (h D A j Q w : ℕ) :
    ∑ x ∈ reduced D, spectralWeight h w Q j x ≤
      (∑ x ∈ smallPairs h (A+1) j, ‖block (h+h) w (j/Q) (ratPhase x)‖) +
      (∑ x ∈ highDen h D A, ‖block (h+h) w (j/Q) (ratPhase x)‖ / x.1) := by
  let f := spectralWeight h w Q j
  let F := fun x => ‖block (h+h) w (j/Q) (ratPhase x)‖
  let L := (reduced D).filter fun x => ¬ h^(A+1)<x.1 ∧ (j ≠ 0 ∨ x.2 ≠ 0)
  have hsum : ∑ x ∈ reduced D, f x = (∑ x ∈ L, f x) + ∑ x ∈ highDen h D A, f x := by
    unfold L highDen
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h₁ : h^(A+1)<x.1
    · simp [h₁]
    · by_cases h₂ : j=0 ∧ x.2=0
      · simp [h₁,h₂.1,h₂.2,f,spectralWeight]
      · have : j ≠ 0 ∨ x.2 ≠ 0 := by tauto
        simp [h₁,this]
  rw [hsum]
  apply add_le_add
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (low_subset h D A j)
      (f:=F) (fun _ _ _ => norm_nonneg _))
    apply sum_le_sum
    intro x hx
    have hm := (mem_filter.mp (low_subset h D A j hx)).1
    have hden : (1:ℝ) ≤ x.1 := by exact_mod_cast (mem_Icc.mp (mem_product.mp hm).1).1
    unfold f spectralWeight
    split
    · exact norm_nonneg _
    · exact div_le_self (norm_nonneg _) hden
  · apply sum_le_sum
    intro x _
    unfold f spectralWeight
    split
    · positivity
    · exact le_rfl

theorem all_frequencies (Q A : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ j ∈ range Q, ∀ D : ℕ, D^4 ≤ 10^h → ∀ w : ℕ,
    (h:ℝ)^A * (∑ d ∈ moduli D, ∑ a ∈ range d, spectralWeight h w Q j (d,a)) ≤
      3 * (1+2*log 10) * (10:ℝ)^(h+h) := by
  filter_upwards [A397051Transfer.small_sum Q A (A+1),eventually_ge_atTop 1] with h hs hh
  intro j hj D hD w
  have hDN : D ≤ 10^(h+h) := by
    calc
      D ≤ D^4 := Nat.le_self_pow (by decide) _
      _ ≤ 10^h := hD
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have H : 0 ≤ (harmonic (10^(h+h)):ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]
    positivity
  have hb := (harmonic_reduction hDN (spectralWeight h w Q j)
    (weight_nonneg _ _ _ _) (weight_scale _ _ _ _)).trans
    (mul_le_mul_of_nonneg_left (split_weights h D A j Q w) H)
  rw [←sum_pairs D (spectralWeight h w Q j)]
  apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [←mul_assoc,mul_add]
  have hi := large_denominator_sum hD hh A w ((j:ℝ)/Q)
  have hl := hs j hj w
  unfold ratPhase at *
  linarith only [hi,hl]

end
end A397051Transfer
end

-- A397051/DigitOrthogonal.lean
section
open Finset Real Filter
namespace A397051Transfer
noncomputable section

theorem orthogonal_int (d : ℕ) (hd : 0 < d) (x : ℤ) :
    ∑ a ∈ range d, phase ((a:ℝ)/d*x) = if (d:ℤ) ∣ x then (d:ℂ) else 0 := by
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  let z := phase ((x:ℝ)/d)
  have he : ∀ a : ℕ, phase ((a:ℝ)/d*x) = z^a := by
    intro a
    unfold z
    rw [phase_pow]
    congr 1
    ring
  have hpow : z^d = 1 := by
    unfold z
    rw [phase_pow,div_mul_cancel₀ _ hp.ne',phase_one_iff]
    exact ⟨x,rfl⟩
  have hz : z=1 ↔ (d:ℤ) ∣ x := by
    unfold z
    rw [phase_one_iff]
    constructor
    · rintro ⟨k,hk⟩
      rw [div_eq_iff hp.ne',mul_comm] at hk
      exact ⟨k,by exact_mod_cast hk⟩
    · rintro ⟨k,hk⟩
      refine ⟨k,?_⟩
      rw [div_eq_iff hp.ne', mul_comm]
      exact_mod_cast hk
  simp_rw [he]
  split
  · rename_i h
    simp [hz.mpr h]
  · rename_i h
    rw [geom_sum_eq (mt hz.mp h),hpow,sub_self,zero_div]

theorem orthogonal_mod (Q : ℕ) (hQ : 0 < Q) (x r : ℕ) (hr : r < Q) :
    ∑ j ∈ range Q, phase (-((j:ℝ)/Q*r)) * phase ((j:ℝ)/Q*x) =
      if x%Q = r then (Q:ℂ) else 0 := by
  have hmod : (Q:ℤ) ∣ (x:ℤ)-r ↔ x%Q=r := by
    rw [← Nat.modEq_iff_dvd]
    change r%Q=x%Q ↔ _
    rw [Nat.mod_eq_of_lt hr,eq_comm]
  have he := orthogonal_int Q hQ ((x:ℤ)-r)
  simp only [hmod] at he
  rw [←he]
  apply sum_congr rfl
  intro j _
  rw [←phase_add]
  push_cast
  congr 1
  ring

def residueFreq (Q j : ℕ) (R : Finset ℕ) : ℂ :=
  ∑ r ∈ R, phase (-((j:ℝ)/Q*r))

theorem residueFreq_zero (Q : ℕ) (R : Finset ℕ) :
    residueFreq Q 0 R = (R.card:ℂ) := by simp [residueFreq]

theorem residueFreq_bound {Q : ℕ} {R : Finset ℕ} (hR : R ⊆ range Q) (j : ℕ) :
    ‖residueFreq Q j R‖ ≤ (Q:ℝ) := by
  unfold residueFreq
  apply le_trans (norm_sum_le _ _)
  simp only [phase_norm,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card hR).trans_eq (card_range Q)

theorem indicator_residues {Q : ℕ} (hQ : 0 < Q) {R : Finset ℕ} (hR : R ⊆ range Q)
    (x : ℕ) :
    ∑ j ∈ range Q, residueFreq Q j R * phase ((j:ℝ)/Q*x) =
      if x%Q ∈ R then (Q:ℂ) else 0 := by
  simp only [residueFreq,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ r ∈ R, if x%Q=r then (Q:ℂ) else 0 :=
      sum_congr rfl (fun r hr => orthogonal_mod Q hQ x r (mem_range.mp (hR hr)))
    _ = _ := by simp

def hitCount (h w Q : ℕ) (R : Finset ℕ) (d : ℕ) : ℕ :=
  ((range (10^(h+h))).filter fun m =>
    ds (10^(h+h)*w+m) % Q ∈ R ∧ d ∣ 10^(h+h)*w+m).card

def mode (h w Q : ℕ) (R : Finset ℕ) (d j a : ℕ) : ℂ :=
  residueFreq Q j R * block (h+h) w (j/Q) (a/d)

theorem fourier_count (h w : ℕ) {Q d : ℕ} (hQ : 0 < Q) (hd : 0 < d)
    {R : Finset ℕ} (hR : R ⊆ range Q) :
    ∑ j ∈ range Q, ∑ a ∈ range d, mode h w Q R d j a =
      (Q:ℂ)*d*hitCount h w Q R d := by
  have hmod (x : ℕ) : ∑ a ∈ range d, phase ((a:ℝ)/d*x) =
      if d ∣ x then (d:ℂ) else 0 := by
    simpa only [Int.cast_natCast,Int.natCast_dvd_natCast] using orthogonal_int d hd x
  have hpair (x : ℕ) :
      (∑ j ∈ range Q, ∑ a ∈ range d,
        residueFreq Q j R * phase ((j:ℝ)/Q*ds x+(a:ℝ)/d*x)) =
      (Q:ℂ)*d * (if ds x%Q ∈ R ∧ d ∣ x then 1 else 0) := by
    simp only [phase_add,←mul_assoc,←mul_sum,←sum_mul]
    rw [indicator_residues hQ hR,hmod]
    split_ifs <;> simp_all only [mul_zero,zero_mul,mul_one] <;> tauto
  unfold mode block
  simp_rw [mul_sum]
  have hh : (∑ j ∈ range Q, ∑ a ∈ range d,
      ∑ m ∈ range (10^(h+h)), residueFreq Q j R *
        phase ((j:ℝ)/Q*ds (10^(h+h)*w+m) + (a:ℝ)/d*((10^(h+h)*w+m:ℕ):ℝ))) =
    ∑ m ∈ range (10^(h+h)), ∑ j ∈ range Q, ∑ a ∈ range d,
        residueFreq Q j R * phase ((j:ℝ)/Q*ds (10^(h+h)*w+m) + (a:ℝ)/d*((10^(h+h)*w+m:ℕ):ℝ)) := by
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
  rw [hh]
  simp_rw [hpair]
  rw [←mul_sum,sum_boole]
  rfl

end
end A397051Transfer
end

-- A397051/DigitDistribution.lean
section
open Finset Real Filter
namespace A397051Transfer
noncomputable section

def nonzeroMode (h w Q : ℕ) (R : Finset ℕ) (d j a : ℕ) : ℂ :=
  if j=0 ∧ a=0 then 0 else mode h w Q R d j a

theorem mode_zero (h w Q d : ℕ) (R : Finset ℕ) :
    mode h w Q R d 0 0 = (R.card:ℂ)*10^(h+h) := by
  simp [mode,residueFreq_zero,block]

theorem nonzero_sum (h w : ℕ) {Q d : ℕ} (hQ : 0<Q) (hd : 0<d)
    {R : Finset ℕ} (hR : R ⊆ range Q) :
    ∑ j ∈ range Q, ∑ a ∈ range d, nonzeroMode h w Q R d j a =
      (Q:ℂ)*d*hitCount h w Q R d - (R.card:ℂ)*10^(h+h) := by
  let z := mode h w Q R d 0 0
  have he (j a : ℕ) : nonzeroMode h w Q R d j a = mode h w Q R d j a -
      if j=0 then (if a=0 then z else 0) else 0 := by
    by_cases hj : j=0 <;> by_cases ha : a=0 <;> simp [nonzeroMode,hj,ha,z]
  have hmain : (∑ j ∈ range Q, ∑ a ∈ range d,
      if j=0 then (if a=0 then z else 0) else 0) = z := by
    simp [hd,hQ]
  simp_rw [he,sum_sub_distrib]
  rw [fourier_count h w hQ hd hR,hmain]
  unfold z
  rw [mode_zero]

theorem nonzero_bound (h w j a : ℕ) {Q d : ℕ} (hd : 0 < d)
    {R : Finset ℕ} (hR : R ⊆ range Q) :
    ‖nonzeroMode h w Q R d j a‖ ≤
      (Q:ℝ)*d*spectralWeight h w Q j (d,a) := by
  simp only [nonzeroMode,spectralWeight]
  split
  · simp
  · rw [mode,norm_mul]
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    apply le_trans (mul_le_mul_of_nonneg_right (residueFreq_bound hR j) (norm_nonneg _))
    exact le_of_eq (by simp only [ratPhase]; field_simp)

theorem discrepancy_at (h w : ℕ) {Q d : ℕ} (hQ : 0<Q) (hd : 0<d)
    {R : Finset ℕ} (hR : R ⊆ range Q) :
    |(hitCount h w Q R d:ℝ) - (R.card:ℝ)/Q * 10^(h+h)/d| ≤
      ∑ j ∈ range Q, ∑ a ∈ range d, spectralWeight h w Q j (d,a) := by
  have hq' : (0:ℝ)<Q := by exact_mod_cast hQ
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (show 0 < (Q:ℝ)*d by positivity)
  have he : (Q:ℝ)*d*|(hitCount h w Q R d:ℝ) - (R.card:ℝ)/Q * 10^(h+h)/d| =
      ‖∑ j ∈ range Q, ∑ a ∈ range d, nonzeroMode h w Q R d j a‖ := by
    rw [nonzero_sum h w hQ hd hR, ←abs_of_pos (mul_pos hq' hd'), ←abs_mul]
    have hi : (Q:ℝ)*d * ((hitCount h w Q R d:ℝ) - (R.card:ℝ)/Q * 10^(h+h)/d) =
        (Q:ℝ)*d*hitCount h w Q R d - (R.card:ℝ)*10^(h+h) := by field_simp
    rw [hi,←Real.norm_eq_abs,←Complex.norm_real]
    push_cast
    rfl
  rw [he,mul_sum]
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro j _
  rw [mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun a _ => nonzero_bound _ _ _ _ hd hR))

theorem digit_distribution {Q : ℕ} (hQ : 0<Q) (A : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ D : ℕ, D^4 ≤ 10^h → ∀ (w : ℕ) (R : Finset ℕ),
      R ⊆ range Q →
      (h:ℝ)^A * ∑ d ∈ moduli D,
        |(hitCount h w Q R d:ℝ) - (R.card:ℝ)/Q * 10^(h+h)/d| ≤
      (Q:ℝ) * (3 * (1+2*log 10) * (10:ℝ)^(h+h)) := by
  filter_upwards [all_frequencies Q A] with h hh
  intro D hD w R hR
  have he (d : ℕ) (hd : d ∈ moduli D) :=
    discrepancy_at h w hQ (show 0<d from (mem_Icc.mp (mem_filter.mp hd).1).1) hR
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum he) (by positivity : 0 ≤ (h:ℝ)^A))
  rw [sum_comm,mul_sum]
  simpa only [card_range,nsmul_eq_mul] using
    (sum_le_card_nsmul (range Q) _ _ (fun j hj => hh j hj D hD w))
end
end A397051Transfer
end

-- A397051/Fejer.lean
section
open Real Finset Salt.ExpSum
open scoped ComplexConjugate
namespace A397051Transfer.Grid
noncomputable section

def kernel (M : ℕ) (x : ℝ) := ‖∑ i ∈ range M, phase x ^ i‖^2/(M:ℝ)^2
lemma kernel_nn (M : ℕ) (x : ℝ) : 0 ≤ kernel M x := by unfold kernel;positivity

lemma phase_e (x : ℝ) : phase x = eK x := Real.fourierChar_apply _

lemma kernel_expand (M r : ℕ) (x : ℝ) :
    (kernel M (x-r/(M:ℝ)):ℂ) =
      (∑ i ∈ range M, ∑ j ∈ range M, phase (x*(i:ℝ) - x*(j:ℝ)) *
        (phase (-(r/(M:ℝ)*i)) * phase (r/(M:ℝ)*j))) / (M:ℂ)^2 := by
  rw [kernel,Complex.ofReal_div,Complex.ofReal_pow (M:ℝ),Complex.ofReal_natCast,
    ←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,sum_mul]
  refine congrArg (· / (M:ℂ)^2) (sum_congr rfl ?_)
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [phase_pow,phase_pow,← phase_sub,←phase_add,←phase_add]
  congr 1
  ring

theorem partition {M : ℕ} (hM : 0<M) (x : ℝ) :
    ∑ r ∈ range M, kernel M (x-r/(M:ℝ)) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp_rw [kernel_expand]
  rw [←sum_div,sum_comm]
  have hc (i : ℕ) (hi : i ∈ range M) :
      (∑ r ∈ range M, ∑ j ∈ range M, phase (x*(i:ℝ) - x*(j:ℝ)) *
        (phase (-(r/(M:ℝ)*i)) * phase (r/(M:ℝ)*j))) = (M:ℂ) := by
    rw [sum_comm]
    simp_rw [←mul_sum]
    have aux (j : ℕ) (hj : j ∈ range M) :
        phase (x*(i:ℝ)-x*(j:ℝ)) *
        (∑ r ∈ range M, phase (-(r/(M:ℝ)*i)) * phase (r/(M:ℝ)*j)) =
        if i=j then (M:ℂ) else 0 := by
      rw [orthogonal_mod M hM j i (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)]
      by_cases he : i=j
      · simp [he]
      simp [he,Ne.symm he]
    rw [sum_congr rfl aux,sum_ite_eq_of_mem _ _ _ hi]
  rw [sum_congr rfl hc,sum_const,nsmul_eq_mul,card_range,sq]
  exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hM.ne'))

lemma sine_lower {x δ : ℝ} (hδ : 0 < δ) (hl : δ ≤ x) (hr : x ≤ 1-δ) :
    2*δ ≤ Real.sin (π*x) := by
  have hp := Real.pi_pos
  have low (y : ℝ) (ha : δ ≤ y) (hb : y ≤ 1/2) :
      2*δ ≤ Real.sin (π*y) := by
    have hy : 0≤y := hδ.le.trans ha
    refine le_trans ?_ (Real.mul_le_sin (mul_nonneg hp.le hy)
      (show π*y ≤ π/2 by nlinarith))
    rw [←mul_assoc,div_mul_cancel₀ _ hp.ne']
    linarith
  rcases le_total x (1/2) with h|h
  · exact low x hl h
  rw [←Real.sin_pi_sub (π*x),show π-π*x=π*(1-x) by ring]
  exact low (1-x) (by linarith) (by linarith)

theorem kernel_far {M : ℕ} {q x : ℝ} (hq : 0<q)
    (hl : 1/q ≤ |x|) (hr : |x| ≤ 1-1/q) :
    kernel M x ≤ q^2/(M:ℝ)^2 := by
  have hs := sine_lower (by positivity : (0:ℝ)<1/q) hl hr
  have hd : 2*(1/q) ≤ |Real.sin (π*x)| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at hs
      exact hs.trans (le_abs_self _)
    rw [abs_of_nonpos h,mul_neg,Real.sin_neg] at hs
    exact hs.trans (neg_le_abs _)
  have he : 2 ≤ q * ‖1-phase x‖ := by
    rw [phase_e,norm_one_sub_eK]
    have ha := mul_le_mul_of_nonneg_left hd hq.le
    rw [mul_left_comm, mul_one_div,div_self hq.ne'] at ha
    linarith
  have hp : 0 < ‖1-phase x‖ := pos_of_mul_pos_right (by linarith : 0<q*‖1-phase x‖) hq.le
  unfold kernel
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [←norm_mul,geom_sum_mul_neg]
  exact (norm_sub_le _ _).trans (by simp [norm_pow]; linarith)

end
end A397051Transfer.Grid
end

-- A397051/FejerSample.lean
section
open Real Finset Salt.ExpSum
open scoped ComplexConjugate
namespace A397051Transfer.Grid
noncomputable section
variable {A : Finset ℕ} {x : ℕ → ℝ} {B : ℝ} {M : ℕ}

def Strong (A : Finset ℕ) (x : ℕ → ℝ) (M : ℕ) (B : ℝ) :=
  ∀ k : ℕ, 0<k → k<M → ‖∑ i ∈ A, phase (x i * k)‖ ≤ B

lemma fract_phase (a : ℝ) (n : ℕ) :
    phase (Int.fract a * n) = phase (a*n) := by
  rw [phase_e,phase_e,Int.fract,sub_mul,sub_eq_add_neg]
  simpa using eK_add_intCast (a*n) (-(⌊a⌋*(n:ℤ)))

lemma pair_bound (h : Strong A x M B) {i j : ℕ}
    (hi : i < M) (hj : j < M) (hne : i≠j) :
    ‖∑ a ∈ A, phase (Int.fract (x a)*i-Int.fract (x a)*j)‖ ≤ B := by
  have small {i j : ℕ} (hi : i < M) (hlt : j < i) :
      ‖∑ a ∈ A, phase (Int.fract (x a)*i-Int.fract (x a)*j)‖ ≤ B := by
    have he (a : ℕ) : phase (Int.fract (x a)*i-Int.fract (x a)*j) = phase (x a*(i-j:ℕ)) := by
      rw [←fract_phase,Nat.cast_sub hlt.le,mul_sub]
    simp_rw [he]
    exact h _ (by omega) (by omega)
  rcases lt_or_gt_of_ne hne with hl|hl
  · have he (a : ℕ) : phase (Int.fract (x a)*i-Int.fract (x a)*j) =
        conj (phase (Int.fract (x a)*j-Int.fract (x a)*i)) := by
      rw [phase_sub,phase_sub,map_mul,starRingEnd_self_apply,mul_comm]
    simp_rw [he]
    rw [←map_sum,Complex.norm_conj]
    exact small hj hl
  exact small hi hl

theorem sampled (hM : 0<M) (hB : 0≤B) (h : Strong A x M B) (r : ℕ) :
    |(∑ a ∈ A, kernel M (Int.fract (x a) - r/(M:ℝ))) - A.card/(M:ℝ)| ≤ B := by
  let c (i j : ℕ) := phase (-(r/(M:ℝ)*i)) * phase (r/(M:ℝ)*j)
  let f (i j : ℕ) := (∑ a ∈ A, phase (Int.fract (x a)*i-Int.fract (x a)*j)) * c i j
  let d (i j : ℕ) := if i=j then (A.card:ℂ) else (0:ℂ)
  have he (i j : ℕ) (hi : i<M) (hj : j<M) : ‖f i j - d i j‖ ≤ B := by
    by_cases hh : i=j
    · subst j
      have hc : c i i = 1 := by unfold c; rw [←phase_add,neg_add_cancel,phase_zero]
      simpa [f,d,hc] using hB
    · simp only [f,d,if_neg hh,sub_zero,norm_mul,c,phase_norm,mul_one]
      exact pair_bound h hi hj hh
  have htot : ‖(∑ i ∈ range M, ∑ j ∈ range M, f i j) -
      (∑ i ∈ range M, ∑ j ∈ range M, d i j)‖ ≤ B * (M:ℝ)^2 := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have ht (i : ℕ) (hi : i ∈ range M) :
        ‖(∑ j ∈ range M, f i j) - ∑ j ∈ range M, d i j‖ ≤ (M:ℝ)*B := by
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (by
        simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range M) _ _ (fun j hj => he i j (mem_range.mp hi) (mem_range.mp hj)))
    refine (sum_le_card_nsmul _ _ _ ht).trans ?_
    rw [nsmul_eq_mul,card_range];exact le_of_eq (by ring)
  have hd (i : ℕ) (hi : i ∈ range M) : ∑ j ∈ range M, d i j = A.card :=
    sum_ite_eq_of_mem _ _ _ hi
  have heq :
      (((∑ a ∈ A, kernel M (Int.fract (x a) - r/(M:ℝ))) - A.card/(M:ℝ) : ℝ):ℂ) =
      ((∑ i ∈ range M, ∑ j ∈ range M, f i j) -
        (∑ i ∈ range M, ∑ j ∈ range M, d i j)) / (M:ℂ)^2 := by
    have hm : (M:ℂ)≠0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
      Complex.ofReal_sum,sum_congr rfl hd,sum_const,nsmul_eq_mul,card_range]
    simp_rw [kernel_expand]
    rw [←Finset.sum_div,sum_comm]
    have hu (i : ℕ) : ∑ a ∈ A, ∑ j ∈ range M,
        phase (Int.fract (x a)*i-Int.fract (x a)*j) * c i j = ∑ j ∈ range M, f i j := by
      unfold f
      rw [sum_comm];simp_rw [sum_mul]
    unfold c at hu
    simp_rw [hu]
    field_simp
  rw [←Real.norm_eq_abs,←Complex.norm_real,heq,norm_div,norm_pow,Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  exact htot
end
end A397051Transfer.Grid
end

-- A397051/GridError.lean
section
open Real Finset
namespace A397051Transfer.Grid
noncomputable section

def edge (M K : ℕ) := range K ∪ Ico (M-K) M
def margin (M K r : ℕ) (q : ℝ) := 1/q + if r ∈ edge M K then (1:ℝ) else 0

lemma margin_nn (M K r : ℕ) {q : ℝ} (hq : 0<q) : 0 ≤ margin M K r q := by
  unfold margin; split <;> positivity

lemma margins (M K : ℕ) {q : ℝ} (hq : 0<q) (he : (M:ℝ) = q*K) :
    ∑ r ∈ range M, margin M K r q ≤ 3*K := by
  have hc : ((range M).filter (· ∈ edge M K)).card ≤ 2*K := by
    have h : (range M).filter (· ∈ edge M K) ⊆ edge M K := fun _ h => (mem_filter.mp h).2
    refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
    rw [card_range,Nat.card_Ico];omega
  unfold margin
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    he,mul_comm q, mul_assoc,mul_one_div,div_self hq.ne']
  linarith [show (((range M).filter (· ∈ edge M K)).card:ℝ) ≤ 2*K by exact_mod_cast hc]

lemma point {M K r : ℕ} (hr : r<M) {q : ℝ} (hq : 0<q) (he : (M:ℝ) = q*K) (x : ℝ) :
    |Int.fract x - r/(M:ℝ)| * kernel M (Int.fract x - r/(M:ℝ)) ≤
      margin M K r q * kernel M (Int.fract x - r/(M:ℝ)) + q^2/(M:ℝ)^2 := by
  have hp : (0:ℝ)<M := by exact_mod_cast Nat.zero_lt_of_lt hr
  have h₁ : 0 ≤ (r:ℝ)/M := by positivity
  have h₂ : (r:ℝ)/M ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hr.le)
  have h₃ := Int.fract_nonneg x
  have h₄ := Int.fract_lt_one x
  have hh : |Int.fract x - r/(M:ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases ha : |Int.fract x - r/(M:ℝ)| ≤ margin M K r q
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ha (kernel_nn _ _)) (by positivity)
  have he' : r ∉ edge M K := by
    intro h
    apply ha
    rw [margin,if_pos h]
    exact hh.trans (le_add_of_nonneg_left (by positivity))
  rw [margin,if_neg he',add_zero] at ha
  have hb : 1/q ≤ (r:ℝ)/M := by
    rw [div_le_div_iff₀ hq hp,one_mul,he,mul_comm (r:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hq.le
    exact_mod_cast le_of_not_gt (fun h => he' (mem_union_left _ (mem_range.mpr h)))
  have hc : (r:ℝ)/M ≤ 1-1/q := by
    have h : r+K ≤ M := by
      simp only [edge,mem_union,mem_range,mem_Ico,not_or] at he'
      omega
    have h' : (r:ℝ)+K ≤ M := by exact_mod_cast h
    rw [div_le_iff₀ hp,sub_mul,one_mul,he,←mul_assoc,one_div_mul_cancel hq.ne',one_mul]
    linarith
  have far := kernel_far (M:=M) hq (not_le.mp ha).le
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  exact le_add_of_nonneg_of_le (mul_nonneg (margin_nn _ _ _ hq) (kernel_nn _ _))
    ((mul_le_of_le_one_left (kernel_nn _ _) hh).trans far)

def average (M : ℕ) := ∑ r ∈ range M, (r:ℝ)/M/M

theorem discrepancy {A : Finset ℕ} {x : ℕ → ℝ} {B : ℝ} {q : ℕ} (hq : 0<q)
    (hB : 0 ≤ B) (h : Strong A x (q^4) B) :
    |(∑ a ∈ A, Int.fract (x a)) - (A.card:ℝ) * average (q^4)| ≤
      4*((q:ℝ)^4 * B + A.card/(q:ℝ)) := by
  let M := q^4
  let K := q^3
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  have hm : 0<M := by unfold M; positivity
  have he : (M:ℝ) = q*(K:ℝ) := by unfold M K;push_cast;ring
  let D (r a : ℕ) := kernel M (Int.fract (x a)-r/(M:ℝ))
  let E (r : ℕ) := (∑ a ∈ A, Int.fract (x a)*D r a) - (r/(M:ℝ))*(A.card/(M:ℝ))
  have heq : (∑ a ∈ A, Int.fract (x a)) - (A.card:ℝ) * average M =
      ∑ r ∈ range M, E r := by
    unfold E average
    rw [sum_sub_distrib,sum_comm,mul_sum]
    refine congrArg₂ (· - ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
    · intro a _; unfold D; rw [←mul_sum,partition hm,mul_one]
    · intro r _; ring
  have aux (r : ℕ) (hr : r ∈ range M) :
      |E r| ≤ margin M K r q * (A.card/(M:ℝ)+B) +
        A.card*((q:ℝ)^2/(M:ℝ)^2) + B := by
    have hw := sampled hm hB h r
    change |(∑ a ∈ A, D r a)-_| ≤ B at hw
    have hr' : (r:ℝ)/M ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast (mem_range.mp hr).le)
    have hid : E r = (∑ a ∈ A, (Int.fract (x a)-r/(M:ℝ))*D r a) +
        (r/(M:ℝ))*((∑ a ∈ A, D r a)-A.card/(M:ℝ)) := by
      unfold E;simp_rw [sub_mul]; rw [sum_sub_distrib,←mul_sum];ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · apply (abs_sum_le_sum_abs _ _).trans
      have hpoint (a : ℕ) :
          |(Int.fract (x a)-r/(M:ℝ))*D r a| ≤ margin M K r q * D r a + (q:ℝ)^2/(M:ℝ)^2 := by
        rw [abs_mul,abs_of_nonneg (show 0≤D r a from kernel_nn _ _)]
        exact point (mem_range.mp hr) hp he _
      refine (sum_le_sum (fun a _ => hpoint a)).trans ?_
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hw).2])
        (margin_nn _ _ _ hp)) le_rfl
    · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)/M)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans hw
  rw [heq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum aux).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_range]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (margins M K hp he) (by positivity)) le_rfl) le_rfl).trans ?_
  unfold M K;push_cast
  field_simp
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ (q:ℝ)-1 by linarith)
    (Nat.cast_nonneg (α:=ℝ) A.card)) (by norm_num : (0:ℝ)≤1),
    mul_nonneg (mul_nonneg (show 0 ≤ (q:ℝ)-1 by linarith) hB) (pow_nonneg hp.le 5)]
end
end A397051Transfer.Grid
end

-- A397051/HyperKernel.lean
section
open Finset Real Salt.ExpSum
namespace A397051Transfer.Grid
noncomputable section

structure Sector (H D : ℝ) (a b : ℕ) : Prop where
  large : 100 ≤ D
  tall : D^250 ≤ H
  start : 2 ≤ a
  left : H ≤ D^3*a
  stop : a≤b
  right : (b:ℝ) ≤ D^2*H

variable {H D Y : ℝ} {a b : ℕ}

lemma Sector.Dpos (s : Sector H D a b) : 0 < D := by linarith [s.large]
lemma Sector.Done (s : Sector H D a b) : 1 ≤ D := by linarith [s.large]
lemma Sector.Hpos (s : Sector H D a b) : 0 < H :=
  (pow_pos s.Dpos _).trans_le s.tall
lemma Sector.Hsmall (s : Sector H D a b) (k : ℕ) (hk : k≤250) : D^k ≤ H :=
  (pow_le_pow_right₀ s.Done hk).trans s.tall

lemma Sector.bounds (s : Sector H D a b)
    (hl : H^2 ≤ D^2*Y) (hu : Y ≤ D^33*H^2)
    {m : ℕ} (hm : a < m) (hm' : m < b) :
    1/(D^11 * H) ≤ 2*Y/((m:ℝ)*(m+1)*(m+2)) ∧
    2*Y/((m:ℝ)*(m+1)*(m+2)) ≤ D^55 * (1/(D^11 * H)) := by
  have hd := s.Dpos
  have hh := s.Hpos
  have hmp : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hm
  have h1 := s.Done
  have hmh : H ≤ D^3*m := s.left.trans (by gcongr)
  have hb : (m:ℝ) + 2 ≤ D^3*H := by
    have h : (m:ℝ) ≤ D^2*H := (show (m:ℝ) ≤ b by exact_mod_cast hm'.le).trans s.right
    have h' : (2:ℝ) ≤ m := by exact_mod_cast (s.start.trans hm.le)
    exact (show (m:ℝ)+2 ≤ 2*(D^2*H) by linarith).trans
      ((mul_le_mul_of_nonneg_right (by linarith [s.large] : 2 ≤ D)
        (by positivity : 0 ≤ D^2*H)).trans (le_of_eq (by ring)))
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ (D^3*H)*(D^3*H)*(D^3*H) := by gcongr <;> linarith
      _ = H^2 * (D^9*H) := by ring
      _ ≤ 2*(D^2*Y)*(D^9*H) :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg H]) (by positivity)
      _ = _ := by ring
  · rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 2*(D^33*H^2)*(D^11*H) := by gcongr
      _ = 2*D^44*H^3 := by ring
      _ ≤ D^2*D^44*(D^3*m)^3 := by gcongr; nlinarith [s.large]
      _ = D^55*((m:ℝ)*m*m) := by ring
      _ ≤ _ := by gcongr <;> linarith

theorem sector_sum (s : Sector H D a b) (hl : H^2 ≤ D^2*Y) (hu : Y ≤ D^33*H^2) :
    ‖∑ m ∈ Ioc a b, phase (Y / m)‖ ≤ H / D^42 := by
  have hd := s.Dpos
  have hh := s.Hpos
  have h1 := s.Done
  let lam := 1/(D^11*H)
  have hp : 0 < lam := by unfold lam; positivity
  have hs := vdC_second_derivative (f:=fun m => Y/m) (c:=D^55)
    s.stop hp (one_le_pow₀ h1) (by
      intro m hm hm'
      rw [reciprocal_difference Y (Nat.zero_lt_of_lt hm)]
      exact (s.bounds hl hu hm hm').1) (by
      intro m hm hm'
      rw [reciprocal_difference Y (Nat.zero_lt_of_lt hm)]
      exact (s.bounds hl hu hm hm').2)
  simp_rw [phase_e]
  apply hs.trans
  have hy : √lam ≤ 1 / √H := by
    apply Real.sqrt_le_iff.mpr
    rw [div_pow,one_pow,Real.sq_sqrt hh.le]
    exact ⟨by positivity,one_div_le_one_div_of_le hh (le_mul_of_one_le_left hh.le (one_le_pow₀ h1))⟩
  have hx : 1/√lam ≤ D^6 * √H := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,one_pow,Real.sq_sqrt hp.le,one_div,show lam⁻¹=D^11*H by unfold lam;simp,
      mul_pow,←pow_mul,sq_sqrt hh.le]
    gcongr; norm_num
  have hz : D^55 * (b-a:ℝ) * √lam ≤ D^57 * √H := by
    calc
      _ ≤ D^55*(D^2*H)*(1/√H) := by
        have hba : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast s.stop)
        gcongr
        exact (sub_le_self _ (Nat.cast_nonneg _)).trans s.right
      _ = _ := by field_simp;rw [sq_sqrt hh.le]
  have hv : D^6 * √H ≤ D^57 * √H := by gcongr;norm_num
  refine le_trans (b:=16*(D^57 * √H)) (by linarith only [hz,hx,hv]) ?_
  rw [le_div_iff₀ (by positivity)]
  have hsq : D^100 ≤ √H := by
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul]
    exact s.Hsmall _ (by decide)
  calc
    _ ≤ D*(D^57 * √H)*D^42 := by gcongr; linarith [s.large]
    _ = D^100 * √H := by ring
    _ ≤ √H * √H := by gcongr
    _ = H := Real.mul_self_sqrt hh.le

theorem sector_discrepancy {d : ℕ} (s : Sector H d a b)
    (hl : H^2 ≤ (d:ℝ)^2*Y) (hu : Y ≤ d*H^2) :
    |(∑ m ∈ Ioc a b, Int.fract (Y/m)) - ((Ioc a b).card:ℝ) * average ((d^8)^4)| ≤
      H / (d:ℝ)^5 := by
  have hd := s.Dpos
  have hd' : 0 < d := by exact_mod_cast hd
  have hh := s.Hpos
  have h1 := s.Done
  have hy : 0 < Y := pos_of_mul_pos_right ((pow_pos hh 2).trans_le hl) (by positivity)
  have h : Strong (Ioc a b) (fun m => Y/m) ((d^8)^4) (H/(d:ℝ)^42) := by
    intro k hk hk'
    have hkl : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hku : (k:ℝ) ≤ (d:ℝ)^32 := by exact_mod_cast (show k ≤ d^32 by rw [←pow_mul] at hk';exact hk'.le)
    simp_rw [div_mul_eq_mul_div]
    apply sector_sum s
    · exact hl.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hy.le hkl) (by positivity))
    · exact (mul_le_mul hu hku (by positivity) (by positivity)).trans (le_of_eq (by ring))
  refine (discrepancy (by positivity) (by positivity) h).trans ?_
  rw [Nat.card_Ioc,Nat.cast_sub s.stop,Nat.cast_pow]
  have hm : (b:ℝ)-a ≤ (d:ℝ)^2*H := (sub_le_self _ (Nat.cast_nonneg _)).trans s.right
  refine le_trans (b:=4*((((d:ℝ)^8)^4 * (H/(d:ℝ)^42)) + (d:ℝ)^2*H/(d:ℝ)^8)) (by gcongr) ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right s.large (by positivity : 0≤(d:ℝ)^4),
    one_le_pow₀ h1 (n:=4)]

end
end A397051Transfer.Grid
end

-- A397051/PrimeBlocks.lean
section

open Finset Real
namespace A397051Transfer
noncomputable section

lemma weighted_primes_le {z : ℕ} (hz : 1 ≤ z) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) :
    ∑ p ∈ P, log (p:ℝ)/p ≤ 2*log (z:ℝ) := by
  have hz' : (0:ℝ)<z := by exact_mod_cast hz
  have hcount : ∀ n ∈ Ioc 0 z,
      (∑ p ∈ P, if p ∣ n then log (p:ℝ) else 0) ≤ log (z:ℝ) := by
    intro n hn
    obtain ⟨hn0,hnz⟩ := mem_Ioc.mp hn
    have hsub : (P.filter (· ∣ n)) ⊆ n.primeFactors :=
      fun p hp => Nat.mem_primeFactors.mpr
        ⟨(hP p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2,hn0.ne'⟩
    rw [←sum_filter]
    have hl : ∀ p ∈ n.primeFactors, 0 ≤ log (p:ℝ) := by
      intro p hp
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (f:=fun p : ℕ => log (p:ℝ))
        (fun p hp _ => hl p hp)) ?_
    rw [← Real.log_prod (s:=n.primeFactors) (f:=fun p => (p:ℝ)) (fun p hp => by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    apply Real.log_le_log (Finset.prod_pos (fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos))
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)).trans hnz
  have hh := sum_le_sum hcount
  rw [sum_comm,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at hh
  have hh' : ∑ p ∈ P, ((z/p:ℕ):ℝ) * log (p:ℝ) ≤ z * log (z:ℝ) := by
    refine le_trans (le_of_eq ?_) hh
    exact sum_congr rfl fun p _ => by
      rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  apply le_of_mul_le_mul_left _ hz'
  rw [mul_left_comm (z:ℝ) 2,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp',hpz⟩ := hP p hp
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp'.pos
  have h₁ : z ≤ 2 * (z/p) * p := by
    have ha := Nat.lt_div_mul_add (a:=z) hp'.pos
    have hb : p ≤ (z/p)*p := Nat.le_mul_of_pos_left _ (Nat.div_pos hpz hp'.pos)
    rw [mul_assoc]
    omega
  have h₂ : (z:ℝ) / p ≤ 2 * ((z/p:ℕ):ℝ) := by
    rw [div_le_iff₀ hp0]
    exact_mod_cast h₁
  have h₃ := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.pos)
  calc
    _ = (z:ℝ)/p * log (p:ℝ) := by ring
    _ ≤ _ := by rw [←mul_assoc]; gcongr

lemma prime_block_bound {z : ℕ} (hz : 1<z) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z ∧ z.sqrt < p) :
    ∑ p ∈ P, 1/(p:ℝ) ≤ 4 := by
  have h := weighted_primes_le hz.le (P:=P) (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
  have hl := log_pos (show (1:ℝ)<z by exact_mod_cast hz)
  apply le_of_mul_le_mul_left _ hl
  calc
    _ ≤ 2 * ∑ p ∈ P, log (p:ℝ) / p := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p hp
      have hs := Nat.sqrt_lt.mp (hP p hp).2.2
      have he : (z:ℝ) ≤ (p:ℝ)^2 := by
        rw [sq]
        exact_mod_cast hs.le
      have hlog := log_le_log (show (0:ℝ)<z by exact_mod_cast hz.le) he
      rw [Real.log_pow,Nat.cast_ofNat] at hlog
      rw [mul_one_div,←mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog (by positivity)
    _ ≤ _ := by linarith

theorem positive_block {z : ℕ} (hz : 1<z) {P : Finset ℕ} {g : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z ∧ z.sqrt < p)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 3/4 ∧ g p ≤ 2/p) :
    ∏ p ∈ P, (1 + 2*g p) ≤ exp 96 * ∏ p ∈ P, (1 - g p) := by
  have hs : ∑ p ∈ P, g p ≤ 8 := by
    have h := prime_block_bound hz hP
    calc
      _ ≤ ∑ p ∈ P, 2*(1/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        rw [mul_one_div]
        exact (hg p hp).2.2
      _ ≤ _ := by rw [←mul_sum]; linarith
  have hp0 : 0 ≤ ∏ p ∈ P, (1-g p) :=
    prod_nonneg (fun p hp => sub_nonneg.mpr ((hg p hp).2.1.trans (by norm_num)))
  have aux : ∀ p ∈ P, 1 + 2*g p ≤ exp (12*g p) * (1 - g p) := by
    intro p hp
    obtain ⟨hl,hh,_⟩ := hg p hp
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (12*g p))
      (by linarith : 0 ≤ 1-g p)
    nlinarith
  calc
    _ ≤ ∏ p ∈ P, exp (12*g p)*(1-g p) :=
      prod_le_prod (fun p hp => by have := (hg p hp).1; positivity) aux
    _ ≤ _ := by
      rw [prod_mul_distrib,←Real.exp_sum,←mul_sum]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hp0

end
end A397051Transfer
end

-- A397051/BrunBlock.lean
section
open Finset Real
namespace A397051Transfer.Brun
noncomputable section
open scoped Classical
variable {α : Type*}
def sift (f : α → ℕ) (V : Finset α) (P : Finset ℕ) := V.filter fun x => ∀ p ∈ P, ¬p ∣ f x
def meet (f : α → ℕ) (V : Finset α) (P : Finset ℕ) := V.filter fun x => ∀ p ∈ P, p ∣ f x
def mass (g : ℕ → ℝ) (P : Finset ℕ) := ∏ p ∈ P, (1-g p)
def extra (g : ℕ → ℝ) (P : Finset ℕ) := ∏ p ∈ P, (1+2*g p)
def err (f : α → ℕ) (V : Finset α) (Y : ℝ) (g : ℕ → ℝ) (S : Finset ℕ) :=
  |((meet f V S).card:ℝ) - Y * ∏ p ∈ S, g p|
def cut (P : Finset ℕ) (K : ℕ) := P.powerset.filter (fun S => S.card ≤ K)

lemma sift_insert (f : α → ℕ) (V : Finset α) (p : ℕ) (P : Finset ℕ) :
    ((sift f V (insert p P)).card:ℝ) =
      ((sift f V P).card:ℝ) - ((sift f (V.filter (fun x => p ∣ f x)) P).card:ℝ) := by
  have he : sift f V (insert p P) = (sift f V P).filter (fun x => ¬p ∣ f x) := by
    ext x; simp [sift]; tauto
  have he' : sift f (V.filter (fun x => p ∣ f x)) P = (sift f V P).filter (fun x => p ∣ f x) := by
    ext x; simp [sift]; tauto
  rw [he,he',eq_sub_iff_add_eq,add_comm]
  exact_mod_cast card_filter_add_card_filter_not (s:=sift f V P) (fun x => p ∣ f x)

lemma cut_insert (f : α → ℕ) (V : Finset α) (Y : ℝ) (g : ℕ → ℝ)
    {p : ℕ} {P : Finset ℕ} (hp : p ∉ P) (K : ℕ) :
    ∑ S ∈ cut (insert p P) (K+1), err f V Y g S =
      (∑ S ∈ cut P (K+1), err f V Y g S) +
      ∑ S ∈ cut P K, err f (V.filter (fun x => p ∣ f x)) (Y*g p) g S := by
  unfold cut
  rw [sum_filter,sum_filter,sum_filter,sum_powerset_insert hp]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro S hS
  have h : p ∉ S := fun a => hp (mem_powerset.mp hS a)
  have he : meet f V (insert p S) = meet f (V.filter (fun x => p ∣ f x)) S := by
    ext x; simp [meet,and_assoc]
  simp only [card_insert_of_notMem h,Nat.add_le_add_iff_right,err,he,prod_insert h,mul_assoc]

theorem truncate (f : α → ℕ) (g : ℕ → ℝ) (P : Finset ℕ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1)
    (V : Finset α) {Y : ℝ} (hY : 0 ≤ Y) (K : ℕ) :
    |((sift f V P).card:ℝ) - Y*mass g P| ≤
      Y * (1/2:ℝ)^K * extra g P + ∑ S ∈ cut P K, err f V Y g S := by
  induction P using Finset.induction_on generalizing V Y K with
  | empty =>
    have he : cut ∅ K = {∅} := by ext S; simp [cut]; rintro rfl; simp
    simp [he,sift,meet,err,mass,extra]
    positivity
  | @insert p P hp ih =>
    have h₁ := hg p (mem_insert_self _ _)
    have h' := fun q hq => hg q (mem_insert_of_mem hq)
    cases K with
    | zero =>
      have hcut : cut (insert p P) 0 = {∅} := by ext S; simp [cut]; rintro rfl; simp
      have hb : 1 ≤ extra g (insert p P) :=
        Finset.one_le_prod (fun q hq => by linarith [(hg q hq).1])
      have hm : 0 ≤ mass g (insert p P) :=
        prod_nonneg (fun q hq => sub_nonneg.mpr (hg q hq).2)
      have hm' : mass g (insert p P) ≤ 1 :=
        prod_le_one (fun q hq => sub_nonneg.mpr (hg q hq).2)
          (fun q hq => sub_le_self _ (hg q hq).1)
      have hv : ((sift f V (insert p P)).card:ℝ) ≤ V.card :=
        by exact_mod_cast card_le_card (filter_subset _ _)
      have e : err f V Y g ∅ = |(V.card:ℝ)-Y| := by simp [err,meet]
      rw [hcut,sum_singleton,e,pow_zero,mul_one]
      have hh := le_mul_of_one_le_right hY hb
      apply abs_le.mpr
      constructor
      · linarith [mul_le_of_le_one_right hY hm',abs_nonneg ((V.card:ℝ)-Y),
          Nat.cast_nonneg (α:=ℝ) (sift f V (insert p P)).card]
      · linarith [mul_nonneg hY hm,le_abs_self ((V.card:ℝ)-Y)]
    | succ K =>
      have he : mass g (insert p P) = (1-g p)*mass g P := prod_insert hp
      have he' : extra g (insert p P) = (1+2*g p)*extra g P := prod_insert hp
      rw [he,he',sift_insert,cut_insert _ _ _ _ hp K]
      rw [show ∀ a b : ℝ, a-b-Y*((1-g p)*mass g P) =
          (a-Y*mass g P)-(b-Y*g p*mass g P) from fun a b => by ring]
      refine (abs_sub _ _).trans ((add_le_add (ih h' V hY (K+1))
        (ih h' _ (mul_nonneg hY h₁.1) K)).trans (le_of_eq ?_))
      ring

end
end A397051Transfer.Brun
end

-- A397051/BrunCollect.lean
section
open Finset Real
namespace A397051Transfer.Brun
noncomputable section
open scoped Classical
variable {α : Type*}
def val (S : Finset ℕ) := ∏ p ∈ S, p
def support (P : Finset ℕ) (D : ℕ) := P.powerset.filter (fun S => val S ≤ D)
def level (z K : ℕ) := z^(2*(K+200))
def fee (K : ℕ) : ℝ := 2^193*(1/2:ℝ)^K

lemma level_step (z K : ℕ) :
    z^K * level z.sqrt (K+200) ≤ level z K := by
  unfold level
  rw [pow_mul,sq]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sqrt_le z) _)).trans
    (by rw [←pow_add,show K+(K+200+200) = 2*(K+200) by omega])

lemma fee_step (K : ℕ) :
    ((1/2:ℝ)^K+fee (K+200)) * Real.exp 96 ≤ fee K := by
  have hh : Real.exp 96 ≤ (2:ℝ)^192 := by
    rw [show (96:ℝ)=↑(96:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos 1).le (Real.exp_one_lt_three.le) 96).trans (by norm_num)
  unfold fee
  rw [pow_add]
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  nlinarith only [show (0:ℝ) ≤ (1/2:ℝ)^K by positivity]

lemma cut_sum {P : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p) (K : ℕ) :
    (∑ S ∈ cut P K, ∏ p ∈ S, g p) ≤ extra g P := by
  unfold extra
  rw [prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show cut P K ⊆ P.powerset from filter_subset _ _)
    (fun S hS _ => prod_nonneg (fun p hp =>
      mul_nonneg (by norm_num : (0:ℝ)≤2) (hg p (mem_powerset.mp hS hp)))))
  apply sum_le_sum
  intro S hS
  have h := mem_powerset.mp (mem_filter.mp hS).1
  exact prod_le_prod (fun p hp => hg p (h hp)) (fun p hp => by linarith [hg p (h hp)])

lemma support_sum {P B : Finset ℕ} (hpb : Disjoint P B) {z : ℕ} (hz : 0 < z)
    (hB : ∀ p ∈ B, p ≤ z) (K : ℕ) (E : Finset ℕ → ℝ) (hE : ∀ S, 0 ≤ E S) :
    ∑ S ∈ cut B K, ∑ T ∈ support P (level z.sqrt (K+200)), E (S ∪ T) ≤
       ∑ T ∈ support (B ∪ P) (level z K), E T := by
  let V := cut B K ×ˢ support P (level z.sqrt (K+200))
  let F (w : Finset ℕ × Finset ℕ) := w.1 ∪ w.2
  have spec (w) (hw : w ∈ V) :
      B ∩ F w = w.1 ∧ P ∩ F w = w.2 ∧ F w ∈ support (B ∪ P) (level z K) := by
    obtain ⟨hs,ht⟩ := mem_product.mp hw
    obtain ⟨hs₀,hs₁⟩ := mem_filter.mp hs
    obtain ⟨ht₀,ht₁⟩ := mem_filter.mp ht
    have hs' := mem_powerset.mp hs₀
    have ht' := mem_powerset.mp ht₀
    have he : w.1 ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp (hpb.symm.mono_left hs')
    have he' : w.2 ∩ B = ∅ := disjoint_iff_inter_eq_empty.mp (hpb.mono_left ht')
    refine ⟨?_,?_,mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union hs' ht'),?_⟩⟩
    · unfold F; rw [inter_union_distrib_left,inter_comm B w.2,he',union_empty,
        inter_eq_right.mpr hs']
    · unfold F; rw [inter_union_distrib_left,inter_comm P w.1,he,empty_union,
        inter_eq_right.mpr ht']
    · have hb : val w.1 ≤ z^K :=
        (prod_le_pow_card _ _ _ (fun p hp => hB p (hs' hp))).trans
          (Nat.pow_le_pow_right hz hs₁)
      unfold F; rw [val,prod_union (hpb.symm.mono hs' ht')]
      exact (Nat.mul_le_mul hb ht₁).trans (level_step _ _)
  have inj : Set.InjOn F V := by
    intro a ha b hb he
    apply Prod.ext
    · rw [←(spec a ha).1,←(spec b hb).1,he]
    · rw [←(spec a ha).2.1,←(spec b hb).2.1,he]
  have sub : V.image F ⊆ support (B ∪ P) (level z K) := by
    intro S hS
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hS
    exact (spec w hw).2.2
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub (fun S _ _ => hE S))
  rw [sum_image inj]
  exact (sum_product (cut B K) (support P (level z.sqrt (K+200))) (fun x => E (F x))).symm

end
end A397051Transfer.Brun
end

-- A397051/Brun.lean
section
open Finset Real
namespace A397051Transfer.Brun
noncomputable section
open scoped Classical
variable {α : Type*}

def Valid (z : ℕ) (g : ℕ → ℝ) (P : Finset ℕ) :=
  ∀ p ∈ P, p.Prime ∧ p ≤ z ∧ 0 ≤ g p ∧ g p ≤ 3/4 ∧ g p ≤ 2/p

lemma mass_nonneg {P : Finset ℕ} {g : ℕ → ℝ} {z : ℕ} (hg : Valid z g P) :
    0 ≤ mass g P := by
  apply prod_nonneg
  intro p hp
  linarith [(hg p hp).2.2.2.1]

theorem recursive_bound (f : α → ℕ) (g : ℕ → ℝ) {z : ℕ} (hz : 0 < z)
    {P : Finset ℕ} (hg : Valid z g P) (V : Finset α) {Y : ℝ} (hY : 0 ≤ Y) (K : ℕ) :
    |((sift f V P).card:ℝ) - Y * mass g P| ≤
      Y * fee K * mass g P + ∑ S ∈ support P (level z K), err f V Y g S := by
  induction z using Nat.strong_induction_on generalizing P V Y K with
  | h z ih =>
    by_cases hz' : 1 < z
    · let A := P.filter (fun p => p ≤ z.sqrt)
      let B := P.filter (fun p => z.sqrt < p)
      have hu : B ∪ A = P := by ext p; simp [B,A]; grind
      have hd : Disjoint A B := disjoint_left.mpr (fun p ha hb =>
        (not_lt.mpr (mem_filter.mp ha).2) (mem_filter.mp hb).2)
      have ha : Valid z.sqrt g A := by
        intro p hp
        obtain ⟨hr,hl⟩ := mem_filter.mp hp
        exact ⟨(hg p hr).1,hl,(hg p hr).2.2⟩
      have hb : Valid z g B := fun p hp => hg p (mem_filter.mp hp).1
      have hbp : ∀ p ∈ B, 0 ≤ g p := fun p hp => (hb p hp).2.2.1
      have hma := mass_nonneg ha
      have hmb := mass_nonneg hb
      have he : extra g B ≤ exp 96 * mass g B :=
        positive_block hz' (fun p hp => ⟨(hb p hp).1,(hb p hp).2.1,(mem_filter.mp hp).2⟩)
          (fun p hp => (hb p hp).2.2)
      have hem : mass g P = mass g A * mass g B :=
        by rw [←hu,mass,prod_union hd.symm,mul_comm]; rfl
      have hs : sift f V P = sift f (sift f V A) B := by
        rw [←hu]
        ext x; simp only [sift,mem_filter,mem_union]; grind
      have htr := truncate f g B
        (fun p hp => ⟨hbp p hp,(hb p hp).2.2.2.1.trans (by norm_num)⟩)
        (sift f V A) (mul_nonneg hY hma) K
      rw [hs,hem,←mul_assoc]
      apply htr.trans
      have hi (S : Finset ℕ) (hS : S ∈ cut B K) :
          err f (sift f V A) (Y*mass g A) g S ≤
          Y * fee (K+200) * mass g A * (∏ p ∈ S, g p) +
            ∑ T ∈ support A (level z.sqrt (K+200)), err f V Y g (S∪T) := by
        have ss := mem_powerset.mp (mem_filter.mp hS).1
        have he : meet f (sift f V A) S = sift f (meet f V S) A := by
          ext x; simp only [meet,sift,mem_filter]; tauto
        have hπ := prod_nonneg (f:=g) (fun p hp => hbp p (ss hp))
        have h := ih z.sqrt (Nat.sqrt_lt_self hz') (Nat.sqrt_pos.mpr hz)
          ha (meet f V S) (mul_nonneg hY hπ) (K+200)
        unfold err
        rw [he,mul_right_comm Y]
        refine h.trans (le_of_eq ?_)
        refine congrArg₂ (· + ·) (by ring) (sum_congr rfl ?_)
        intro T hT
        have st := mem_powerset.mp (mem_filter.mp hT).1
        have he : meet f (meet f V S) T = meet f V (S ∪ T) := by
          ext x; simp only [meet,mem_filter,mem_union]; grind
        rw [err,he,prod_union (hd.symm.mono ss st),mul_assoc]
      refine le_trans (add_le_add le_rfl (sum_le_sum hi)) ?_
      rw [sum_add_distrib,←mul_sum,←add_assoc]
      have hσ := support_sum hd hz (fun p hp => (hb p hp).2.1) K
        (err f V Y g) (fun _ => abs_nonneg _)
      rw [hu] at hσ
      refine add_le_add ?_ hσ
      have hfn : 0 ≤ fee (K+200) := by unfold fee; positivity
      refine le_trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (cut_sum hbp K) (by positivity))) ?_
      have hc := mul_le_mul_of_nonneg_left (fee_step K) (show 0≤Y*mass g A*mass g B by positivity)
      have he' := mul_le_mul_of_nonneg_left he
        (show 0≤Y*mass g A*((1/2:ℝ)^K+fee (K+200)) by positivity)
      linarith only [he',hc]
    · have hp : P = ∅ := eq_empty_of_forall_notMem (fun p h =>
        hz' ((hg p h).1.one_lt.trans_le (hg p h).2.1))
      have he : support ∅ (level z K) = {∅} := by
        have : 1 ≤ level z K := Nat.one_le_pow _ _ hz
        ext S
        unfold support
        rw [Finset.mem_filter,mem_powerset,mem_singleton]
        simp [val]
        rintro rfl
        simpa using this
      rw [hp,he,sum_singleton]
      simp [err,sift,meet,mass]
      unfold fee
      positivity

theorem fundamental (f : α → ℕ) (g : ℕ → ℝ) {z : ℕ} (hz : 0 < z)
    {P : Finset ℕ} (hg : Valid z g P) (V : Finset α) {Y : ℝ} (hY : 0 ≤ Y) :
    |((sift f V P).card:ℝ) - Y * mass g P| ≤
      Y / 2 * mass g P + ∑ S ∈ support P (z^800), err f V Y g S := by
  have hm := mass_nonneg hg
  refine (recursive_bound f g hz hg V hY 200).trans (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_right _ hm
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by norm_num [fee]) hY

end
end A397051Transfer.Brun
end

-- A397051/SieveMass.lean
section
open Finset Real
namespace A397051Transfer.Brun
noncomputable section
open scoped Classical

def g (p : ℕ) := (p:ℝ)⁻¹
def h (p : ℕ) := 1 - (1-g p)^2
def piP (z : ℕ) := mass g z.primesLE

lemma g_le {p : ℕ} (hp : p.Prime) : g p ≤ 1/2 := by
  rw [g,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

lemma gval {z : ℕ} {P : Finset ℕ} (hP : P ⊆ z.primesLE) : Valid z g P := by
  intro p hp
  obtain ⟨hx,hy⟩ := Nat.mem_primesLE.mp (hP hp)
  exact ⟨hy,hx,by unfold g; positivity,(g_le hy).trans (by norm_num),
    by rw [g,←one_div];gcongr;norm_num⟩

lemma hval (z : ℕ) : Valid z h z.primesLE := by
  intro p hp
  obtain ⟨hx,hy⟩ := Nat.mem_primesLE.mp hp
  have hg := g_le hy
  have h0 : 0 ≤ g p := by unfold g; positivity
  refine ⟨hy,hx,?_,?_,?_⟩
  · unfold h; nlinarith
  · unfold h; nlinarith
  · rw [show (2:ℝ)/p=2*g p by rw [g,div_eq_mul_inv],h]
    nlinarith

lemma hmass (z : ℕ) : mass h z.primesLE = piP z ^ 2 := by
  simp only [piP,mass,h,sub_sub_cancel,prod_pow]

lemma piP_pos (z : ℕ) : 0 < piP z := by
  unfold piP mass
  apply prod_pos
  intro p hp
  linarith [g_le (Nat.prime_of_mem_primesLE hp)]

lemma val_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : 0 < val P :=
  prod_pos (fun p hp => (hP p hp).pos)

lemma val_factors {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : (val P).primeFactors = P :=
  Nat.primeFactors_prod hP

lemma val_inj {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {A : Finset (Finset ℕ)} (hA : A ⊆ P.powerset) : Set.InjOn val A := by
  intro S hs T ht he
  rw [← val_factors (P:=S) (fun p hp => hP p (mem_powerset.mp (hA hs) hp)),
    ← val_factors (P:=T) (fun p hp => hP p (mem_powerset.mp (hA ht) hp)),he]

lemma prod_g (P : Finset ℕ) : ∏ p ∈ P, g p = (val P:ℝ)⁻¹ := by
  rw [val,Nat.cast_prod,←prod_inv_distrib]
  rfl

lemma upper_piP (z : ℕ) (hz : 1 ≤ z) : piP z * log (z:ℝ) ≤ 1 := by
  let F : ℕ →* ℝ := ⟨⟨g,by simp [g]⟩,by intro a b; simp [g,mul_comm]⟩
  have hf : ∀ {p : ℕ}, p.Prime → ‖F p‖ < 1 := by
    intro p hp
    change ‖g p‖ < 1
    rw [norm_of_nonneg (by unfold g;positivity)]
    exact (g_le hp).trans_lt (by norm_num)
  have ha := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hf (z+1)).2
  let A := (Icc 1 z).subtype (· ∈ (z+1).smoothNumbers)
  have hs := ha.summable.sum_le_tsum A (fun m _ => by change 0 ≤ g _; unfold g; positivity)
  rw [ha.tsum_eq,prod_inv_distrib] at hs
  have he : (harmonic z:ℝ) ≤ (piP z)⁻¹ := by
    refine le_trans (le_of_eq ?_) hs
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]
    exact (sum_subtype_of_mem (p:=(· ∈ (z+1).smoothNumbers)) g
      (fun i hi => Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hi).1
        (Nat.lt_succ_of_le (mem_Icc.mp hi).2))).symm
  have hlog := (log_le_log (show (0:ℝ)<z by exact_mod_cast hz)
    (show (z:ℝ) ≤ ((z+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ z)).trans (log_add_one_le_harmonic z)
  exact (mul_le_mul_of_nonneg_left (hlog.trans he) (piP_pos z).le).trans_eq
    (mul_inv_cancel₀ (piP_pos z).ne')

def plusMass (P : Finset ℕ) := ∏ p ∈ P, (1+g p)

lemma plus_moment {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ S ∈ P.powerset, g (val S) * log (val S:ℝ) ≤
    plusMass P * ∑ p ∈ P, log (p:ℝ)/p := by
  induction P using Finset.induction_on with
  | empty => simp [val]
  | @insert p P hp ih =>
    have hi := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have ht := ih hP'
    have hS (S) (h : S ∈ P.powerset) :
        g (val (insert p S)) * log (val (insert p S):ℝ) =
        g p * (g (val S) * log (val S:ℝ)) + (log (p:ℝ)/p) * g (val S) := by
      have he : val (insert p S) = p * val S := prod_insert (fun h' => hp (mem_powerset.mp h h'))
      have hsp := val_pos (fun q hq => hP' q (mem_powerset.mp h hq))
      rw [he,Nat.cast_mul,Real.log_mul (by exact_mod_cast hi.ne_zero)
        (by exact_mod_cast hsp.ne')]
      unfold g;rw [Nat.cast_mul,mul_inv];ring
    have hs : ∑ S ∈ P.powerset, g (val S) = plusMass P := by
      rw [plusMass,prod_one_add]
      exact sum_congr rfl (fun S _ => (prod_g S).symm)
    have h0 : 0 ≤ g p := by unfold g; positivity
    have h1 : 0 ≤ plusMass P := prod_nonneg (fun _ _ => by unfold g;positivity)
    have h2 : 0 ≤ log (p:ℝ)/p := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    rw [sum_powerset_insert hp,sum_congr rfl hS,sum_add_distrib,←mul_sum,←mul_sum,hs,
      show plusMass (insert p P)=(1+g p)*plusMass P from prod_insert hp,sum_insert hp]
    linarith only [ht,mul_le_mul_of_nonneg_left ht h0,mul_nonneg (mul_nonneg h0 h1) h2]

end
end A397051Transfer.Brun
end

-- A397051/Mertens.lean
section
open Finset Real
namespace A397051Transfer.Brun
noncomputable section
open scoped Classical

lemma plus_bound (z : ℕ) (hz : 1 < z) :
    plusMass z.primesLE ≤ 2*(1+4*log (z:ℝ)) := by
  let P := z.primesLE
  have hp (p : ℕ) (hx : p ∈ P) := Nat.prime_of_mem_primesLE hx
  have hm : 0 ≤ plusMass P := prod_nonneg (fun _ _ => by unfold g; positivity)
  have hq := plus_moment hp
  have ht := weighted_primes_le hz.le (P:=P) (fun p hx => (Nat.mem_primesLE.mp hx).symm)
  have hh := hq.trans (mul_le_mul_of_nonneg_left ht hm)
  have hl : 0 < log (z:ℝ) := Real.log_pos (by exact_mod_cast hz)
  have hs : ∑ S ∈ support P (z^4), g (val S) ≤ 1+4*log (z:ℝ) := by
    have H := harmonic_le_one_add_log (z^4)
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,Nat.cast_pow,log_pow,Nat.cast_ofNat] at H
    simp only [Rat.cast_inv,Rat.cast_natCast] at H
    have sub : (support P (z^4)).image val ⊆ Icc 1 (z^4) := by
      intro d hd
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
      obtain ⟨hr,he⟩ := mem_filter.mp hS
      exact mem_Icc.mpr ⟨val_pos (fun p h => hp p (mem_powerset.mp hr h)),he⟩
    rw [←sum_image (f:=g) (val_inj hp (show support P (z^4) ⊆ P.powerset from filter_subset _ _))]
    exact (sum_le_sum_of_subset_of_nonneg sub (f:=g) (fun _ _ _ => by unfold g;positivity)).trans H
  have he : ∑ S ∈ P.powerset, g (val S) = plusMass P := by
    rw [plusMass,prod_one_add]
    exact sum_congr rfl (fun S _ => (prod_g S).symm)
  have hb : (∑ S ∈ P.powerset, g (val S))*(4*log (z:ℝ)) ≤
      (∑ S ∈ P.powerset, g (val S) * log (val S:ℝ)) +
      (∑ S ∈ support P (z^4), g (val S))*(4*log (z:ℝ)) := by
    unfold support
    rw [sum_mul,sum_mul,sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro S _
    have h0 : 0 ≤ g (val S) := by unfold g; positivity
    split
    · exact le_add_of_nonneg_left (mul_nonneg h0 (Real.log_natCast_nonneg _))
    · rename_i h
      rw [add_zero]
      apply mul_le_mul_of_nonneg_left _ h0
      have h1 := log_le_log (show (0:ℝ)<(z:ℝ)^4 by positivity)
        (show (z:ℝ)^4 ≤ val S by exact_mod_cast (not_le.mp h).le)
      simpa using h1
  rw [he] at hb
  apply le_of_mul_le_mul_right _ hl
  change plusMass P * _ ≤ _
  linarith only [hb,hh,mul_le_mul_of_nonneg_right hs hl.le]

lemma telescope_product {z : ℕ} (hz : 1 ≤ z) :
    (∏ p ∈ Icc 2 z, (1 - (g p)^2)) = (z+1)/(2*(z:ℝ)) := by
  induction z, hz using Nat.le_induction with
  | base => norm_num
  | succ z hz ih =>
    rw [prod_Icc_succ_top (by omega),ih,g,Nat.cast_succ]
    have h : (0:ℝ)<z := by exact_mod_cast hz
    field_simp
    ring

theorem lower_piP {z : ℕ} (hz : 1 < z) : 1 ≤ piP z * (4*(1+4*log (z:ℝ))) := by
  have h0 : (0:ℝ)<z := by exact_mod_cast hz.le
  have hs : z.primesLE ⊆ Icc 2 z := fun p h =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).two_le,(Nat.mem_primesLE.mp h).1⟩
  have ht : (1:ℝ)/2 ≤ piP z * plusMass z.primesLE := by
    rw [piP,mass,plusMass,←prod_mul_distrib]
    have he (p : ℕ) : (1-g p)*(1+g p) = 1-g p^2 := by ring
    simp_rw [he]
    refine le_trans ?_ (prod_le_prod_of_subset_of_le_one hs ?_
      (fun p _ _ => sub_le_self _ (sq_nonneg _)))
    · rw [telescope_product hz.le]
      field_simp
      linarith
    · intro p hp
      have hl : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by have := mem_Icc.mp hp;omega)
      have h1 : g p ≤ 1 := inv_le_one_of_one_le₀ hl
      have h2 : 0 ≤ g p := by unfold g;positivity
      nlinarith
  linarith only [ht,mul_le_mul_of_nonneg_left (plus_bound z hz) (piP_pos z).le]

def sieving (z : ℕ) := z.primesLE.filter (fun p => 5 < p)
lemma sieving_sub (z : ℕ) : sieving z ⊆ z.primesLE := filter_subset _ _
lemma upper_sieving {z : ℕ} (hz : 5 ≤ z) : mass g (sieving z) * log (z:ℝ) ≤ 4 := by
  have he : z.primesLE = ({2,3,5} : Finset ℕ) ∪ sieving z := by
    ext p
    simp only [sieving,mem_union,mem_insert,mem_singleton,mem_filter,Nat.mem_primesLE]
    by_cases h : 5 < p
    · grind
    · have hr : p.Prime ↔ p=2 ∨ p=3 ∨ p=5 := by interval_cases p <;> decide
      grind
  have hd : Disjoint ({2,3,5} : Finset ℕ) (sieving z) := by
    apply disjoint_left.mpr
    intro p hp hp'
    simp only [mem_insert,mem_singleton] at hp
    have := (mem_filter.mp hp').2; omega
  have h := upper_piP z (by omega)
  rw [piP,he,mass,prod_union hd] at h
  have hm : mass g {2,3,5} = 4/15 := by norm_num [mass,g]
  change mass g {2,3,5} * mass g (sieving z) * _ ≤ _ at h
  rw [hm] at h;linarith

end
end A397051Transfer.Brun
end

-- A397051/SieveOne.lean
section
open Real Finset Filter
namespace A397051Transfer.Brun
noncomputable section
open scoped Classical

lemma prod_dvd {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (x : ℕ) :
    (∀ p ∈ S, p ∣ x) ↔ val S ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp [val]
  | @insert p S hp ih =>
    have h := hs p (mem_insert_self _ _)
    have hr : ∀ q ∈ S, q.Prime := fun q hq => hs _ (mem_insert_of_mem hq)
    have hc : p.Coprime (val S) :=
      Nat.Coprime.prod_right (fun q hq => (Nat.coprime_primes h (hr q hq)).mpr
        (by rintro rfl;exact hp hq))
    rw [forall_mem_insert,ih hr,show val (insert p S) = p*val S from prod_insert hp]
    exact ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩⟩

lemma meet_eq {α : Type*} (f : α → ℕ) (V : Finset α) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime) :
    meet f V S = V.filter (fun x => val S ∣ f x) := by
  ext x; simp only [meet,mem_filter,prod_dvd hs]

lemma support_card {P : Finset ℕ} {D : ℕ} (hp : ∀ p ∈ P, p.Prime) :
    (support P D).card ≤ D := by
  have hs : support P D ⊆ P.powerset := filter_subset _ _
  have he : (support P D).image val ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨val_pos (fun p h => hp p (mem_powerset.mp (hs hS) h)),(mem_filter.mp hS).2⟩
  have hc := card_le_card he
  rw [card_image_of_injOn (val_inj hp hs),Nat.card_Icc] at hc
  omega

lemma support_primes {P : Finset ℕ} {D : ℕ} (hp : ∀ p ∈ P, p.Prime)
    {S : Finset ℕ} (hs : S ∈ support P D) : ∀ p ∈ S, p.Prime :=
  fun p h => hp p (mem_powerset.mp (mem_filter.mp hs).1 h)

lemma div_approx {m d : ℕ} (hd : 0<d) :
    |((m/d:ℕ):ℝ) - m/(d:ℝ)| ≤ 1 := by
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  have hb : (m:ℝ)/d ≤ ((m/d:ℕ):ℝ) + 1 := by
    rw [div_le_iff₀ hp,add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a:=m) hd).le
  exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_div_le (m:=m) (n:=d) (α:=ℝ)]⟩

lemma count_multiples {a b d : ℕ} (hab : a ≤ b) :
    (((Ioc a b).filter (fun i => d ∣ i)).card:ℝ) = ((b/d:ℕ):ℝ)-((a/d:ℕ):ℝ) := by
  have he : ((Ioc a b).filter (fun i => d ∣ i)).card + a/d = b/d := by
    rw [←Nat.Ioc_filter_dvd_card_eq_div a,←Nat.Ioc_filter_dvd_card_eq_div b,
      ←Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab,filter_union,card_union_of_disjoint,add_comm]
    exact disjoint_left.mpr (fun i hi hj => by
      have h₁ := (mem_Ioc.mp (mem_filter.mp hi).1).2
      have h₂ := (mem_Ioc.mp (mem_filter.mp hj).1).1; omega)
  rw [eq_sub_iff_add_eq];exact_mod_cast he

lemma is_sift {z x : ℕ} (hx : 0<x) :
    Rough z x ↔ ∀ p ∈ z.primesLE, ¬p ∣ x :=
  ⟨fun r p h h' => (not_lt.mpr (Nat.mem_primesLE.mp h).1)
    (r.2 p (Nat.prime_of_mem_primesLE h) h'),
    fun r => ⟨hx,fun p hp h => lt_of_not_ge (fun a => r p (Nat.mem_primesLE.mpr ⟨a,hp⟩) h)⟩⟩

theorem interval_lower {z : ℕ} (hz : 0 < z) (a H : ℕ) :
    H/2 * piP z ≤ (((Ioc a (a+H)).filter (Rough z)).card:ℝ)+2*(z:ℝ)^800 := by
  have ht := fundamental id g hz (gval (subset_refl _)) (Ioc a (a+H)) (Nat.cast_nonneg H)
  have hp (p : ℕ) (h : p ∈ z.primesLE) := Nat.prime_of_mem_primesLE h
  have hu (S : Finset ℕ) (h : S ∈ support z.primesLE (z^800)) :
      err id (Ioc a (a+H)) H g S ≤ 2 := by
    have hS := support_primes hp h
    rw [err,prod_g,meet_eq id _ hS]
    simp only [id_eq]
    rw [count_multiples (by omega)]
    have h₁ := div_approx (m:=a+H) (val_pos hS)
    have h₂ := div_approx (m:=a) (val_pos hS)
    rw [Nat.cast_add,add_div] at h₁
    rw [←div_eq_mul_inv]
    exact abs_le.mpr ⟨by linarith [abs_le.mp h₁,abs_le.mp h₂],
      by linarith [abs_le.mp h₁,abs_le.mp h₂]⟩
  have hc := sum_le_card_nsmul _ _ _ hu
  have hs : ((support z.primesLE (z^800)).card:ℝ) ≤ (z:ℝ)^800 := by
    exact_mod_cast support_card (D:=z^800) hp
  have he : sift id (Ioc a (a+H)) z.primesLE = (Ioc a (a+H)).filter (Rough z) := by
    ext x; rw [sift,mem_filter,mem_filter]
    exact and_congr_right fun hx => (is_sift (Nat.zero_lt_of_lt (mem_Ioc.mp hx).1)).symm
  rw [he] at ht
  rw [nsmul_eq_mul] at hc
  unfold piP
  linarith only [(abs_le.mp ht).1,hc,hs]

def blockSet (h w Q : ℕ) (R : Finset ℕ) :=
  (range (10^(h+h))).filter (fun m => ds (10^(h+h)*w+m)%Q ∈ R)
def blockSift (h w z Q : ℕ) (R : Finset ℕ) :=
  sift (fun m => 10^(h+h)*w+m) (blockSet h w Q R) (sieving z)

lemma block_upper {z Q h w : ℕ} (hz : 0 < z) (R : Finset ℕ) :
    ((blockSift h w z Q R).card:ℝ) ≤
      2*((R.card:ℝ)/Q * 10^(h+h)) * mass g (sieving z) +
        ∑ d ∈ moduli (z^800), |(hitCount h w Q R d:ℝ) - (R.card:ℝ)/Q * 10^(h+h)/d| := by
  let f (m : ℕ) := 10^(h+h)*w+m
  let Y := (R.card:ℝ)/Q * 10^(h+h)
  have hy : 0 ≤ Y := by unfold Y; positivity
  let P := sieving z
  let A := support P (z^800)
  have hp (p : ℕ) (h : p ∈ P) := Nat.prime_of_mem_primesLE (sieving_sub z h)
  have hs : A ⊆ P.powerset := filter_subset _ _
  have sub : A.image val ⊆ moduli (z^800) := by
    intro d hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    have hsp := support_primes hp hS
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨val_pos hsp,(mem_filter.mp hS).2⟩,?_⟩
    apply Nat.Coprime.prod_left
    intro p h
    have h₁ := (mem_filter.mp (mem_powerset.mp (hs hS) h)).2
    rw [show 30=2*(3*5) by decide,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,
      Nat.coprime_primes (hsp p h) Nat.prime_two,Nat.coprime_primes (hsp p h) Nat.prime_three,
      Nat.coprime_primes (hsp p h) (by decide : Nat.Prime 5)]
    omega
  have hT := fundamental f g hz (gval (sieving_sub z)) (blockSet h w Q R) hy
  have hm := mass_nonneg (gval (sieving_sub z))
  refine le_trans (b:=2*Y * mass g P + ∑ d ∈ A.image val, |(hitCount h w Q R d:ℝ) - Y/d|)
    ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)))
  rw [sum_image (val_inj hp hs)]
  have he (S : Finset ℕ) (hS : S ∈ A) :
      |(hitCount h w Q R (val S):ℝ)-Y/val S| = err f (blockSet h w Q R) Y g S := by
    rw [err,meet_eq _ _ (support_primes hp hS),prod_g,div_eq_mul_inv]
    simp only [hitCount,blockSet,f,filter_filter]
  rw [sum_congr rfl he]
  change ((sift f (blockSet h w Q R) P).card:ℝ) ≤ _
  unfold P A
  linarith only [(abs_le.mp hT).2,mul_nonneg hy hm]
end
end A397051Transfer.Brun
end

-- A397051/SectorCount.lean
section
open Finset Real Filter
namespace A397051Transfer.Grid
noncomputable section

def box (X L A B : ℕ) :=
  (Ioc A B ×ˢ Ioc 0 (X+L)).filter (fun v => v.1*v.2 ∈ Ioc X (X+L))

def pairs (V : Finset (ℕ × ℕ)) (r s : ℕ) : ℝ :=
  ∑ v ∈ V, if r∣v.1 ∧ s∣v.2 then 1 else 0

lemma scale_strip (X L a s : ℕ) (ha : 0 < a) :
    (∑ b ∈ Ioc 0 (X+L), if a*b ∈ Ioc X (X+L) then
      (if s∣b then (1:ℝ) else 0) else 0) =
      (((X+L)/a/s:ℕ):ℝ)-((X/a/s:ℕ):ℝ) := by
  have e : ((Ioc 0 (X+L)).filter (fun b => a*b ∈ Ioc X (X+L))) =
      Ioc (X/a) ((X+L)/a) := by
    ext b
    rw [mem_filter,mem_Ioc,mem_Ioc,mem_Ioc,Nat.div_lt_iff_lt_mul ha,Nat.le_div_iff_mul_le ha,
      mul_comm b a]
    refine ⟨fun x => x.2,fun h => ⟨⟨?_,?_⟩,h⟩⟩
    · exact Nat.pos_of_ne_zero (fun he => by simp [he] at h)
    · exact (Nat.le_mul_of_pos_left _ ha).trans h.2
  rw [←sum_filter,e,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Brun.count_multiples (Nat.div_le_div_right (Nat.le_add_right _ _))

lemma pairs_sum (X L A B r s : ℕ) (hr : 0<r) :
    pairs (box X L A B) r s =
      ∑ m ∈ Ioc (A/r) (B/r),
        ((((X+L)/(r*s)/m:ℕ):ℝ)-((X/(r*s)/m:ℕ):ℝ)) := by
  let I := (Ioc A B).filter (fun a => r∣a)
  have e : I = (Ioc (A/r) (B/r)).image (fun m => r*m) := by
    ext a
    rw [mem_image]
    simp only [I,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hr,Nat.le_div_iff_mul_le hr]
    constructor
    · rintro ⟨h,m,rfl⟩
      exact ⟨m,by rwa [mul_comm],rfl⟩
    · rintro ⟨m,h,rfl⟩
      exact ⟨by rwa [mul_comm],⟨m,rfl⟩⟩
  let f (a : ℕ) := ∑ b ∈ Ioc 0 (X+L), if a*b ∈ Ioc X (X+L) then
      (if s∣b then (1:ℝ) else 0) else 0
  have he : pairs (box X L A B) r s = ∑ a ∈ I, f a := by
    rw [pairs,box,sum_filter,sum_product]
    unfold I
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases h : r∣a <;> simp [f,h]
  rw [he,e,sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hr h)]
  refine sum_congr rfl (fun m hm => ?_)
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hm).1
  unfold f
  rw [scale_strip _ _ _ _ (by positivity)]
  simp only [Nat.div_div_eq_div_mul]
  rw [mul_right_comm r m s]

lemma harmonic_diff {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Ioc a b, 1/(m:ℝ) = (harmonic b:ℝ)-(harmonic a:ℝ) := by
  have e (n : ℕ) : (harmonic n:ℝ)=∑ m ∈ Ioc 0 n, 1/(m:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast,one_div]
    have he : Icc 1 n = Ioc 0 n := by ext i;simp;omega
    rw [he]
  rw [e,e,←Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab,sum_union]
  · ring
  · exact disjoint_left.mpr (fun m h k => (not_lt.mpr (mem_Ioc.mp h).2) (mem_Ioc.mp k).1)

lemma harmonic_near {A r : ℕ} (hr : 0<r) (ha : 0<A/r) :
    |(harmonic (A/r):ℝ) - (log ((A:ℝ)/r) + Real.eulerMascheroniConstant)| ≤
      1/((A/r:ℕ):ℝ) := by
  let k := A/r
  have hk : (0:ℝ)<k := by exact_mod_cast ha
  have hl : (k:ℝ) ≤ (A:ℝ)/r := Nat.cast_div_le
  have hu : (A:ℝ)/r ≤ (k:ℝ)+1 := by
    rw [div_le_iff₀ (by positivity),add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a:=A) hr).le
  have ht := log_le_log hk hl
  have ht' := log_le_log (hk.trans_le hl) hu
  have h₁ := eulerMascheroniSeq_lt_eulerMascheroniConstant k
  have h₂ := eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  rw [eulerMascheroniSeq] at h₁
  rw [eulerMascheroniSeq',if_neg ha.ne'] at h₂
  have he := log_le_sub_one_of_pos (show (0:ℝ)<((k:ℝ)+1)/k by positivity)
  rw [log_div (by positivity) hk.ne',add_div,div_self hk.ne'] at he
  change |(harmonic k:ℝ)-_| ≤ 1/(k:ℝ)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma floor_as_fract (X r s m : ℕ) :
    (((X/(r*s)/m:ℕ):ℝ)) = ((X:ℝ)/(r*s))/m - Int.fract (((X:ℝ)/(r*s))/m) := by
  rw [Int.fract,sub_sub_cancel,← Int.natCast_floor_eq_floor (by positivity),
    Int.cast_natCast,Nat.floor_div_natCast,←Nat.cast_mul,Nat.floor_div_natCast,Nat.floor_natCast]

end
end A397051Transfer.Grid
end

-- A397051/PairEstimate.lean
section
open Finset Real
namespace A397051Transfer.Grid
noncomputable section

structure Region (H D X L A B : ℕ) : Prop where
  big : 100 ≤ D
  tall : D^250 ≤ H
  lo : H^2 ≤ X
  hi : X+L ≤ D*H^2
  span : L ≤ 8*H
  first : H ≤ D*A
  last : B ≤ D^2*H
  le : A ≤ B

variable {H D X L A B r s : ℕ}

lemma Region.large (u : Region H D X L A B) : (100:ℝ) ≤ D := by exact_mod_cast u.big
lemma Region.very (u : Region H D X L A B) : (D:ℝ)^250 ≤ H := by exact_mod_cast u.tall
lemma Region.Dpos (u : Region H D X L A B) : 0 < D := by linarith [u.big]
lemma Region.Hpos (u : Region H D X L A B) : 0 < H :=
  (Nat.pow_pos u.Dpos).trans_le u.tall
lemma Region.Apos (u : Region H D X L A B) : 0 < A :=
  Nat.pos_of_ne_zero (fun h => by have := u.first;rw [h,mul_zero] at this; exact u.Hpos.not_ge this)

lemma Region.sector (u : Region H D X L A B) (hr : 0 < r) (hr' : r ≤ D) :
    Sector H D (A/r) (B/r) := by
  have hd := u.Dpos
  have hp : D^3 ≤ H := (Nat.pow_le_pow_right hd (by decide : 3≤250)).trans u.tall
  have hs : 2 ≤ A/r := by
    rw [Nat.le_div_iff_mul_le hr]
    apply Nat.le_of_mul_le_mul_left _ hd
    refine le_trans ?_ (hp.trans u.first)
    rw [show D^3=D*(D*D) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by linarith [u.big]) hr')
  refine ⟨u.large,u.very,hs,?_,Nat.div_le_div_right u.le,?_⟩
  · have ha : A ≤ D^2*(A/r) := by
      refine (Nat.lt_mul_div_succ A hr).le.trans ?_
      rw [sq,mul_assoc]
      exact Nat.mul_le_mul hr' (by
        have := Nat.mul_le_mul_right (A/r) (by linarith [u.big] : 2≤D);omega)
    exact_mod_cast (u.first.trans (Nat.mul_le_mul_left _ ha)).trans_eq
      (show D*(D^2*(A/r))=D^3*(A/r) by ring)
  · exact_mod_cast (Nat.div_le_self B r).trans u.last

lemma Region.fraction (u : Region H D X L A B) (hr : 0 < r) (hr' : r ≤ D)
    (hs : 0 < s) (hs' : s≤D) {Y : ℕ} (h₁ : X ≤ Y) (h₂ : Y ≤ X+L) :
    |(∑ m ∈ Ioc (A/r) (B/r), Int.fract (((Y:ℝ)/(r*s))/m)) -
      ((Ioc (A/r) (B/r)).card:ℝ) * average ((D^8)^4)| ≤ H / (D:ℝ)^5 := by
  have hd := u.Dpos
  apply sector_discrepancy (u.sector hr hr')
  · have ha : (r:ℝ)*s ≤ (D:ℝ)^2 := by exact_mod_cast
      (show r*s ≤ D^2 by rw [sq];exact Nat.mul_le_mul hr' hs')
    have hb : (H:ℝ)^2 ≤ (Y:ℝ) := by exact_mod_cast u.lo.trans h₁
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm ((D:ℝ)^2)]
    gcongr
  · have ha : (1:ℝ) ≤ (r:ℝ)*s := by exact_mod_cast Nat.mul_pos hr hs
    exact (div_le_self (Nat.cast_nonneg _) ha).trans (by exact_mod_cast h₂.trans u.hi)

lemma Region.harmonic (u : Region H D X L A B) (hr : 0 < r) (hr' : r ≤ D)
    (hs : 0 < s) :
    |(L:ℝ)/(r*s)*(∑ m ∈ Ioc (A/r) (B/r), 1/(m:ℝ)) -
      ((L:ℝ) * log ((B:ℝ)/A))/(r*s)| ≤ H / (D:ℝ)^5 := by
  have hd := u.Dpos
  have hh := u.Hpos
  have h := u.sector hr hr'
  have hp : 0 < A/r := by linarith [h.start]
  have hb : 0 < B := u.Apos.trans_le u.le
  have ha := u.Apos
  have hl := harmonic_near hr hp
  have hu := (harmonic_near hr (hp.trans_le h.stop)).trans
    (one_div_le_one_div_of_le (show (0:ℝ) < (A/r:ℕ) by exact_mod_cast hp)
      (show ((A/r:ℕ):ℝ) ≤ (B/r:ℕ) by exact_mod_cast h.stop))
  rw [Real.log_div (by positivity) (by positivity)] at hl hu
  have he : |(∑ m ∈ Ioc (A/r) (B/r), 1/(m:ℝ)) - log ((B:ℝ)/A)| ≤
      2/((A/r:ℕ):ℝ) := by
    rw [harmonic_diff h.stop,log_div (by positivity) (by positivity)]
    rw [show (2:ℝ)/((A/r:ℕ):ℝ)=2*(1/((A/r:ℕ):ℝ)) by ring]
    exact abs_le.mpr ⟨by linarith [abs_le.mp hl,abs_le.mp hu],
      by linarith [abs_le.mp hl,abs_le.mp hu]⟩
  have hL : (L:ℝ)/(r*s) ≤ 8*H :=
    (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hr hs)).trans
      (by exact_mod_cast u.span)
  rw [mul_div_right_comm,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤L/(r*s))]
  refine (mul_le_mul hL he (abs_nonneg _) (by positivity)).trans ?_
  apply le_trans (b:=16*(D:ℝ)^3)
  · rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h.left]
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (D:ℝ)*D^3*D^5 := by gcongr; linarith [u.large]
      _ = (D:ℝ)^9 := by ring
      _ ≤ _ := h.Hsmall _ (by decide)

theorem pair_estimate (u : Region H D X L A B) (hr : 0 < r) (hr' : r ≤ D)
    (hs : 0 < s) (hs' : s≤D) :
    |pairs (box X L A B) r s - ((L:ℝ) * log ((B:ℝ)/A))/(r*s)| ≤ H / (D:ℝ)^4 := by
  have he (m : ℕ) :
      (((X+L)/(r*s)/m:ℕ):ℝ)-((X/(r*s)/m:ℕ):ℝ) =
      L/((r:ℝ)*s) * (1/(m:ℝ)) - Int.fract ((((X+L:ℕ):ℝ)/(r*s))/m) +
        Int.fract (((X:ℝ)/(r*s))/m) := by
    rw [floor_as_fract,floor_as_fract,Nat.cast_add]
    ring
  have hd := u.Dpos
  have hu := u.fraction hr hr' hs hs' (Nat.le_add_right X L) le_rfl
  have hl := u.fraction hr hr' hs hs' le_rfl (Nat.le_add_right X L)
  have hh := u.harmonic hr hr' hs
  have hpay : 3*(H / (D:ℝ)^5) ≤ H / (D:ℝ)^4 := by
    field_simp
    nlinarith [u.large,Nat.cast_nonneg (α:=ℝ) H]
  rw [pairs_sum _ _ _ _ _ _ hr,sum_congr rfl (fun m _ => he m),
    sum_add_distrib,sum_sub_distrib,←mul_sum]
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hl,abs_le.mp hu,abs_le.mp hh,hpay],
    by linarith only [abs_le.mp hl,abs_le.mp hu,abs_le.mp hh,hpay]⟩

end
end A397051Transfer.Grid
end

-- A397051/TwoSieve.lean
section
open Real
open Finset hiding val
namespace A397051Transfer.Grid
open Brun
noncomputable section
open scoped Classical

def mult (v : ℕ × ℕ) := v.1*v.2

lemma paired_insert (V : Finset (ℕ × ℕ)) (S : Finset ℕ) {p r s : ℕ}
    (hp : p.Prime) (hr : p.Coprime r) (hs : p.Coprime s) :
    pairs (meet mult V (insert p S)) r s =
      pairs (meet mult V S) (p*r) s + pairs (meet mult V S) r (p*s) -
      pairs (meet mult V S) (p*r) (p*s) := by
  have he : meet mult V (insert p S) = (meet mult V S).filter (fun v => p ∣ mult v) := by
    ext x; simp only [meet,mem_filter,forall_mem_insert]; tauto
  have hd {d : ℕ} (h : p.Coprime d) (a : ℕ) : p*d ∣ a ↔ p∣a ∧ d∣a :=
    ⟨fun ha => ⟨dvd_trans (dvd_mul_right _ _) ha,dvd_trans (dvd_mul_left _ _) ha⟩,
      fun ha => h.mul_dvd_of_dvd_of_dvd ha.1 ha.2⟩
  rw [he,pairs,pairs,pairs,pairs,sum_filter,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl (fun v _ => ?_)
  simp only [mult,hp.dvd_mul,hd hr,hd hs]
  by_cases ha : p∣v.1 <;> by_cases hb : p∣v.2 <;> simp [ha,hb]

lemma product_main (Y G : ℝ) (p r s : ℕ) :
    Y / (↑(p*r:ℕ)*(s:ℝ)) * G + Y / ((r:ℝ)*↑(p*s:ℕ)) * G -
      Y / (↑(p*r:ℕ)*(↑(p*s:ℕ):ℝ)) * G = Y / (r*(s:ℝ)) * (h p * G) := by
  simp only [Nat.cast_mul, h,g,div_eq_mul_inv,mul_inv]
  ring

theorem uniform_error {D : ℕ} {V : Finset (ℕ × ℕ)} {Y E : ℝ}
    (hE : 0 ≤ E) (he : ∀ r : ℕ, 0 < r → r ≤ D → ∀ s : ℕ, 0 < s → s ≤ D →
      |pairs V r s - Y/(r*(s:ℝ))| ≤ E) (S : Finset ℕ) (hP : ∀ p ∈ S, p.Prime)
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hr' : val S*r ≤ D) (hs' : val S*s ≤ D)
    (hcop : ∀ p ∈ S, p.Coprime r ∧ p.Coprime s) :
    |pairs (meet mult V S) r s - Y/(r*(s:ℝ)) * (∏ p ∈ S, h p)| ≤ (val S:ℝ)^2*E := by
  induction S using Finset.induction_on generalizing r s with
  | empty =>
    simp only [val,prod_empty,one_mul] at hr' hs'
    simpa [meet,val] using he r hr hr' s hs hs'
  | @insert p S hp ih =>
    have hp' := hP p (mem_insert_self _ _)
    have hp0 := hp'.pos
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hg (a : ℕ) (ha : a∈S) := hP a (mem_insert_of_mem ha)
    have hk (a : ℕ) (ha : a∈S) := hcop a (mem_insert_of_mem ha)
    have hc (a : ℕ) (ha : a∈S) := (Nat.coprime_primes (hg a ha) hp').mpr
      (show a≠p from fun h => hp (h ▸ ha))
    have hpr (a : ℕ) (ha : a∈S) := (hc a ha).mul_right (hk a ha).1
    have hps (a : ℕ) (ha : a∈S) := (hc a ha).mul_right (hk a ha).2
    obtain ⟨h₁,h₂⟩ := hcop p (mem_insert_self _ _)
    have hv : val (insert p S) = p*val S := prod_insert hp
    rw [hv,mul_comm p, mul_assoc] at hr' hs'
    have er := ih hg (p*r) s (Nat.mul_pos hp0 hr) hs hr'
      ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hp0)).trans hs')
      (fun a ha => ⟨hpr a ha,(hk a ha).2⟩)
    have es := ih hg r (p*s) hr (Nat.mul_pos hp0 hs)
      ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hp0)).trans hr') hs'
      (fun a ha => ⟨(hk a ha).1,hps a ha⟩)
    have eb := ih hg (p*r) (p*s) (Nat.mul_pos hp0 hr) (Nat.mul_pos hp0 hs) hr' hs'
      (fun a ha => ⟨hpr a ha,hps a ha⟩)
    rw [paired_insert V S hp' h₁ h₂,prod_insert hp,←product_main,hv,Nat.cast_mul p (val S),mul_pow]
    have hpay := mul_le_mul_of_nonneg_right (by nlinarith : (3:ℝ) ≤ p^2)
      (show 0 ≤ (val S:ℝ)^2*E by positivity)
    exact abs_le.mpr ⟨by linarith only [abs_le.mp er,abs_le.mp es,abs_le.mp eb,hpay],
      by linarith only [abs_le.mp er,abs_le.mp es,abs_le.mp eb,hpay]⟩

theorem region_sieve {H X L A B z : ℕ} (hz : 0<z) (u : Region H (z^800) X L A B) :
    ((sift mult (box X L A B) z.primesLE).card:ℝ) ≤
      2*((L:ℝ)*log ((B:ℝ)/A)) * (piP z)^2 + H/(z^800:ℕ) := by
  let D := z^800
  let Y := (L:ℝ)*log ((B:ℝ)/A)
  let V := box X L A B
  have hd : 0 < D := u.Dpos
  have ha : (0:ℝ) < A := by exact_mod_cast u.Apos
  have hy : 0 ≤ Y := mul_nonneg (Nat.cast_nonneg _) (log_nonneg
    ((one_le_div ha).mpr (by exact_mod_cast u.le)))
  have hth := fundamental mult h hz (hval z) V hy
  have he (S : Finset ℕ) (hs : S ∈ support z.primesLE D) :
      err mult V Y h S ≤ (D:ℝ)^2 * (H/(D:ℝ)^4) := by
    have hp := support_primes (fun p h => Nat.prime_of_mem_primesLE h) hs
    have hS := (mem_filter.mp hs).2
    have hpair (r : ℕ) (hr : 0 < r) (hr' : r ≤ D) (s : ℕ) (hs : 0 < s) (hs' : s ≤ D) :=
      pair_estimate u hr hr' hs hs'
    have ht := uniform_error (by positivity) hpair S hp 1 1 Nat.one_pos Nat.one_pos
      (by simpa using hS) (by simpa using hS) (by simp)
    have eh : pairs (meet mult V S) 1 1 = ((meet mult V S).card:ℝ) := by
      simp [pairs]
    change |pairs (meet mult V S) 1 1 - Y / ((1:ℕ)*((1:ℕ):ℝ)) * _| ≤ (val S:ℝ)^2*(H/(D:ℝ)^4) at ht
    rw [eh,Nat.cast_one,one_mul,div_one] at ht
    unfold err
    exact ht.trans (by gcongr)
  have hsum := sum_le_card_nsmul _ _ _ he
  rw [nsmul_eq_mul] at hsum
  have hc : ((support z.primesLE D).card:ℝ) ≤ D := by
    exact_mod_cast support_card (D:=D) (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hpay : ∑ S ∈ support z.primesLE D, err mult V Y h S ≤ H/(D:ℝ) :=
    hsum.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by field_simp)))
  rw [hmass] at hth
  change ((sift mult V z.primesLE).card:ℝ) ≤ 2*Y * (piP z)^2 + H/(D:ℝ)
  change |((sift mult V z.primesLE).card:ℝ) - Y * (piP z)^2| ≤
    Y / 2 * (piP z)^2 + ∑ S ∈ support z.primesLE D, err mult V Y h S at hth
  linarith only [(abs_le.mp hth).2,hpay,mul_nonneg hy (sq_nonneg (piP z))]
end
end A397051Transfer.Grid
end

-- A397051/ShortRule.lean
section
open Finset Filter Real
namespace A397051Transfer.Brun
noncomputable section
open scoped Classical

def width (t : ℕ) : ℕ := 10 ^ (4000*t+4000*t)
def Rule (W z : ℕ) (F : ℕ → Prop) (B : ℝ) :=
  ∀ V : Finset ℕ, (∀ x ∈ V, x ≠ 1 ∧ Rough z x ∧ F x) →
    ∀ D L : ℝ, 0 < D → D*W ≤ L →
    (∀ x ∈ V, ∀ y ∈ V, ((x:ℝ)-y)*D ≤ L) →
    (V.card:ℝ) * log (W:ℝ) * D ≤ B*L

variable {t z Q : ℕ}
lemma block_cost (hQ : 0<Q) {R : Finset ℕ} (hR : R ⊆ range Q)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ t : ℕ in atTop, ∀ w : ℕ,
      ((blockSift (4000*t) w (10^t) Q R).card:ℝ) * log (width t:ℝ) ≤
        (64000 * ((R.card:ℝ)/Q)+ε)*width t := by
  have hl := log_pos (by norm_num : (1:ℝ)<10)
  have ht : Tendsto (fun t : ℕ => 4000*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t (by decide : 0 < 4000)) tendsto_id
  filter_upwards [ht.eventually (digit_distribution hQ 2),eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
      (2*log 10*((Q:ℝ)*(3*(1+2*log 10)))/ε)] with t hd ht hc
  intro w
  let m := 4000*t
  let q := 10^t
  have hq : 5 ≤ q := le_trans (by decide : 5 ≤ 10^1)
    (Nat.pow_le_pow_right (by decide) ht)
  let E := ∑ d ∈ moduli (q^800),
      |(hitCount m w Q R d:ℝ) - (R.card:ℝ)/Q * 10^(m+m)/d|
  have hh : (m:ℝ)^2 * E ≤ Q * (3*(1+2*log 10)*(width t:ℝ)) := by
    have hu : (q^800)^4 ≤ 10^m := by
      unfold q m
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    simpa only [width,Nat.cast_pow,Nat.cast_ofNat] using hd _ hu w R hR
  have hw : log (width t:ℝ) = 2*m*log 10 := by
    rw [width,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_add];unfold m;ring
  have hwq : log (width t:ℝ) = 8000*log (q:ℝ) := by
    unfold q
    rw [hw,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    unfold m;push_cast;ring
  have he : E * log (width t:ℝ) ≤ ε * width t := by
    have hp : (0:ℝ) < m := by unfold m; positivity
    have h₀ : 2*log 10*((Q:ℝ)*(3*(1+2*log 10))) ≤ m*ε :=
      (div_le_iff₀ hε).mp (hc.trans (by exact_mod_cast (show t ≤ m by unfold m;omega)))
    rw [hw]
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left hh hl.le,
      mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) (width t))]
  have hh' := block_upper (h:=m) (w:=w) (Q:=Q) (z:=q) (by omega) R
  have hm := upper_sieving hq
  have hx : (10:ℝ)^(m+m) = width t := by unfold width m;push_cast;rfl
  unfold E at he
  rw [hx] at hh' he
  apply le_trans (mul_le_mul_of_nonneg_right hh' (Real.log_natCast_nonneg _))
  rw [add_mul,add_mul]
  apply add_le_add _ he
  rw [hwq]
  linarith only [mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (R.card:ℝ)/Q * width t)]

lemma rule_of_cost {t z Q : ℕ} (hz : 10^t ≤ z) (hz' : 10 ≤ z) {R : Finset ℕ}
    {F : ℕ → Prop} (hF : ∀ x : ℕ, 10 ≤ x → F x → ds x % Q ∈ R)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ w : ℕ,
      ((blockSift (4000*t) w (10^t) Q R).card:ℝ) * log (width t:ℝ) ≤ B*width t) :
    Rule (width t) z F (3*B) := by
  intro V hv D L hD hL hspan
  let W := width t
  have hw : 0 < W := by unfold W width; positivity
  have h1 : 0≤L := le_trans (by positivity) hL
  by_cases hV : V.Nonempty
  · let a := V.min' hV
    let b := V.max' hV
    have ha : a∈V := min'_mem _ hV
    have hb' : b∈V := max'_mem _ hV
    have hab : a/W ≤ b/W := Nat.div_le_div_right (le_max' _ _ ha)
    let J := Icc (a/W) (b/W)
    have hj : (J.card:ℝ)*W ≤ (b:ℝ)-a+2*W := by
      have hn : J.card * W + a ≤ b+2*W := by
        unfold J
        have eq : (Icc (a/W) (b/W)).card + a/W = b/W+1 := by rw [Nat.card_Icc];omega
        have eq' := congrArg (· * W) eq
        rw [Nat.add_mul,Nat.add_mul,one_mul] at eq'
        have h := Nat.lt_div_mul_add (a:=a) hw
        have h' := Nat.div_mul_le_self b W
        omega
      have hn' : (J.card:ℝ)*W+a ≤ b+2*(W:ℝ) := by exact_mod_cast hn
      linarith
    have hc : (J.card:ℝ)*W*D ≤ 3*L :=
      (mul_le_mul_of_nonneg_right hj hD.le).trans (by
        change D*(W:ℝ) ≤ L at hL
        linarith only [hL,hspan b hb' a ha])
    have hvw : Set.MapsTo (· / W) (↑V:Set ℕ) J := by
      intro x hx
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le _ _ hx),
        Nat.div_le_div_right (le_max' _ _ hx)⟩
    have per (w : ℕ) :
        ((V.filter fun x => x/W=w).card:ℝ) * log (W:ℝ) ≤ B*W := by
      have sub : (V.filter fun x => x/W=w).card ≤ (blockSift (4000*t) w (10^t) Q R).card := by
        apply card_le_card_of_injOn (fun x => x%W)
        · intro x hx
          obtain ⟨hr,hw'⟩ := mem_filter.mp hx
          obtain ⟨hn,hx,hfx⟩ := hv x hr
          obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
          have hx10 : 10 ≤ x := hz'.trans ((hx.2 p hp hd).le.trans (Nat.le_of_dvd hx.1 hd))
          have he : 10^(4000*t+4000*t)*w+x%W=x := by rw [←hw'];exact Nat.div_add_mod x W
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hw),?_⟩,?_⟩
          · rw [he];exact hF x hx10 hfx
          · intro p hp
            dsimp only
            rw [he]
            exact (is_sift hx.1).mp hx p
              (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp (sieving_sub _ hp)).1.trans hz,
                Nat.prime_of_mem_primesLE (sieving_sub _ hp)⟩)
        · intro x hx y hy he
          change x%W=y%W at he
          have h₁ := (mem_filter.mp hx).2
          have h₂ := (mem_filter.mp hy).2
          calc
            x = W*(x/W)+x%W := (Nat.div_add_mod x W).symm
            _ = y := by rw [h₁,←h₂,he,Nat.div_add_mod]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sub) (Real.log_natCast_nonneg _)).trans (h w)
    rw [card_eq_sum_card_fiberwise hvw,Nat.cast_sum,sum_mul]
    have ht := sum_le_sum (s:=J) (fun w _ => per w)
    rw [sum_const,nsmul_eq_mul] at ht
    exact (mul_le_mul_of_nonneg_right ht hD.le).trans
      (by linarith only [mul_le_mul_of_nonneg_left hc hb])
  · rw [not_nonempty_iff_eq_empty.mp hV]
    simp only [card_empty,Nat.cast_zero,zero_mul]
    positivity
end
end A397051Transfer.Brun
end

-- A397051/Rules.lean
section
open Finset Filter Real OMA.S_oeis_a397051
namespace A397051Transfer.Brun
noncomputable section
open scoped Classical

def Obstruction (T : Set ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (Q : ℕ) (R : Finset ℕ), 0<Q ∧ R ⊆ range Q ∧
    (R.card:ℝ)/Q < δ ∧ ∀ x : ℕ, 10≤x → x∈T → ds x % Q ∈ R

lemma width_ge (t : ℕ) : 10^t ≤ width t := Nat.pow_le_pow_right (by decide) (by omega)
lemma width_top : Tendsto width atTop atTop :=
  tendsto_atTop_mono width_ge (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(10:ℕ)))

lemma rules {T : Set ℕ} (ho : Obstruction T) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ t : ℕ in atTop, ∀ z : ℕ, width t ≤ z →
      Rule (width t) z (fun _ => True) 200000 ∧ Rule (width t) z (· ∈ T) ε := by
  obtain ⟨Q,R,hQ,hR,hδ,hF⟩ := ho (ε/1000000) (by positivity)
  have up := block_cost hQ hR (show 0 < ε/6 by positivity)
  have un := block_cost (by decide : 0<1) (subset_refl _) zero_lt_one
  filter_upwards [up,un,width_top.eventually_ge_atTop 10] with t ht hn hw
  intro z hz
  have hl := width_ge t |>.trans hz
  have ha : ∀ x : ℕ, 10 ≤ x → True → ds x % 1 ∈ range 1 := by intro x _ _;exact mem_range.mpr (Nat.mod_lt _ Nat.one_pos)
  have hup := rule_of_cost hl (hw.trans hz) hF (by positivity) ht
  have hun := rule_of_cost hl (hw.trans hz) ha (by positivity) hn
  have mono {F : ℕ → Prop} {B C : ℝ} (h : Rule (width t) z F B) (hc : B ≤ C) :
      Rule (width t) z F C := by
    intro V hv D L hD hL hs
    exact (h V hv D L hD hL hs).trans (mul_le_mul_of_nonneg_right hc
      (le_trans (by positivity) hL))
  exact ⟨mono hun (by norm_num),mono hup (by linarith)⟩

lemma nonunit {x z : ℕ} (hr : Rough z x) (h : x ≠ 1) : z < x := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  exact (hr.2 p hp hd).trans_le (Nat.le_of_dvd hr.1 hd)

lemma budget_le {y : ℕ} (hy : 1≤y) : budget y ≤ 1+log (y:ℝ) := by
  refine le_trans (le_of_eq ?_) (harmonic_le_one_add_log _)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,show Icc 1 y = insert 1 (Icc 2 y) by ext i;simp;omega,
    sum_insert (by simp)]
  simp only [Rat.cast_inv,Rat.cast_natCast,Nat.cast_one,inv_one,budget,one_div,Rat.cast_one]

lemma thin_by_rule {W z : ℕ} (hw : W ≤ z) (hl : 0 < log (W:ℝ))
    {y : ℕ} {F : ℕ → Prop} {B K : ℝ} (hk : 0 ≤ K)
    (hr : Rule W z F B) (hpay : B*budget y ≤ K*log (W:ℝ))
    {D : Finset ℕ} (hd : ∀ x ∈ D, x≠1 ∧ Rough z x ∧ F x) :
    Thin D y K := by
  intro i hi _
  let V := D.filter (· ≤ i)
  by_cases hv : V.Nonempty
  · obtain ⟨x,hx⟩ := hv
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have hh := hd x h₁
    have hwi := hw.trans ((nonunit hh.2.1 hh.1).le.trans h₂)
    have hu := hr V (fun _ h => hd _ (mem_filter.mp h).1) 1 i zero_lt_one
      (by rw [one_mul];exact_mod_cast hwi) (fun a ha b _ => by
        have : (a:ℝ) ≤ i := by exact_mod_cast (mem_filter.mp ha).2
        linarith [Nat.cast_nonneg (α:=ℝ) b])
    apply le_of_mul_le_mul_right _ hl
    change (V.card:ℝ)*_ * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right hu (budget_pos y).le,
      mul_le_mul_of_nonneg_right hpay (Nat.cast_nonneg (α:=ℝ) i)]
  · change (V.card:ℝ)*_ ≤ _
    rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,zero_mul]
    positivity

lemma fibre_by_rule {W z n d : ℕ} (hl : 0 < log (W:ℝ))
    {F : ℕ → Prop} {B C : ℝ} (hr : Rule W z F B)
    (hd : 1≤d) (hW : d*(W:ℝ) ≤ 5*u n^8) (hpay : B*(5*u n^8) ≤ C*log (W:ℝ))
    (h1 : d ∉ short n)
    {V : Finset ℕ} (hv : ∀ x ∈ V, x ∈ fibre n z d ∧ F x) :
    (V.card:ℝ) ≤ C/d := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hu := hr V (by
    intro x hx
    obtain ⟨h,h'⟩ := hv x hx
    obtain ⟨_,hr,hdx⟩ := mem_filter.mp h
    exact ⟨fun he => h1 (by simpa [he] using hdx),hr,h'⟩) d _ hp hW (by
      intro x hx y hy
      have xx := (abs_le.mp (mem_filter.mp (mem_filter.mp (hv x hx).1).2.2).2.2).2
      have yy := (abs_le.mp (mem_filter.mp (mem_filter.mp (hv y hy).1).2.2).2.2).1
      unfold centered at xx yy
      push_cast at xx yy
      linarith)
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hl
  linarith only [hu,hpay]

end
end A397051Transfer.Brun
end

-- A397051/CenterGeometry.lean
section
open Real Finset Filter
namespace A397051Transfer.Brun
open Grid
noncomputable section
open scoped Classical

structure Stage (n H W z : ℕ) : Prop where
  w0 : 100 ≤ W
  wz : W ≤ z
  h0 : (z^800)^250 ≤ H
  h1 : H^2 ≤ n
  h2 : n < (H+1)^2
  rate : log (z:ℝ) = 100000000 * log (W:ℝ)
  span : log (H:ℝ) ≤ 1000000 * log (z:ℝ)

variable {n H W z : ℕ}
def pivot (n H : ℕ) := 9*n/2-4*H

lemma Stage.z0 (s : Stage n H W z) : 100 ≤ z := s.w0.trans s.wz
lemma Stage.zp (s : Stage n H W z) : 0 < z := by linarith [s.z0]
lemma Stage.wp (s : Stage n H W z) : 0 < W := by linarith [s.w0]
lemma Stage.wD (s : Stage n H W z) : 2*W ≤ z^800 := by
  exact (Nat.mul_le_mul (by linarith [s.z0] : 2≤z) s.wz).trans
    (by rw [←sq];exact Nat.pow_le_pow_right s.zp (by decide))
lemma Stage.d0 (s : Stage n H W z) : 100 ≤ z^800 :=
  s.z0.trans (le_self_pow₀ s.zp (by decide))
lemma Stage.dh (s : Stage n H W z) : z^800 ≤ H :=
  (le_self_pow₀ (by linarith [s.d0] : 1≤z^800) (by decide : 250≠0)).trans s.h0
lemma Stage.wh (s : Stage n H W z) : W ≤ H := by linarith [s.wD,s.dh]
lemma Stage.hbig (s : Stage n H W z) : 100 ≤ H := s.w0.trans s.wh
lemma Stage.hp (s : Stage n H W z) : 0 < H := by linarith [s.hbig]
lemma Stage.y1 (s : Stage n H W z) : 1 ≤ H/W := Nat.div_pos s.wh s.wp
lemma Stage.yh (s : Stage n H W z) : H ≤ 2*W*(H/W) := by
  have h : W ≤ H/W*W := Nat.le_mul_of_pos_left _ s.y1
  rw [mul_assoc,mul_comm W]
  linarith [Nat.lt_div_mul_add (a:=H) s.wp]
lemma Stage.X (s : Stage n H W z) :
    H^2 ≤ pivot n H ∧ pivot n H + 8*H ≤ 20*H^2 ∧
    9*n-1 ≤ 2*pivot n H + 8*H ∧ 2*pivot n H + 8*H ≤ 9*n := by
  have h₁ : 100*H ≤ H^2 := by nlinarith [s.hbig]
  have h₂ : n ≤ 2*H^2 := by nlinarith [s.hbig,s.h2]
  have h₃ := s.h1
  unfold pivot
  omega

lemma Stage.region (s : Stage n H W z) :
    Region H (z^800) (pivot n H) (8*H) (H/W) (20*H*W) := by
  let D := z^800
  have hw := s.wD
  have ha := s.X
  refine ⟨s.d0,s.h0,ha.1,ha.2.1.trans (Nat.mul_le_mul_right _ (by linarith [s.d0])),
    le_rfl,s.yh.trans (Nat.mul_le_mul_right _ hw),?_,?_⟩
  · rw [show 20*H*W=20*W*H by ring,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by linarith [s.d0]) (by linarith))
  · exact (Nat.div_le_self _ _).trans ((Nat.le_mul_of_pos_left H (by decide : 0<20)).trans
      (Nat.le_mul_of_pos_right _ s.wp))

lemma Stage.Hbounds (s : Stage n H W z) :
    (H:ℝ) ≤ u n^8 ∧ u n^8 ≤ H + (1:ℝ) := by
  have h : (u n^8)^2 = n := by rw [←pow_mul,show 8*2=16 by decide,u_pow]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [h];exact_mod_cast s.h1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [h];exact_mod_cast s.h2.le

lemma Stage.short_le (s : Stage n H W z) {x : ℕ} (hx : x ∈ short n) :
    x ∈ Ioc (pivot n H) (pivot n H+8*H) := by
  have ht := (mem_filter.mp hx).2.2
  unfold centered at ht
  have hh : (100:ℝ) ≤ H := by exact_mod_cast s.hbig
  have hl : 9*n ≤ 2*pivot n H + 8*H + 1 := by have := s.X.2.2.1;omega
  have he : 9*(n:ℝ) ≤ 2*pivot n H + 8*H + 1 := by exact_mod_cast hl
  have hu : 2*(pivot n H:ℝ) + 8*H ≤ 9*n := by exact_mod_cast s.X.2.2.2
  exact mem_Ioc.mpr ⟨by exact_mod_cast (show (pivot n H:ℝ)<x by linarith [abs_le.mp ht,s.Hbounds.2]),
    by exact_mod_cast (show (x:ℝ) ≤ pivot n H+8*H by linarith [abs_le.mp ht,s.Hbounds.2])⟩

lemma Stage.in_pool (s : Stage n H W z) :
    (Ioc (9*n/2) (9*n/2+H)).filter (Rough z) ⊆ pool n z := by
  intro x hx
  obtain ⟨hr,ha⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
  have hn : 100*H ≤ n := by nlinarith [s.hbig,s.h1]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),ha.1,?_⟩,ha⟩
  have he : 9*(n:ℝ) ≤ 2*x := by exact_mod_cast (show 9*n ≤ 2*x by omega)
  have he' : 2*(x:ℝ) ≤ 9*n+2*H := by exact_mod_cast (show 2*x ≤ 9*n+2*H by omega)
  unfold centered
  exact abs_le.mpr ⟨by linarith [s.Hbounds.1,Nat.cast_nonneg (α:=ℝ) H],
    by linarith [s.Hbounds.1,Nat.cast_nonneg (α:=ℝ) H]⟩

lemma Stage.mid_cover (s : Stage n H W z) :
    middle n z (H/W) ⊆
    (sift mult (box (pivot n H) (8*H) (H/W) (20*H*W)) z.primesLE).image mult := by
  intro k hk
  obtain ⟨h,a,b,ha,hb,rfl⟩ := mem_filter.mp hk
  obtain ⟨hS,hr⟩ := mem_filter.mp h
  have hI := s.short_le hS
  have hU := (mem_Ioc.mp hI).2
  have hD := (Nat.div_lt_iff_lt_mul s.wp).mp hb
  have hu : a ≤ 20*H*W := by
    apply Nat.le_of_mul_le_mul_right _ s.hp
    calc
      _ ≤ a*(b*W) := Nat.mul_le_mul_left a hD.le
      _ = a*b*W := by ring
      _ ≤ 20*H^2*W := Nat.mul_le_mul_right _ (hU.trans s.X.2.1)
      _ = _ := by ring
  have hv : b ≤ pivot n H + 8*H :=
    (Nat.le_mul_of_pos_left b (Nat.zero_lt_of_lt ha)).trans hU
  exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨ha,hu⟩,mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hb,hv⟩⟩,hI⟩,
      (is_sift hr.1).mp hr⟩,rfl⟩

end
end A397051Transfer.Brun
end

-- A397051/CenterBounds.lean
section
open Real Finset Filter OMA.S_oeis_a397051
namespace A397051Transfer.Brun
open Grid
noncomputable section
open scoped Classical

def quota (H z : ℕ) := (H:ℝ)/(1000*log (z:ℝ))
def reserve : ℝ := 10^25
def tiny : ℝ := 1/10^50

variable {n H W z : ℕ}
lemma Stage.logW (s : Stage n H W z) : 1 ≤ log (W:ℝ) := by
  rw [←Real.exp_le_exp,Real.exp_log (by exact_mod_cast s.wp)]
  exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ W by linarith [s.w0]))
lemma Stage.logZ (s : Stage n H W z) : 1 ≤ log (z:ℝ) := by linarith [s.logW,s.rate]

lemma Stage.z_tall (s : Stage n H W z) : (z:ℝ)^100 ≤ H := by
  exact_mod_cast (Nat.pow_le_pow_right s.zp (by decide : 100≤800)).trans s.dh

lemma Stage.z_error (s : Stage n H W z) :
    1000000*log (z:ℝ) ≤ (z:ℝ)^800 ∧
    1000000*log (z:ℝ)*(z:ℝ)^800 ≤ H := by
  have h : (100:ℝ) ≤ z := by exact_mod_cast s.z0
  have hz : 1 ≤ (z:ℝ) := by linarith
  have h1 : 1000000*log (z:ℝ) ≤ (z:ℝ)^800 := by
    calc
      _ ≤ (100:ℝ)^3*z := by norm_num; linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ)<z)]
      _ ≤ (z:ℝ)^3*z := by gcongr
      _ = (z:ℝ)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hz (by decide)
  have he : ((z:ℝ)^800)^2 ≤ H := by
    exact_mod_cast (Nat.pow_le_pow_right (Nat.pow_pos s.zp (n:=800))
      (by decide : 2≤250)).trans s.h0
  exact ⟨h1,(mul_le_mul_of_nonneg_right h1 (by positivity)).trans ((sq _).ge.trans he)⟩

lemma Stage.quota_large (s : Stage n H W z) : u n ^ 6 ≤ quota H z := by
  have hp := s.hp
  have hd : (100:ℝ) ≤ z := by exact_mod_cast s.z0
  have hl : 0 < log (z:ℝ) := zero_lt_one.trans_le s.logZ
  have hv : 0 < u n := by
    have hn := lt_of_lt_of_le (Nat.pow_pos hp (n:=2)) s.h1
    unfold u; positivity
  have hh : 2000 * log (z:ℝ) ≤ u n^2 := by
    have h1 : 2000 * log (z:ℝ) ≤ (z:ℝ)^3 := by
      calc
        _ ≤ (z:ℝ)^2 * z := mul_le_mul (by nlinarith)
          (by linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ)<z)]) hl.le (by positivity)
        _ = _ := by ring
    apply h1.trans
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4≠0)).mp
    rw [←pow_mul,←pow_mul]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ (z:ℝ)) (by decide : 3*4 ≤ 100)).trans
      (s.z_tall.trans s.Hbounds.1)
  rw [quota,le_div_iff₀ (by positivity)]
  have hb : (100:ℝ) ≤ H := by exact_mod_cast s.hbig
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ u n^6),s.Hbounds.2,hb]

theorem Stage.pool (s : Stage n H W z) :
    4 * quota H z ≤ ((A397051Transfer.pool n z).card:ℝ) := by
  have hp := s.hp
  have hz := s.zp
  have hl : 0 < log (z:ℝ) := zero_lt_one.trans_le s.logZ
  have hm := lower_piP (show 1<z by linarith [s.z0])
  have hmp := piP_pos z
  have hh : 1 ≤ 20*log (z:ℝ)*piP z := by
    linarith only [hm,mul_le_mul_of_nonneg_right s.logZ hmp.le]
  have ha := interval_lower s.zp (9*n/2) H
  have hb : (((Ioc (9*n/2) (9*n/2+H)).filter (Rough z)).card:ℝ) ≤
      (A397051Transfer.pool n z).card := by exact_mod_cast card_le_card s.in_pool
  rw [quota,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) H),
    mul_le_mul_of_nonneg_right ha hl.le,mul_le_mul_of_nonneg_right hb hl.le,
    s.z_error.2,Nat.cast_nonneg (α:=ℝ) H]

lemma Stage.span_ratio (s : Stage n H W z) :
    log (((20*H*W:ℕ):ℝ)/(H/W:ℕ)) ≤ 3*log (W:ℝ) := by
  have hy := s.y1
  have hw := s.wp
  have hh := s.hp
  have h : (20*H*W:ℕ) ≤ W^3*(H/W) := by
    calc
      _ ≤ 20*(2*W*(H/W))*W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s.yh)
      _ = 40*W^2*(H/W) := by ring
      _ ≤ W*W^2*(H/W) := by gcongr; linarith [s.w0]
      _ = _ := by ring
  have hu : (((20*H*W:ℕ):ℝ)/(H/W:ℕ)) ≤ (W:ℝ)^3 :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) hu

theorem Stage.middle (s : Stage n H W z) :
    ((A397051Transfer.middle n z (H/W)).card:ℝ) ≤ quota H z := by
  have hm := region_sieve s.zp s.region
  have hc := (card_le_card s.mid_cover).trans card_image_le
  have hz := s.zp
  have hl : 0 < log (z:ℝ) := zero_lt_one.trans_le s.logZ
  have hp := piP_pos z
  refine le_trans (by exact_mod_cast hc) (hm.trans ?_)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,quota,le_div_iff₀ (by positivity),add_mul]
  have hi := pow_le_pow_left₀ (mul_nonneg hp.le hl.le) (upper_piP z hz) 2
  have hu : log (((20*H*W:ℕ):ℝ)/(H/W:ℕ)) ≤ 3*log (z:ℝ)/100000000 := by
    linarith only [s.rate,s.span_ratio]
  have h₁ : 2*(8*(H:ℝ)*log (((20*H*W:ℕ):ℝ)/(H/W:ℕ))) * (piP z)^2 *
      (1000*log (z:ℝ)) ≤ H/2 := by
    linarith only [mul_le_mul_of_nonneg_right hu
      (show 0 ≤ H * (piP z)^2 * log (z:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) H),Nat.cast_nonneg (α:=ℝ) H]
  have h₂ : (H:ℝ)/z^800 * (1000*log (z:ℝ)) ≤ H/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left s.z_error.1 (Nat.cast_nonneg (α:=ℝ) H),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) hl.le]
  linarith only [h₁,h₂]

end
end A397051Transfer.Brun
end

-- A397051/CenterMass.lean
section
open Real Finset Filter OMA.S_oeis_a397051
namespace A397051Transfer.Brun
noncomputable section
open scoped Classical

variable {n H W z : ℕ}
lemma Stage.ybudget (s : Stage n H W z) :
    budget (H/W) ≤ 1000000000000000 * log (W:ℝ) := by
  have he := Real.log_le_log (show (0:ℝ) < (H/W:ℕ) by exact_mod_cast s.y1)
    (show ((H/W:ℕ):ℝ) ≤ H by exact_mod_cast Nat.div_le_self H W)
  exact (budget_le s.y1).trans (by linarith [s.logW,s.rate,s.span])

lemma Stage.not_short (s : Stage n H W z) {d : ℕ} (hd : d ≤ H/W) : d ∉ short n := by
  intro hx
  have he := (mem_Ioc.mp (s.short_le hx)).1
  have hh := s.X.1
  exact he.not_ge (((hd.trans (Nat.div_le_self H W)).trans
    (le_self_pow₀ s.hp (by decide : 2≠0))).trans hh)

lemma Stage.upper_pay (s : Stage n H W z) :
    200000 * (5*u n^8) ≤ quota H z * reserve * log (W:ℝ) ∧
    tiny * (5*u n^8) ≤ quota H z / reserve * log (W:ℝ) := by
  have hh : u n^8 ≤ 2*H := by
    have hb : (100:ℝ) ≤ H := by exact_mod_cast s.hbig
    linarith only [s.Hbounds.2,hb]
  have hl : 0<log (W:ℝ) := zero_lt_one.trans_le s.logW
  rw [quota,s.rate]
  unfold reserve tiny
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) H]

theorem Stage.rough_estimates (s : Stage n H W z) {T : Set ℕ} (ht : IsSieve T)
    (hr : Rule W z (fun _ => True) 200000)
    (hm : Rule W z (· ∈ T) tiny) :
    RoughEstimates T n z (H/W) (quota H z) reserve := by
  have hl : 0<log (W:ℝ) := zero_lt_one.trans_le s.logW
  have hd (d : ℕ) (h : d ∈ small z (H/W)) : 1 ≤ d ∧ d ≤ H/W :=
    mem_Icc.mp (mem_filter.mp h).1
  have hw (d : ℕ) (h : d ∈ small z (H/W)) : d*(W:ℝ) ≤ 5*u n^8 := by
    have he : (d:ℝ)*W ≤ H := by exact_mod_cast (Nat.le_div_iff_mul_le s.wp).mp (hd d h).2
    linarith only [he,s.Hbounds.1,Nat.cast_nonneg (α:=ℝ) H]
  refine ⟨s.y1,by unfold reserve;positivity,s.quota_large,s.pool,s.middle,?_,?_,?_,?_⟩
  · refine thin_by_rule s.wz hl (by norm_num [reserve]) hr ?_ ?_
    · unfold reserve; linarith only [s.ybudget,s.logW]
    · intro x hx
      exact ⟨ne_of_mem_erase hx,(mem_filter.mp (mem_of_mem_erase hx)).2,trivial⟩
  · refine thin_by_rule s.wz hl (by norm_num [reserve]) hm ?_ ?_
    · unfold reserve tiny; linarith only [s.ybudget,s.logW]
    · intro x hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      have hx2 := ((ht x).mp h').1
      exact ⟨by omega,(mem_filter.mp h).2,h'⟩
  · intro d h
    exact fibre_by_rule hl hr (hd d h).1 (hw d h) s.upper_pay.1
      (s.not_short (hd d h).2) (fun _ hp => ⟨hp,trivial⟩)
  · intro d h
    exact fibre_by_rule hl hm (hd d h).1 (hw d h) s.upper_pay.2
      (s.not_short (hd d h).2) (fun _ hp => mem_filter.mp hp)

def step : ℕ := 8000*100000000*800*250
lemma schedule {t n : ℕ} (ht : 1 ≤ t)
    (h : t = Nat.log 10 n.sqrt / step) :
    Stage n n.sqrt (width t) ((width t)^100000000) := by
  have hstep : 0 < step := by unfold step;positivity
  let W := width t
  let z := W^100000000
  have hw : 100 ≤ W :=
    (show 100 = 10^2 by decide).le.trans (Nat.pow_le_pow_right (by decide : 0<10)
      (show 2≤4000*t+4000*t by omega))
  have hW : 0<W := by linarith
  have hz : W ≤ z := le_self_pow₀ hW (by decide)
  have hz' : 0 < z := hW.trans_le hz
  have hc : (z^800)^250 = 10^(t*step) := by
    unfold z W width step
    rw [←pow_mul,←pow_mul,←pow_mul]
    rw [show 4000*t+4000*t=8000*t by omega]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have ht' : t*step ≤ Nat.log 10 n.sqrt := h ▸ Nat.div_mul_le_self _ _
  have hp : 0 < n.sqrt := Nat.pos_of_ne_zero (by
    intro he
    simp [he] at ht'
    omega)
  have hu : n.sqrt ≤ ((z^800)^250)^2 := by
    rw [hc,←pow_mul]
    refine (Nat.lt_pow_succ_log_self (by decide : 1<10) n.sqrt).le.trans
      (Nat.pow_le_pow_right (by decide) ?_)
    have hb := Nat.lt_div_mul_add (a:=Nat.log 10 n.sqrt) hstep
    rw [←h] at hb
    have ht'' := Nat.le_mul_of_pos_left step ht
    omega
  refine ⟨hw,hz,hc.le.trans (Nat.pow_le_of_le_log hp.ne' ht'),
    by rw [sq]; exact Nat.sqrt_le _,Nat.lt_succ_sqrt' _,?_,?_⟩
  · rw [Nat.cast_pow,log_pow]; norm_num
  · have hm := log_le_log (show (0:ℝ) < n.sqrt by exact_mod_cast hp)
      (show (n.sqrt:ℝ) ≤ (((z^800)^250)^2:ℕ) by exact_mod_cast hu)
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,log_pow] at hm
    norm_num only [Nat.cast_ofNat] at hm
    change _ ≤ 1000000 * log (z:ℝ)
    linarith only [hm,Real.log_natCast_nonneg z]

theorem mass_of_obstruction {T : Set ℕ} (ht : IsSieve T) (ho : Obstruction T) :
    CentralMass T := by
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 ((rules ho
    (show 0<tiny by unfold tiny;positivity)).and (eventually_ge_atTop 1))
  let M := 10^(t₀*step)
  filter_upwards [eventually_ge_atTop (M*M)] with n hn
  have ht' : t₀ ≤ Nat.log 10 n.sqrt / step :=
    (Nat.le_div_iff_mul_le (by unfold step; positivity)).mpr
      (Nat.le_log_of_pow_le (by decide) (Nat.le_sqrt.mpr hn))
  obtain ⟨h,hl⟩ := h₀ _ ht'
  have s := schedule hl (n:=n) rfl
  obtain ⟨hr,hm⟩ := h _ s.wz
  exact mass_of_rough (s.rough_estimates ht hr hm)

end
end A397051Transfer.Brun
end

-- A397051/HarmonicTransfer.lean
section

open Filter Finset Real OMA.S_oeis_a397051
namespace A397051Transfer
noncomputable section
open scoped Classical

lemma sqrt_u (n : ℕ) : √(n:ℝ) = u n ^ 8 := by
  have h : (u n ^ 8)^2 = n := by
    rw [←pow_mul,show 8*2=16 by decide,u_pow]
  exact h ▸ (Real.sqrt_sq (by positivity : 0 ≤ u n^8))

def lengthWindow (k : ℕ) : Finset ℕ :=
  Icc (2*k/9) (2*k/9 + ⌊√(k:ℝ)/5⌋₊)

lemma window_size (k : ℕ) : √(k:ℝ)/5 ≤ ((lengthWindow k).card:ℝ) := by
  unfold lengthWindow
  rw [Nat.card_Icc,show 2*k/9 + ⌊√(k:ℝ)/5⌋₊ + 1 - 2*k/9 = ⌊√(k:ℝ)/5⌋₊ + 1 by omega,Nat.cast_succ]
  exact (Nat.lt_floor_add_one _).le

lemma window_spec {k n : ℕ} (hk : 45 ≤ k) (hn : n ∈ lengthWindow k) :
    2*k/9 ≤ n ∧ n ≤ k ∧ |centered n k| ≤ 5 * √(n:ℝ) := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  have h1 : 5 ≤ (n:ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
  have h2 : (k:ℝ) ≤ 5*n := by exact_mod_cast (show k ≤ 5*n by omega)
  have h3 : 2*(k:ℝ) ≤ 9*n+8 := by exact_mod_cast (show 2*k ≤ 9*n+8 by omega)
  have h4 : 9*(n:ℝ) ≤ 2*k + 9*(⌊√(k:ℝ)/5⌋₊:ℝ) := by
    exact_mod_cast (show 9*n ≤ 2*k+9*⌊√(k:ℝ)/5⌋₊ by omega)
  have h5 := Nat.floor_le (by positivity : (0:ℝ) ≤ √(k:ℝ)/5)
  have h6 : 45 ≤ (k:ℝ) := by exact_mod_cast hk
  have h7 : √(k:ℝ) ≤ k := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h8 : 2 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have h9 : √(k:ℝ) ≤ 5/2 * √(n:ℝ) := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    exact ⟨by positivity,by linarith⟩
  refine ⟨hl,?_,?_⟩
  · exact_mod_cast (show (n:ℝ) ≤ k by linarith)
  · unfold centered
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end A397051Transfer
end

-- A397051/DigitRecip.lean
section

open Filter Finset Real OMA.S_oeis_a397051
namespace A397051Transfer
noncomputable section
open scoped Classical

lemma weighted_multiplicity {p k : ℕ} (hp : p < 10^k) :
    (∑ n ∈ range (k+1), if p < 10^n then (p:ℝ) / 10^n else 0) ≤ 2 - p / (10:ℝ)^k := by
  induction k with
  | zero =>
    have h : p = 0 := by simpa using hp
    simp [h]
  | succ k ih =>
    rw [Finset.sum_range_succ,if_pos hp]
    by_cases h : p < 10^k
    · rw [pow_succ (10:ℝ)]
      have h0 : 0 ≤ (p:ℝ) / 10^k := by positivity
      rw [← div_div]
      linarith [ih h]
    · have hz : ∀ n ∈ range (k+1), ¬ p < 10^n := by
        intro n hn
        exact not_lt.mpr ((Nat.pow_le_pow_right (by decide : 0<10)
          (Nat.le_of_lt_succ (mem_range.mp hn))).trans (not_lt.mp h))
      rw [sum_eq_zero (fun n hn => if_neg (hz n hn))]
      have hx : (p:ℝ) / 10^(k+1) < 1 := by
        rw [div_lt_iff₀ (by positivity),one_mul]
        exact_mod_cast hp
      linarith

def slicePrimes (k : ℕ) := (range (10^k)).filter (fun p => p.Prime ∧ ds p = k)

lemma digit_recip_bound (k : ℕ) :
    ∑ n ∈ range (k+1), primeSlice n k / 10^n ≤ 2 * recip (slicePrimes k) := by
  have he : ∀ n ∈ range (k+1),
      primeSlice n k / 10^n =
      ∑ p ∈ slicePrimes k, (if p < 10^n then 1 / (10:ℝ)^n else 0) := by
    intro n hn
    have hsub := Nat.pow_le_pow_right (by decide : 0<10) (Nat.le_of_lt_succ (mem_range.mp hn))
    have he : ((slicePrimes k).filter (fun p => p < 10^n)) =
        ((range (10^n)).filter fun p => p.Prime ∧ ds p = k) := by
      ext p
      simp only [slicePrimes,mem_filter,mem_range]
      exact ⟨fun ⟨⟨_,hp⟩,hr⟩ => ⟨hr,hp⟩,fun ⟨hr,hp⟩ => ⟨⟨hr.trans_le hsub,hp⟩,hr⟩⟩
    rw [←sum_filter, he,sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one, primeSlice]
  rw [sum_congr rfl he, sum_comm, recip,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hr,hpr,_⟩ := mem_filter.mp hp
  have hp0 : (0:ℝ)<p := by exact_mod_cast hpr.pos
  apply le_of_mul_le_mul_left _ hp0
  rw [mul_sum, mul_left_comm (p:ℝ) 2, mul_one_div, div_self hp0.ne',mul_one]
  have hx := weighted_multiplicity (mem_range.mp hr)
  refine le_trans ?_ (le_trans hx (sub_le_self 2 (by positivity)))
  apply sum_le_sum
  intro n _
  split <;> simp [div_eq_mul_inv]

lemma slice_selected {T : Set ℕ} (hT : IsSieve T) {k p : ℕ} (hk : allowed T k)
    (hp : p ∈ slicePrimes k) : p.Prime ∧ p ∈ T := by
  obtain ⟨_,hpr,he⟩ := mem_filter.mp hp
  refine ⟨hpr,(hT p).mpr ⟨hpr.two_le,fun d hd _ => ?_⟩⟩
  change ¬ d ∣ ds p
  rw [he]
  exact hk.2 d hd

lemma slice_disjoint (D : Finset ℕ) :
    Set.PairwiseDisjoint (D : Set ℕ) slicePrimes := by
  intro i _ j _ hne
  refine Finset.disjoint_left.mpr (fun p hi hj => hne ?_)
  exact (mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2

lemma prime_omitted {T : Set ℕ} (hT : IsSieve T) {p : ℕ} (hp : p.Prime)
    (h : p ∉ T) : allowed T p := by
  refine ⟨hp.pos,fun d hd hdv => ?_⟩
  rcases (Nat.dvd_prime hp).mp hdv with rfl|rfl
  · have := ((hT 1).mp hd).1
    omega
  · exact h hd

end
end A397051Transfer
end

-- A397051/MarkedPrimes.lean
section

open Filter Finset Real OMA.S_oeis_a397051
namespace A397051Transfer
noncomputable section
open scoped Classical

def unitsMod (Q : ℕ) := (range Q).filter (fun a => Q.Coprime a)

theorem density_units {F : Finset ℕ} (hp : ∀ p ∈ F, p.Prime) :
    let Q := ∏ p ∈ F, p
    ((unitsMod Q).card:ℝ) / Q ≤ exp (- recip F) := by
  intro Q
  have hQ : 0<Q := Finset.prod_pos (fun p h => (hp p h).pos)
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have he := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors Q)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
    Rat.cast_inv] at he
  have e : Q.primeFactors = F := Nat.primeFactors_prod hp
  rw [e] at he
  unfold unitsMod
  rw [← Nat.totient_eq_card_coprime,he,mul_div_cancel_left₀ _ hQr.ne',recip,
    ←sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp'
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (hp _ hp').pos
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  · intro p _
    rw [one_div,sub_eq_add_neg,add_comm]
    exact Real.add_one_le_exp _

end
end A397051Transfer
end

-- A397051/FreeMinor.lean
section
open Real Finset ArithmeticFunction
namespace MoranCount.Minor
open Harmonic
noncomputable section
variable {X x d : ℕ} {y : ℂ}
lemma free_mesh_size (g : Good X) (hd : d ∈ levels X) :
    mesh X d ≤ cutoff X^3 := by
  have he : d ≤ 9*len X := (mem_Icc.mp hd).2
  have hh := he.trans ((R_large g).trans (R_small g))
  rw [mesh,pow_succ',sq]
  exact Nat.mul_le_mul_right _ hh

lemma free_mesh_four (g : Good X) (hd : d ∈ levels X) :
    mesh X d ^ 4 ≤ 10^(24*short X) := by
  refine (Nat.pow_le_pow_left (free_mesh_size g hd) 4).trans ?_
  rw [← pow_mul,cutoff,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma free_mesh_error (g : Good X) (hd : d ∈ levels X) :
    mesh X d * 10^(2*(24*short X)) * P X ≤ X := by
  refine le_trans ?_ (cutoff_power g)
  have he : (10:ℕ)^(2*(24*short X)) = cutoff X^48 := by
    rw [cutoff,← pow_mul,show 2*(24*short X)=short X*48 by ring]
  rw [he]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (free_mesh_size g hd)) (P_small g)).trans ?_
  rw [← pow_add,← pow_succ]
  exact Nat.pow_le_pow_right (cutoff_pos X) (by decide)

theorem free_all_blocks (g : Good X) (hy : Strong X y) (hd : d ∈ levels X) :
    AllBlocks y d (cutoff X) X (P X) := by
  intro m n hm hn hmn hratio
  have hR := R_large g
  have hs := R_small g
  have hl := g.lenmin
  have hd' : d ≤ R X := ((mem_Icc.mp hd).2).trans hR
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
lemma free_cost_bound (g : Good X) (hy : Strong X y) (hd : d ∈ levels X) :
    ∑ v ∈ Icc 1 (mesh X d), cost y (24*short X) X v ≤
      20000*(len X:ℝ)^3*X/P X := by
  have hp : (0:ℝ) < P X := by exact_mod_cast P_pos X
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have h₀ : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by linarith [g.base])
  have h₁ : mesh X d ≤ X := (free_mesh_size g hd).trans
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
    exact_mod_cast free_mesh_error g hd
  have h₄ := decay_pos hy.1
  have h₅ : 1 + L (mesh X d)^3 ≤ 9000*(len X:ℝ)^3 := by
    linarith [pow_le_pow_left₀ hl'.le hl 3,one_le_pow₀ hk (n:=3)]
  refine (total_cost hy.1 (free_mesh_four g hd) X).trans ?_
  refine (add_le_add (mul_le_mul (mul_le_mul (show (X:ℝ)+1 ≤ 2*X by linarith) h₂
    (by positivity) (by positivity)) h₅ (by positivity) (by positivity)) hm).trans ?_
  field_simp
  linarith [one_le_pow₀ hk (n:=3)]

theorem free_lambda_bound (g : Good X) (hy : Strong X y) (hd : d ∈ levels X) (hx : d*x ≤ X) :
    ‖∑ n ∈ Icc 1 x, (vonMangoldt n:ℂ) * y^S (d*n)‖ ≤
      100000000 * X / (len X:ℝ)^5 := by
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have hp : (0:ℝ) < P X := by exact_mod_cast P_pos X
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hk' : (0:ℝ) < len X := by linarith
  have he : 100000000*(X:ℝ)/(len X:ℝ)^5 = 100000000*(len X:ℝ)^5*X/P X := by
    rw [P,Nat.cast_pow]; field_simp
  rw [he]
  rcases le_total x (cutoff X) with h|h
  · exact ((head hy.1 d x).trans (small_head g h)).trans (by gcongr;norm_num)
  have hb := high_bound hy.1 hd' (free_all_blocks g hy hd) (cutoff_pos _) h hx
  have hc := free_cost_bound g hy hd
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

theorem free_digit_prime_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, Good X → ∀ d ∈ levels X, ∀ y : ℂ, Strong X y →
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
    (fun x hx => free_lambda_bound g hy hd ((Nat.mul_le_mul_left d hx).trans
      (Nat.mul_div_le _ _)))).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_of_eq (by ring))
end
end MoranCount.Minor
end

-- A397051/FreeSample.lean
section
open Real Finset Filter Topology
namespace MoranCount.Free
open Harmonic Decimal
noncomputable section

def factor (X : ℕ) := Real.log X / X
def basket (X d : ℕ) := (range (X+1)).filter fun p => p.Prime ∧ p%9=d%9
def amount (X d : ℕ) := factor X * (basket X d).card
def unitPay (X d : ℕ) := factor X * (basket X d).card / (X/9:ℕ)
def actual (X d j : ℕ) := (factor X:ℂ) * ∑ p ∈ basket X d, phase X d j p
def gap (X d j : ℕ) := actual X d j - (unitPay X d:ℂ) * ∑ i ∈ refs X d, phase X d j (i+1)
def counts (X d : ℕ) := ((basket X d).filter fun p => S p = d).card

lemma basket_bound {X d p : ℕ} (hp : p ∈ basket X d) : p ≤ X :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)

lemma class_wave {X d D U j h : ℕ} (hj : j ∈ Icc D U)
    (hh : ¬10 ∣ h) {E : ℝ} (he : PrimeLinear X 1 D U E) :
    ‖∑ p ∈ basket X d, wave (grid j) h p‖ ≤ E := by
  simpa only [filter_filter,basket,id_eq,one_mul,Nat.div_one] using sieve
    (s:=(range (X/1+1)).filter Nat.Prime) (u:=id) Nat.one_pos d hj hh he

def recorded (X d : ℕ) : (ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun := fun f => (factor X:ℂ) * ∑ p ∈ basket X d, f p -
    (unitPay X d:ℂ) * ∑ i ∈ refs X d, f (i+1)
  map_add' := by
    intro f g
    simp only [Pi.add_apply,sum_add_distrib]
    ring
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum]
    ring

lemma recorded_apply (X d : ℕ) (f : ℕ → ℂ) :
    recorded X d f = (factor X:ℂ) * ∑ p ∈ basket X d, f p -
    (unitPay X d:ℂ) * ∑ i ∈ refs X d, f (i+1) := rfl

lemma factor_nn (X : ℕ) : 0 ≤ factor X := by unfold factor; positivity
lemma unitPay_nn (X d : ℕ) : 0 ≤ unitPay X d := by unfold unitPay factor; positivity

lemma unitPay_mass {X : ℕ} (hx : 9 ≤ X) (d : ℕ) :
    unitPay X d * (refs X d).card = amount X d := by
  rw [ref_card,unitPay,div_mul_cancel₀ _ (Decimal.Bpos hx).ne']
  rfl

lemma recorded_constant {X : ℕ} (hx : 9 ≤ X) (d : ℕ) : recorded X d 1 = 0 := by
  rw [recorded_apply]
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one]
  have h := congrArg (fun x : ℝ => (x:ℂ)) (unitPay_mass hx d)
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast,amount] at h
  rw [h,sub_self]

lemma recorded_bound (X d : ℕ) (f : ℕ → ℂ) :
    ‖recorded X d f‖ ≤ factor X * ‖∑ p ∈ basket X d, f p‖ +
      unitPay X d * ‖∑ i ∈ refs X d, f (i+1)‖ := by
  rw [recorded_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (factor_nn _),abs_of_nonneg (unitPay_nn _ _)]

lemma recorded_sup {X : ℕ} (hx : 9 ≤ X) (d : ℕ) {f : ℕ → ℂ} {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C) : ‖recorded X d f‖ ≤ 2 * amount X d * C := by
  have h (s : Finset ℕ) (g : ℕ → ℕ) : ‖∑ i ∈ s, f (g i)‖ ≤ s.card * C := by
    rw [← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ (fun i _ => hf (g i)))
  refine (recorded_bound X d f).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h _ (fun p => p)) (factor_nn _))
    (mul_le_mul_of_nonneg_left (h _ (fun i => i+1)) (unitPay_nn _ _))).trans ?_)
  rw [← mul_assoc,← mul_assoc (unitPay X d),unitPay_mass hx]
  exact le_of_eq (by unfold amount;ring)

lemma recorded_total {X d : ℕ} (f : ℕ → ℂ) :
    ‖recorded X d f‖ ≤ (factor X + unitPay X d) * ∑ x ∈ range (10^len X), ‖f x‖ := by
  have h (s : Finset ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g ↑s) (hb : ∀ i ∈ s, g i ≤ X) :
      ‖∑ i ∈ s, f (g i)‖ ≤ ∑ x ∈ range (10^len X), ‖f x‖ := by
    rw [← sum_image (f:=f) hg]
    refine (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((hb i hi).trans_lt (pow_above X))
  rw [add_mul]
  exact (recorded_bound _ _ f).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h _ (fun p => p) (fun _ _ _ _ he => he) (fun _ hp => basket_bound hp)) (factor_nn _))
    (mul_le_mul_of_nonneg_left (h _ (fun i => i+1) (fun _ _ _ _ he =>
      Nat.add_right_cancel he) (fun _ hi => (mem_range.mp (mem_filter.mp hi).1).trans_le
        (ref_le X))) (unitPay_nn _ _)))

def fee (X d U : ℕ) (E : ℝ) := factor X * E + unitPay X d * (9*(grid U:ℝ))

theorem recorded_small {X d D U : ℕ} (hx : 9 ≤ X) {E : ℝ}
    (he : PrimeLinear X 1 D U E) : Small D U (recorded X d) (fee X d U E) := by
  refine ⟨recorded_constant hx d,?_⟩
  intro j hj h hh
  exact (recorded_bound _ _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (class_wave hj hh he) (factor_nn _))
    (mul_le_mul_of_nonneg_left (reference_wave X d hj hh) (unitPay_nn _ _)))

theorem class_estimate {X d D U : ℕ} (hx : 9 ≤ X) {E : ℝ}
    (hE : 0 ≤ E) (he : PrimeLinear X 1 D U E)
    {I : Finset ℕ} (hI : I ⊆ Icc D U) (hi : I ⊆ range (len X)) (H : ℕ)
    {z : ℂ} (hz : z.re = 0) (hz' : ‖z‖ ≤ 1) (h : ‖z‖ * (range (len X) \ I).card ≤ 1)
    {B : ℝ} (hb : 1 ≤ B) (hc : (I.card:ℝ) * loss U ≤ B) :
    ‖recorded X d (char z (range (len X)))‖ ≤
      2 * amount X d * (2 * (‖z‖ * (range (len X) \ I).card)) +
      ((factor X + unitPay X d) * (10^len X * remCost (len X) H z) +
      (H:ℝ) * B^H * fee X d U E) := by
  have he' : 0 ≤ fee X d U E := by
    have h₁ := factor_nn X
    have h₂ := unitPay_nn X d
    unfold fee
    positivity
  have h₁ := recorded_sup hx d (f:=char z (range (len X)) - char z I)
    (fun x => char_diff hi hz h x)
  have h₂ := (recorded_total (X:=X) (d:=d) (char z I - poly z I H)).trans
    (mul_le_mul_of_nonneg_left (remainder (H:=H) hi h) (add_nonneg (factor_nn _) (unitPay_nn _ _)))
  have h₃ := polynomial he' (recorded_small hx he) hI H hz' hb hc
  rw [map_sub] at h₁ h₂
  exact (norm_le_norm_sub_add _ (recorded X d (char z I))).trans (add_le_add h₁
    ((norm_le_norm_sub_add _ (recorded X d (poly z I H))).trans (add_le_add h₂ h₃)))
theorem class_phase (X d j r : ℕ) :
    ‖gap X d j‖ = ‖recorded X d (char (angle X j r) (range (len X)))‖ := by
  let z := angle X j r
  let f := char z (range (len X))
  have hp (p : ℕ) (h : p ∈ basket X d) :
      phase X d j p = rotate X d z * f p :=
    phase_angle (basket_bound h) (mem_filter.mp h).2.2 j r
  have hi (i : ℕ) (h : i ∈ refs X d) :
      phase X d j (i+1) = rotate X d z * f (i+1) :=
    phase_angle ((mem_range.mp (mem_filter.mp h).1).trans_le (ref_le X)) (mem_filter.mp h).2 j r
  have he : gap X d j = rotate X d z * recorded X d f := by
    rw [gap,actual,recorded_apply,sum_congr rfl hp,sum_congr rfl hi,
      ← mul_sum,← mul_sum]
    ring
  rw [he,norm_mul,rotate_norm _ _ (angle_re _ _ _),one_mul]
end
end MoranCount.Free
end

-- A397051/FreeMajor.lean
section
open Real Finset Filter Topology
namespace MoranCount.Free
open Harmonic Decimal
noncomputable section

lemma total_limit : Tendsto (fun X => factor X * (AP.counted 1 0 X:ℝ)) atTop (𝓝 1) := by
  have h := AP.count_limit (by decide : 0<1) (by decide : Nat.Coprime 0 1) (by decide)
  norm_num at h
  exact h.congr fun X => by unfold factor; ring

lemma amount_bound : ∀ᶠ X in atTop, ∀ d, amount X d ≤ massCeil := by
  filter_upwards [total_limit.eventually_le_const
    (show 1 < massCeil by unfold massCeil;linarith [coeff_pos])] with X hx
  intro d
  have hs : (basket X d).card ≤ AP.counted 1 0 X := by
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1,Nat.mod_one _⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (factor_nn X)).trans hx

theorem linear : ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, Good X →
    PrimeLinear X 1 (low X) (high X) (C*(len X:ℝ)^3*X/gain X) := by
  obtain ⟨C,hC,h⟩ := Vaughan.linear_bound
  refine ⟨C,hC,?_⟩
  intro X g q a _ hcop hl hu
  have hq : gain X^2 ≤ q := by
    rw [one_mul] at hl
    exact (Nat.pow_le_pow_right g.gain_pos (by decide : 2 ≤ 8)).trans
      (g.saving.trans ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ _)).trans hl))
  exact h X (X/1) q (gain X) a (Nat.div_le_self _ _) g.gain_pos g.power_small
    hq ((Nat.mul_le_mul_right _ hu).trans g.upper_q) hcop

lemma factor_le (X : ℕ) : factor X ≤ 81*(len X:ℝ)^2/X := by
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  unfold factor
  exact div_le_div_of_nonneg_right (by nlinarith [Vaughan.log_len (le_refl X)]) (by positivity)

variable {X d : ℕ}
lemma weights (g : Good X) (hm : amount X d ≤ massCeil) :
    factor X + unitPay X d ≤ budget * (len X:ℝ)^2/X := by
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by linarith [g.base])
  have hx : (X:ℝ) ≤ 18*(X/9:ℕ) := by
    exact_mod_cast (show X ≤ 18*(X/9:ℕ) by have := g.base;omega)
  have hb := Bpos g.base
  have hk : (1:ℝ) ≤ (len X:ℝ)^2 := one_le_pow₀ (by exact_mod_cast len_pos X)
  have hs := factor_le X
  have ho : unitPay X d ≤ 18 * massCeil / X := by
    change amount X d / (X/9:ℕ) ≤ _
    rw [div_le_div_iff₀ hb hp]
    exact (mul_le_mul hm hx hp.le massCeil_pos.le).trans (le_of_eq (by ring))
  refine (add_le_add hs ho).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  unfold budget
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right
    (mul_nonneg (by norm_num) massCeil_pos.le) hk)

lemma rem_paid (g : Good X) (hm : amount X d ≤ massCeil)
    {z : ℂ} (hz : ‖z‖ ≤ 400*(l X)^2/(u X)^2) :
    (factor X + unitPay X d) * (10^len X * remCost (len X) (degree X) z) ≤
      10 * budget / (len X:ℝ) := by
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by linarith [g.base])
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hb := budget_pos
  have hr : 0 ≤ remCost (len X) (degree X) z := by unfold remCost; positivity
  refine (mul_le_mul (weights g hm) (mul_le_mul (pow_below (X:=X) (by linarith [g.base]))
    (g.rem hz) hr (by positivity)) (by positivity) (by positivity)).trans ?_
  have hk' : (0:ℝ) < len X := by linarith
  field_simp
  linarith

lemma joint_paid (g : Good X) (hm : amount X d ≤ massCeil) {C : ℝ} (hC : 0 < C) :
    (degree X:ℝ) * ((len X:ℝ)^3)^degree X *
      fee X d (high X) (C*(len X:ℝ)^3*X/gain X) ≤ budget*(C+1)/len X := by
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
  have hcost : fee X d (high X) (C*(len X:ℝ)^3*X/gain X) ≤
      budget*(len X:ℝ)^2/X * ((C+1)*A) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (weights g hm) (by positivity))
    rw [fee,add_mul]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (factor_nn _)
      rw [show C*(len X:ℝ)^3*X/gain X = C*A by unfold A;ring]
      exact mul_le_mul_of_nonneg_right (by linarith) ha
    · exact mul_le_mul_of_nonneg_left (h₁.trans (le_mul_of_one_le_left ha (by linarith))) (unitPay_nn _ _)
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
theorem major_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, ∀ d, ∀ j ∈ major X, ‖gap X d j‖ ≤ C * (l X)^2 / u X := by
  obtain ⟨C,hC,h⟩ := linear
  have hm := massCeil_pos
  have hb := budget_pos
  refine ⟨3200*massCeil + (10*budget + budget*(C+1)),by positivity,?_⟩
  filter_upwards [eventually_good,amount_bound] with X g ha
  intro d j hj
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hj
  have hu := u_pos X
  have hl : 1 ≤ l X := by linarith [g.logmin]
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hk' : (0:ℝ) < len X := by linarith
  have hle : 1/(len X:ℝ) ≤ l X ^ 2/u X := by
    have h₀ : u X ≤ (len X:ℝ) := by rw [← u_four];exact le_self_pow₀ (u_ge _) (by decide)
    exact div_le_div₀ (by positivity) (one_le_pow₀ hl) hu h₀
  have hangle := angle_bound hr
  obtain ⟨hz,he,he'⟩ := g.char_bounds hangle
  have hm' := ha d
  rw [class_phase X d j r]
  refine (class_estimate (d:=d) g.base (by positivity) (h X g) (I:=mid X) (by exact subset_refl _)
    g.sub (degree X) (angle_re _ _ _) hz (he.trans he') (one_le_pow₀ hk) g.price).trans ?_
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)
  refine (add_le_add hh (add_le_add (rem_paid g hm' hangle) (joint_paid g hm' hC))).trans ?_
  rw [← add_div]
  refine (add_le_add le_rfl (show (10*budget + budget*(C+1))/(len X:ℝ) ≤
    (10*budget + budget*(C+1))*(l X^2/u X) by
      rw [← mul_one_div];exact mul_le_mul_of_nonneg_left hle (by positivity))).trans ?_
  exact le_of_eq (by ring)

end
end MoranCount.Free
end

-- A397051/FreeEstimate.lean
section
open Real Finset Filter Topology
namespace MoranCount.Free
open Harmonic Decimal Minor
noncomputable section

lemma filtered {X j d : ℕ} (hj : j ∈ minor X) {E : ℝ}
    (h : ∀ y : ℂ, Strong X y → ‖∑ p ∈ range (X+1) with p.Prime, y^S p‖ ≤ E) :
    ‖∑ p ∈ basket X d, phase X d j p‖ ≤ E := by
  let s := (range (X+1)).filter Nat.Prime
  have hs : basket X d = s.filter (fun p => p%9=d%9) := by rw [basket,show s=_ from rfl,filter_filter]
  have he : (9:ℂ) * (∑ p ∈ basket X d, phase X d j p) =
      ∑ r ∈ range 9, (∑ p ∈ s, shiftedRoot X j r ^ S p) / shiftedRoot X j r ^ d := by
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

theorem minor_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, ∀ d, ∀ j ∈ minor X, ‖actual X d j‖ ≤ C * (l X)^4 / (u X)^3 := by
  obtain ⟨C,hC,h⟩ := free_digit_prime_bound
  refine ⟨81*C,by positivity,?_⟩
  filter_upwards [eventually_good] with X g
  intro d j hj
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0 < X by linarith [g.base])
  have hk : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have hk' : (0:ℝ)<len X := by linarith
  have hu := u_pos X
  have hl : 1 ≤ l X := by linarith [g.logmin]
  have hs := factor_le X
  have h₁ : 1 ∈ levels X := mem_Icc.mpr ⟨le_rfl,by unfold width; omega⟩
  have hh : ∀ y : ℂ, Strong X y → ‖∑ p ∈ range (X+1) with p.Prime, y^S p‖ ≤ C*X/(len X:ℝ)^5 := by
    simpa only [Nat.div_one,one_mul] using h X g 1 h₁
  rw [actual,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (factor_nn X)]
  refine (mul_le_mul hs (filtered (d:=d) hj hh) (norm_nonneg _) (by positivity)).trans ?_
  have hh : u X ≤ len X := by rw [← u_four]; exact le_self_pow₀ (u_ge X) (by decide)
  refine le_trans (b:=81*C/(len X:ℝ)^3) (le_of_eq (by field_simp)) ?_
  exact div_le_div₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
    (by positivity) (pow_le_pow_left₀ hu.le hh _)
theorem reference_minor :
    ∀ᶠ X in atTop, ∀ d, ∀ j ∈ minor X,
      ‖(unitPay X d : ℂ) * ∑ i ∈ refs X d, phase X d j (i+1)‖ ≤
        190 * massCeil / (len X:ℝ)^4 := by
  filter_upwards [eventually_ge_atTop 9, len_tendsto.eventually_ge_atTop 10,
    (Real.tendsto_log_atTop.comp lenR_tendsto).eventually_ge_atTop 1,amount_bound]
    with X hx hk hl hm
  intro d j hj
  have hb := Bpos hx
  have ho : 0 ≤ unitPay X d := by unfold unitPay factor; positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg ho]
  have ha : unitPay X d ≤ massCeil / (X/9:ℕ) :=
    div_le_div_of_nonneg_right (hm d) hb.le
  have hp : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have hh := massCeil_pos
  refine (mul_le_mul ha (reference_minor_raw hx hk hl hj d) (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

lemma matched_error {X d : ℕ} (hd : d ∈ levels X) :
    |factor X * (counts X d : ℝ) - unitPay X d * (refCard X d : ℝ)| ≤ spectralFor gap X d := by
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
  have hh := norm_sum_le (range (modulus X)) (gap X d)
  unfold gap at *
  unfold actual at hh
  rw [sum_sub_distrib, extract hd (basket X d) (fun i => i) (fun _ h => basket_bound h), extract hd (refs X d) (fun i => i+1)
    (fun _ hi => le_trans (mem_range.mp (mem_filter.mp hi).1) (ref_le X)), hs,
    ← mul_sub, norm_mul] at hh
  change ‖(modulus X : ℂ)‖ * ‖(factor X : ℂ) * (counts X d : ℂ) -
    (unitPay X d : ℂ) * (refCard X d : ℂ)‖ ≤ _ at hh
  have hc : (factor X : ℂ) * (counts X d : ℂ) - (unitPay X d : ℂ) * (refCard X d : ℂ) =
      ((factor X * (counts X d : ℝ) - unitPay X d * (refCard X d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast] at hh
  exact hh

theorem spectrum_bound {C : ℝ} {X : ℕ} (hc : 0 ≤ C) (hl : 1 ≤ l X)
    (h₁ : ∀ d, ∀ j ∈ major X, ‖gap X d j‖ ≤ C * (l X)^2 / u X)
    (h₂ : ∀ d, ∀ j ∈ minor X, ‖gap X d j‖ ≤ C * (l X)^4 / (u X)^3) (d : ℕ) :
    spectralFor gap X d ≤ 2011 * C * (l X)^4 / (u X)^3 := by
  have hu := u_pos X
  have hm : (0:ℝ) < modulus X := by exact_mod_cast modulus_pos X
  let f (j : ℕ) := ‖gap X d j‖
  have hminor : ((minor X).card : ℝ) ≤ modulus X := by
    exact_mod_cast le_trans (card_le_card (sdiff_subset (s := range (modulus X)) (t := major X)))
      (card_range _).le
  have ha : (∑ j ∈ minor X, f j) ≤ modulus X * (C * (l X)^4 / (u X)^3) := by
    have h := sum_le_card_nsmul (minor X) f _ (h₂ d)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hminor (by positivity))
  have hb : (∑ j ∈ major X, f j) ≤ modulus X * (2010 * C * (l X)^4 / (u X)^3) := by
    have h := sum_le_card_nsmul (major X) f _ (h₁ d)
    rw [nsmul_eq_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (major_bound hl) (by positivity)).trans ?_)
    exact le_trans (le_of_eq (show 2010 * (u X)^2 * (l X)^2 * (C * (l X)^2 / u X) =
      (u X)^4 * (2010 * C * (l X)^4 / (u X)^3) by field_simp))
      (mul_le_mul_of_nonneg_right (modulus_ge X) (by positivity))
  change (∑ j ∈ range (modulus X), f j) / (modulus X:ℝ) ≤ _
  rw [div_le_iff₀ hm, ← sum_sdiff (major_subset X)]
  exact (add_le_add ha hb).trans (le_of_eq (by ring))

theorem slice_error : ∃ C : ℝ, 0<C ∧ ∀ᶠ X in atTop, ∀ d ∈ levels X,
    |factor X * (counts X d:ℝ) - unitPay X d * (refCard X d:ℝ)| ≤
      C * (l X)^4 / (u X)^3 := by
  obtain ⟨A,hA,ha⟩ := major_estimate
  obtain ⟨B,hB,hb⟩ := minor_estimate
  have hm := massCeil_pos
  refine ⟨2011*(A+B+190*massCeil),by positivity,?_⟩
  filter_upwards [ha,hb,reference_minor, (Real.tendsto_log_atTop.comp lenR_tendsto).eventually_ge_atTop 1]
    with X h₁ h₂ hr hl
  intro d hd
  have hu := u_pos X
  have hl' : 1 ≤ l X := hl
  refine (matched_error hd).trans (spectrum_bound (by positivity) hl' ?_ ?_ d)
  · intro a j hj
    exact (h₁ a j hj).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hu.le)
  intro a j hj
  have hk : (0:ℝ) < len X := by exact_mod_cast len_pos X
  have hk' : (1:ℝ) ≤ len X := by exact_mod_cast len_pos X
  have he : u X^3 ≤ (len X:ℝ)^4 :=
    (pow_le_pow_right₀ (u_ge X) (by decide : 3≤4)).trans
      ((u_four X).le.trans (le_self_pow₀ hk' (by decide : 4≠0)))
  have hp : 0 < l X := by linarith
  rw [gap,add_mul (A+B),add_div]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (h₂ a j hj).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
  exact (hr a j hj).trans (div_le_div₀ (by positivity)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl')) (by positivity) he)

end
end MoranCount.Free
end

-- A397051/IntegerLaw.lean
section
open Finset Real
namespace A397051Transfer.Model
noncomputable section
open scoped Classical

def bin (n : ℕ) (j : ℤ) : ℝ :=
  ((range (10^n)).filter (fun x => (ds x:ℤ) = j)).card
def prob (n k : ℕ) : ℝ := bin n k / (10:ℝ)^n

lemma bin_nn (n : ℕ) (j : ℤ) : 0 ≤ bin n j := by unfold bin;positivity
lemma prob_nn (n k : ℕ) : 0 ≤ prob n k := div_nonneg (bin_nn _ _) (by positivity)

lemma bin_nat (n k : ℕ) :
    bin n k = (((range (10^n)).filter (fun x => ds x = k)).card:ℝ) := by
  simp [bin]

lemma append_digit (m d : ℕ) (hd : d<10) : ds (10*m+d) = ds m+d := by
  by_cases h : d ≠ 0 ∨ m ≠ 0
  · unfold ds
    rw [Nat.add_comm,Nat.digits_add 10 (by decide) _ _ hd h,List.sum_cons,Nat.add_comm]
  push Not at h
  simp [h.1,h.2]

lemma split_digit (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ range (10*N), f m = ∑ m ∈ range N, ∑ d ∈ range 10, f (10*m+d) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ,sum_range_add,ih,Finset.sum_range_succ _ N]

lemma recurrence (n : ℕ) (j : ℤ) : bin (n+1) j = ∑ d ∈ range 10, bin n (j-d) := by
  simp only [bin,←sum_boole,pow_succ' (10:ℕ)]
  rw [split_digit,sum_comm]
  refine sum_congr rfl (fun d hd => sum_congr rfl (fun m _ => ?_))
  simp only [append_digit _ _ (mem_range.mp hd),Nat.cast_add,eq_sub_iff_add_eq]

lemma symmetric (n : ℕ) (j : ℤ) : bin n (9*(n:ℤ)-j) = bin n j := by
  induction n generalizing j with
  | zero => simp [bin,←sum_boole,ds,eq_comm]
  | succ n ih =>
    rw [recurrence,recurrence,←sum_range_reflect (fun d => bin n (j-d)) 10]
    refine sum_congr rfl (fun d hd => ?_)
    have : d < 10 := mem_range.mp hd
    rw [show 9*((n+1:ℕ):ℤ)-j-d = 9*n-(j-((10-1-d:ℕ):ℤ)) by omega,ih]

lemma left_mono {n : ℕ} (h : ∀ k : ℤ, 2*k+1 ≤ 9*n → bin n k ≤ bin n (k+1))
    {i j : ℤ} (hi : i≤j) (hj : 2*j ≤ 9*n) : bin n i ≤ bin n j := by
  induction j,hi using Int.leInduction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h j (by omega))

lemma by_distance {n : ℕ} (h : ∀ k : ℤ, 2*k+1 ≤ 9*n → bin n k ≤ bin n (k+1))
    {i j : ℤ} (hi : |2*j-9*(n:ℤ)| ≤ |2*i-9*(n:ℤ)|) : bin n i ≤ bin n j := by
  have aux (k : ℤ) : bin n (min k (9*n-k)) = bin n k := by
    rcases le_total k (9*n-k) with he|he
    · rw [min_eq_left he]
    rw [min_eq_right he,symmetric]
  rw [←aux i,←aux j]
  simp only [abs_eq_max_neg] at hi
  apply left_mono h <;> omega

theorem unimodal (n : ℕ) (k : ℤ) (hk : 2*k+1 ≤ 9*n) : bin n k ≤ bin n (k+1) := by
  induction n generalizing k with
  | zero =>
    have h : k≠0 := by omega
    have he : bin 0 k = 0 := by simp [bin,ds,Ne.symm h]
    rw [he];exact bin_nn _ _
  | succ n ih =>
    have hd : bin n (k-9) ≤ bin n (k+1) := by
      apply by_distance ih; simp only [abs_eq_max_neg]; omega
    rw [recurrence,recurrence,Finset.sum_range_succ _ 9,Finset.sum_range_succ' _ 9]
    simp only [Nat.cast_succ,Nat.cast_zero,sub_zero,add_sub_add_right_eq_sub]
    exact add_le_add le_rfl hd

theorem coefficient_order {n k j : ℕ} (h : |centered n k| ≤ |centered n j|) :
    bin n j ≤ bin n k := by
  apply by_distance (unimodal n)
  unfold centered at h
  exact_mod_cast h

end
end A397051Transfer.Model
end

-- A397051/IntegerMass.lean
section
open Finset Real
namespace A397051Transfer.Model
noncomputable section
open scoped Classical

def moment (n j : ℕ) := ∑ x ∈ range (10^n), centered n (ds x)^j

lemma moment_step (n j : ℕ) :
    moment (n+1) j = ∑ x ∈ range (10^n), ∑ d ∈ range 10,
      (centered n (ds x)+(2*(d:ℝ)-9))^j := by
  rw [moment,pow_succ' (10:ℕ),split_digit]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun d hd => ?_))
  rw [append_digit _ _ (mem_range.mp hd),centered,centered,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  ring

lemma second (n : ℕ) : moment n 2 = 33*n*(10:ℝ)^n := by
  have he (u : ℝ) : ∑ d ∈ range 10, (u+(2*(d:ℝ)-9))^2 = 10*u^2+330 := by
    norm_num [Finset.sum_range_succ];ring
  induction n with
  | zero => simp [moment,centered,ds]
  | succ n ih =>
    rw [moment_step]
    simp_rw [he]
    rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,←moment,ih,Nat.cast_succ,
      Nat.cast_pow,Nat.cast_ofNat,pow_succ (10:ℝ)]
    ring

lemma fourth (n : ℕ) : moment n 4 ≤ 4000*(n:ℝ)^2*10^n := by
  have he (u : ℝ) : ∑ d ∈ range 10, (u+(2*(d:ℝ)-9))^4 =
      10*u^4+1980*u^2+19338 := by
    norm_num [Finset.sum_range_succ];ring
  induction n with
  | zero => simp [moment,centered,ds]
  | succ n ih =>
    rw [moment_step]
    simp_rw [he]
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_range,nsmul_eq_mul,
      ←moment,←moment,second,Nat.cast_succ,Nat.cast_pow,Nat.cast_ofNat,pow_succ (10:ℝ)]
    linarith only [ih,show (0:ℝ) ≤ n * (10:ℝ)^n by positivity,
      show (0:ℝ) ≤ 10^n by positivity]

def rim (n : ℕ) := ((range (10^n)).image ds).filter fun j =>
  5*√(n:ℝ) ≤ |centered n j| ∧ |centered n j| ≤ 100*√(n:ℝ)
def rimSet (n : ℕ) := (range (10^n)).filter fun x => ds x ∈ rim n

lemma rim_count (n : ℕ) (hn : 0 < n) : (10:ℝ)^n ≤ 2000*(rimSet n).card := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  let z x := centered n (ds x)
  have e (x : ℕ) (hx : x ∈ range (10^n)) :
      10000*(n:ℝ)*(z x)^2 ≤ 250000*n^2 + (z x)^4 +
        if ds x ∈ rim n then 100000000*(n:ℝ)^2 else 0 := by
    have ha : (z x)^2 ≤ 25*n ∨ 10000*n ≤ (z x)^2 ∨ ds x ∈ rim n := by
      by_cases h : 5*√(n:ℝ) ≤ |z x|
      · by_cases h' : |z x| ≤ 100*√(n:ℝ)
        · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_image_of_mem _ hx,h,h'⟩))
        · have hq := pow_le_pow_left₀ (by positivity) (not_le.mp h').le 2
          rw [sq_abs,mul_pow,sq_sqrt hp.le] at hq
          exact Or.inr (Or.inl (by linarith))
      · have hq := pow_le_pow_left₀ (abs_nonneg _) (not_le.mp h).le 2
        rw [sq_abs,mul_pow,sq_sqrt hp.le] at hq
        exact Or.inl (by linarith)
    rcases ha with h | h | h
    · split <;> nlinarith [sq_nonneg ((z x)^2)]
    · have ht := mul_le_mul_of_nonneg_right h (sq_nonneg (z x))
      split <;> nlinarith
    · rw [if_pos h]
      nlinarith [sq_nonneg ((z x)^2-5000*n)]
  have hh := sum_le_sum e
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,card_range,Nat.cast_pow,Nat.cast_ofNat] at hh
  change 10000*(n:ℝ)*moment n 2 ≤ (10:ℝ)^n*(250000*n^2) + moment n 4 +
    (rimSet n).card * (100000000*(n:ℝ)^2) at hh
  rw [second] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0<(n:ℝ)^2)
  linarith only [hh,fourth n,show 0 ≤ (10:ℝ)^n*(n:ℝ)^2 by positivity]

lemma rim_card (n : ℕ) (hn : 0 < n) : ((rim n).card:ℝ) ≤ 101*√(n:ℝ) := by
  by_cases h : (rim n).Nonempty
  · let a := (rim n).min' h
    let b := (rim n).max' h
    have ha : a ∈ rim n := min'_mem _ _
    have hb : b ∈ rim n := max'_mem _ _
    have hs : rim n ⊆ Icc a b := fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
    have hc := card_le_card hs
    have ha' := (abs_le.mp (mem_filter.mp ha).2.2).1
    have hb' := (abs_le.mp (mem_filter.mp hb).2.2).2
    unfold centered at ha' hb'
    have h1 := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast hn)
    rw [Nat.card_Icc] at hc
    have hx : a ≤ b := le_max' _ _ ha
    have hl : ((rim n).card:ℝ)+a ≤ b+1 := by
      exact_mod_cast (show (rim n).card+a ≤ b+1 by omega)
    linarith
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero];positivity

theorem prob_lower {n k : ℕ} (hn : 0<n) (hk : |centered n k| ≤ 5*√(n:ℝ)) :
    1 ≤ 202000 * prob n k * √(n:ℝ) := by
  have he := card_eq_sum_card_fiberwise (f:=ds) (s:=rimSet n) (t:=rim n)
    (fun _ hx => (mem_filter.mp hx).2)
  have hu (j : ℕ) (hj : j ∈ rim n) :
      (((rimSet n).filter (fun x => ds x = j)).card:ℝ) ≤ bin n k := by
    apply le_trans _ (coefficient_order (hk.trans (mem_filter.mp hj).2.1))
    rw [bin_nat]
    exact_mod_cast card_le_card (show (rimSet n).filter (fun x => ds x=j) ⊆
      (range (10^n)).filter (fun x => ds x = j) from fun _ hx =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩)
  have hh := sum_le_card_nsmul _ _ _ hu
  rw [nsmul_eq_mul,← Nat.cast_sum,←he] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_right (rim_card n hn) (bin_nn _ _))
  rw [prob,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  linarith only [hb,rim_count n hn]

end
end A397051Transfer.Model
end

-- A397051/IntegerStep.lean
section
open Finset Real
namespace A397051Transfer.Model
noncomputable section
open scoped Classical

def bonus (d : ℕ) : ℝ := if d=0 then 9 else -1
def score : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, x => score n (x/10) + bonus (x%10)
def total (n : ℕ) (f : ℕ → ℝ) := ∑ x ∈ range (10^n), f (ds x)
def weighted (n : ℕ) (f : ℕ → ℝ) :=
  ∑ x ∈ range (10^n), score n x * f (ds x)

lemma score_append (n x d : ℕ) (hd : d<10) :
    score (n+1) (10*x+d) = score n x + bonus d := by
  rw [score,add_comm (10*x),Nat.add_mul_div_left _ _ (by decide : 0<10),
    Nat.div_eq_of_lt hd,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]

lemma score_sq (n : ℕ) : ∑ x ∈ range (10^n), score n x ^ 2 = 9*n*(10:ℝ)^n := by
  have h (a : ℝ) : ∑ d ∈ range 10, (a + bonus d)^2 = 10*a^2+90 := by
    norm_num [Finset.sum_range_succ,bonus];ring
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [pow_succ' (10:ℕ),split_digit]
    have he (x : ℕ) : ∑ d ∈ range 10, score (n+1) (10*x+d) ^ 2 = 10*score n x^2 + 90 :=
      (sum_congr rfl (fun d hd => congrArg (·^2)
        (score_append n x d (mem_range.mp hd)))).trans (h _)
    simp_rw [he]
    rw [sum_add_distrib,←mul_sum,ih,sum_const,nsmul_eq_mul,card_range,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_succ,pow_succ (10:ℝ)]
    ring

lemma total_step (n : ℕ) (f : ℕ → ℝ) :
    total (n+1) f = ∑ d ∈ range 10, total n (fun j => f (j+d)) := by
  unfold total
  rw [pow_succ' (10:ℕ),split_digit,sum_comm]
  exact sum_congr rfl fun d hd => sum_congr rfl fun x _ =>
    congrArg f (append_digit x d (mem_range.mp hd))

lemma weighted_step (n : ℕ) (f : ℕ → ℝ) :
    weighted (n+1) f =
    (∑ d ∈ range 10, weighted n (fun j => f (j+d))) + (10*total n f - total (n+1) f) := by
  have h (x d : ℕ) (hd : d∈range 10) :
      score (n+1) (10*x+d) * f (ds (10*x+d)) =
      score n x * f (ds x+d) + ((if d=0 then 10*f (ds x) else 0) - f (ds x+d)) := by
    rw [score_append _ _ _ (mem_range.mp hd),append_digit _ _ (mem_range.mp hd),bonus]
    by_cases he : d=0 <;> simp [he] <;> ring
  rw [total_step]
  unfold weighted total
  rw [pow_succ' (10:ℕ),split_digit,sum_comm (s:=range 10) (t:=range (10^n)),
    sum_comm (s:=range 10) (t:=range (10^n)),mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [sum_congr rfl (h x),sum_add_distrib,sum_sub_distrib]
  simp

theorem weighted_identity (n : ℕ) (f : ℕ → ℝ) :
    weighted (n+1) f = ((n:ℝ)+1) * (10*total n f-total (n+1) f) := by
  induction n generalizing f with
  | zero => rw [weighted_step];simp [weighted,score]
  | succ n ih =>
    rw [weighted_step]
    simp_rw [ih]
    rw [←mul_sum,sum_sub_distrib,←mul_sum,←total_step,←total_step,Nat.cast_succ]
    ring

def test (T : Set ℕ) (k : ℕ) : ℝ := if allowed T k then 1 else 0
def accepted (T : Set ℕ) (n : ℕ) := total n (test T)/(10:ℝ)^n

theorem adjacent (T : Set ℕ) (n : ℕ) :
    |accepted T (n+1)-accepted T n| * √((n:ℝ)+1) ≤ 3 := by
  have he : |weighted (n+1) (test T)| ≤ 3*√((n:ℝ)+1)*10^(n+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,weighted]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [score_sq,Nat.cast_succ]
    have hb : (∑ x ∈ range (10^(n+1)), test T (ds x)^2) ≤ (10:ℝ)^(n+1) := by
      have hs := sum_le_card_nsmul (range (10^(n+1))) (fun x => test T (ds x)^2)
        (1:ℝ) (by intro x _; unfold test; split <;> norm_num)
      simpa using hs
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  have h0 : (0:ℝ)<n+1 := by positivity
  have heq : weighted (n+1) (test T) =
      ((n:ℝ)+1) * (accepted T n - accepted T (n+1)) * 10^(n+1) := by
    rw [weighted_identity,accepted,accepted,pow_succ (10:ℝ)]
    field_simp
  rw [heq,abs_mul,abs_mul,abs_of_pos h0,abs_of_pos (by positivity : 0 < (10:ℝ)^(n+1)),
    abs_sub_comm] at he
  apply le_of_mul_le_mul_right _ (by positivity : 0<√((n:ℝ)+1)*(10:ℝ)^(n+1))
  rw [←mul_assoc,←mul_assoc, mul_assoc _ (√((n:ℝ)+1)) (√((n:ℝ)+1)),Real.mul_self_sqrt h0.le]
  linarith only [he]
end
end A397051Transfer.Model
end

-- A397051/PrimeLaw.lean
section
open Real Finset Filter Topology
namespace A397051Transfer.Model
open MoranCount.Free
noncomputable section
open scoped Classical

lemma ten_top : Tendsto (fun n : ℕ => (10:ℕ)^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

lemma decimal_factor (n : ℕ) :
    factor (10^n) = ((n:ℝ)*log 10)/(10:ℝ)^n := by
  rw [factor,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

lemma decimal_len (n : ℕ) : MoranCount.len (10^n) = n+1 := by
  rw [MoranCount.len,Nat.log_pow (by decide : 1<10)]

lemma decimal_size (n : ℕ) : 9*((10^n:ℕ)/9)+1 = 10^n := by
  have hh := Nat.div_add_mod (10^n) 9
  rw [Nat.pow_mod,show 10%9=1 by decide,one_pow,show 1%9=1 by decide] at hh
  exact hh

lemma decimal_reference {n k : ℕ} (hk : 0 < k) :
    (MoranCount.refCard (10^n) k:ℝ) = bin n k := by
  rw [bin_nat,MoranCount.refCard,MoranCount.refSize]
  set N := 9*((10^n:ℕ)/9)
  have he : N+1 = 10^n := decimal_size n
  conv_rhs => rw [←he]
  rw [card_filter,card_filter,Finset.sum_range_succ']
  have h0 : ds 0 ≠ k := by simp [ds,hk.ne]
  rw [if_neg h0,add_zero];rfl

lemma decimal_prime {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (counts (10^n) k:ℝ) = primeSlice n k := by
  unfold counts basket primeSlice
  congr 2
  ext p
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨⟨hr,hp,_⟩,he⟩
    have hy : p≠10^n := by rintro rfl;exact Nat.Prime.not_prime_pow hn hp
    exact ⟨by omega,hp,he⟩
  rintro ⟨hr,hp,he⟩
  exact ⟨⟨by omega,hp,by rw [←he];exact Nat.modEq_nine_digits_sum _⟩,he⟩

lemma relative_size :
    Tendsto (fun n : ℕ => ((10^n:ℕ):ℝ) / (((10^n:ℕ)/9:ℕ):ℝ)) atTop (𝓝 9) := by
  have ha : Tendsto (fun n : ℕ => ((10^n:ℕ)/9:ℕ)) atTop atTop := by
    exact tendsto_atTop.2 (fun a => (ten_top.eventually_ge_atTop (a*9)).mono
      (fun n h => (Nat.le_div_iff_mul_le (by decide : 0<9)).mpr h))
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp ha
  have hh := h.const_add 9
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [ha.eventually_ge_atTop 1] with n hn
  have hp : (0:ℝ)<((10^n:ℕ)/9:ℕ) := by exact_mod_cast hn
  change 9+1 / (((10^n:ℕ)/9:ℕ):ℝ) = _
  rw [eq_div_iff hp.ne',add_mul,div_mul_cancel₀ _ hp.ne']
  exact_mod_cast decimal_size n

def rate (n a : ℕ) := factor (10^n) * MoranCount.AP.counted 9 a (10^n) *
  (((10^n:ℕ):ℝ)/(((10^n:ℕ)/9:ℕ):ℝ))

lemma rate_limit {a : ℕ} (ha : a<9) (hc : a.Coprime 9) :
    Tendsto (fun n => rate n a) atTop (𝓝 (3/2)) := by
  have he : Nat.totient 9 = 6 :=
    Nat.totient_prime_pow Nat.prime_three (by decide : 0<2)
  have h := ((MoranCount.AP.count_limit (by decide : 0<9) hc ha).comp ten_top).mul relative_size
  rw [he] at h
  norm_num at h
  refine h.congr (fun n => ?_)
  unfold rate factor
  push_cast;rw [Real.log_pow];ring

lemma uniform_rate {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∀ k : ℕ, k.Coprime 9 → |rate n (k%9) - 3/2| ≤ ε := by
  have hs : ∀ᶠ n in atTop, ∀ i : Fin 9, i.val.Coprime 9 → |rate n i.val - 3/2| ≤ ε := by
    apply eventually_all.mpr
    intro i
    by_cases h : i.val.Coprime 9
    · filter_upwards [(Metric.tendsto_nhds.mp (rate_limit i.isLt h)) ε he] with n hn _
      simpa [Real.dist_eq] using hn.le
    exact Eventually.of_forall (fun _ h' => (h h').elim)
  filter_upwards [hs] with n hn
  intro k hk
  exact hn ⟨k%9,Nat.mod_lt _ (by decide)⟩ (by
    change (k%9).Coprime 9
    rw [Nat.coprime_iff_gcd_eq_one,←Nat.gcd_rec]
    exact hk.symm)

lemma rate_mul {n k : ℕ} (hk : 0 < k) :
    unitPay (10^n) k * (MoranCount.refCard (10^n) k:ℝ) = rate n (k%9) * prob n k := by
  rw [decimal_reference hk,unitPay,rate,prob]
  change factor (10^n) * (MoranCount.AP.counted 9 (k%9) (10^n):ℝ) / _ * _ = _
  rw [Nat.cast_pow,Nat.cast_ofNat]
  field_simp

end
end A397051Transfer.Model
end

-- A397051/FreeLaw.lean
section
open Real Finset Filter Topology
namespace A397051Transfer.Model
open MoranCount.Free
noncomputable section

lemma pay_error {C ε : ℝ} (hC : 0<C) (he : 0<ε) :
    ∀ᶠ n in atTop, C * MoranCount.l (10^n)^4 / MoranCount.u (10^n)^3 ≤ ε / u n^11 := by
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
    u_tendsto).const_mul (C*32^4)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const he,u_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop 1] with n hn hu hp
  have h0 : 0 < u n := by linarith
  have h1 : 1 ≤ u n := by linarith
  have h₂ : (u n)^4 ≤ MoranCount.u (10^n) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (MoranCount.u_pos _).le (by decide : 4≠0)).mp
    rw [←pow_mul,show 4*4=16 by decide,u_pow,MoranCount.Harmonic.u_four,decimal_len]
    exact_mod_cast Nat.le_succ n
  have hl : MoranCount.l (10^n) ≤ 32*log (u n) := by
    have hh : (n:ℝ)+1 ≤ u n^32 := by
      rw [show 32 = 16+16 by decide,pow_add,u_pow]
      have hk : 2 ≤ (n:ℝ) := hu.trans ((le_self_pow₀ h1
        (by decide : 16≠0)).trans (u_pow n).le)
      nlinarith
    rw [MoranCount.l,decimal_len,Nat.cast_succ]
    simpa only [log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) hh
  have hl' : 0 ≤ MoranCount.l (10^n) := Real.log_natCast_nonneg _
  have hx : 0 ≤ log (u n) := log_nonneg h1
  have hh := div_le_div₀ (show 0 ≤ C*(32*log (u n))^4 by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl' hl 4) hC.le)
    (show 0 < (u n^4)^3 by positivity) (pow_le_pow_left₀ (by positivity) h₂ 3)
  refine hh.trans ?_
  simp only [Function.comp_apply,one_mul,add_zero] at hn
  field_simp at hn ⊢
  linarith only [hn]

theorem close {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → k≤5*n → k.Coprime 9 →
      |factor (10^n) * primeSlice n k - 3/2*prob n k| ≤ ε / u n^11 + ε*prob n k := by
  obtain ⟨C,hc,h⟩ := slice_error
  filter_upwards [ten_top.eventually h,pay_error hc he,uniform_rate he,
    eventually_ge_atTop 2] with n h₁ h₂ h₃ hn
  intro k hk hkle h9
  have hd : k ∈ MoranCount.levels (10^n) :=
    mem_Icc.mpr ⟨hk,by rw [MoranCount.width,Nat.log_pow (by decide : 1<10)]; omega⟩
  have ht := (h₁ k hd).trans h₂
  rw [decimal_prime hn k,rate_mul hk] at ht
  refine (abs_sub_le _ (rate n (k%9)*prob n k) _).trans (add_le_add ht ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (prob_nn _ _)]
  exact mul_le_mul_of_nonneg_right (h₃ k h9) (prob_nn _ _)

theorem central_prime :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ k : ℕ, 0<k → k.Coprime 9 →
    |centered n k| ≤ 5 * √(n:ℝ) →
    c ≤ primeSlice n k / 10^n * (n * √(n:ℝ)) := by
  have hl := log_pos (show (1:ℝ) < 10 by norm_num)
  refine ⟨1/(404000*log 10),by positivity,?_⟩
  filter_upwards [close (by norm_num : (0:ℝ)<1/2), u_tendsto.eventually_ge_atTop 500000,
    eventually_ge_atTop 25] with n hn hu hp
  intro k hk hc hcen
  have hn' : (25:ℝ) ≤ n := by exact_mod_cast hp
  have hnp : 0<n := by omega
  have hle : 5*√(n:ℝ) ≤ n := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    nlinarith
  have hkn : k ≤ 5*n := by
    have hx := (abs_le.mp hcen).2
    unfold centered at hx
    exact_mod_cast (show (k:ℝ) ≤ 5*n by linarith)
  have ha := (abs_le.mp (hn k hk hkn hc)).1
  have hb := prob_lower hnp hcen
  have hu' : 1 ≤ u n := by linarith
  have hu0 : 0 < u n := by linarith
  have hh : 1/2/u n^11 * √(n:ℝ) ≤ 1/404000 := by
    rw [sqrt_u]
    field_simp
    linarith [le_self_pow₀ hu' (by decide : 3≠0)]
  have hx : 1/404000 ≤ factor (10^n)* primeSlice n k * √(n:ℝ) := by
    linarith only [hh,hb,mul_le_mul_of_nonneg_right ha (sqrt_nonneg (n:ℝ))]
  rw [decimal_factor] at hx
  rw [←div_div,div_le_iff₀ hl]
  refine hx.trans (le_of_eq ?_)
  ring
end
end A397051Transfer.Model
end

-- A397051/FullSieve.lean
section
open Real Finset Filter Topology OMA.S_oeis_a397051
namespace A397051Transfer.Model
noncomputable section
open scoped Classical
theorem length_average :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ k : ℕ in atTop, k.Coprime 9 →
      c * (1/(k:ℝ)) ≤ ∑ n ∈ range (k+1), primeSlice n k / 10^n := by
  obtain ⟨c,hc,hf⟩ := central_prime
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  refine ⟨c/5,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (9*N+45)] with k hk
  intro h9
  have hp : 0 < k := by omega
  have hkp : (0:ℝ)<k := by exact_mod_cast hp
  have hs : lengthWindow k ⊆ range (k+1) :=
    fun n hn => mem_range.mpr (Nat.lt_succ_of_le (window_spec (by omega) hn).2.1)
  have hx : ∀ n ∈ lengthWindow k,
      c ≤ primeSlice n k / 10^n * (k * √(k:ℝ)) := by
    intro n hn
    obtain ⟨hl,hr,hcen⟩ := window_spec (by omega) hn
    refine le_trans (hN n (by omega) k hp h9 hcen) ?_
    have hnn : 0 ≤ primeSlice n k := by unfold primeSlice; positivity
    gcongr
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f:=fun n => primeSlice n k / 10^n)
    (fun n _ _ => by unfold primeSlice; positivity))
  have hh := card_nsmul_le_sum _ _ _ hx
  rw [nsmul_eq_mul,←sum_mul] at hh
  have hg := (mul_le_mul_of_nonneg_right (window_size k) hc.le).trans hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < k * √(k:ℝ))
  refine le_trans (le_of_eq ?_) hg
  field_simp

theorem reciprocal_transfer :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ K : Finset ℕ, (∀ k ∈ K, N ≤ k ∧ k.Coprime 9) →
    c * recip K ≤ recip (K.biUnion slicePrimes) := by
  obtain ⟨c,hc,hf⟩ := length_average
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  refine ⟨c/2,by positivity,N,fun K hK => ?_⟩
  rw [recip,recip,sum_biUnion (slice_disjoint K),mul_sum]
  apply sum_le_sum
  intro k hk
  have he := (hN k (hK k hk).1 (hK k hk).2).trans (digit_recip_bound k)
  unfold recip at he
  linarith

theorem marked_recip_unbounded {T : Set ℕ} (hT : IsSieve T) (M : ℝ) :
    ∃ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p ∈ T) ∧ M < recip F := by
  obtain ⟨c,hc,N,hN⟩ := reciprocal_transfer
  by_contra! hb
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c:=M + (M/c + recip (range N)))
  · intro p
    simp only [Set.indicator,Pi.zero_apply]
    split <;> positivity
  intro V
  let U := V.filter Nat.Prime
  let A := U.filter fun p => p ∈ T
  let B := U.filter fun p => p ∉ T
  let K := B.filter fun p => N ≤ p
  let S := B.filter fun p => ¬N ≤ p
  have hA : recip A ≤ M :=
    hb A (fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have hS : recip S ≤ recip (range N) :=
    sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_range.mpr (not_le.mp (mem_filter.mp hp).2))
      (fun _ _ _ => by positivity)
  have hk : ∀ k ∈ K, N ≤ k ∧ allowed T k := by
    intro k hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    exact ⟨h₂,prime_omitted hT (mem_filter.mp h₃).2 h₄⟩
  have hK : recip K ≤ M/c := by
    rw [le_div_iff₀ hc,mul_comm]
    apply le_trans (hN K (fun k hx => ⟨(hk k hx).1,allowed_coprime hT (hk k hx).2⟩))
    apply hb
    intro p hp
    obtain ⟨k,hk',hp'⟩ := mem_biUnion.mp hp
    exact slice_selected hT (hk k hk').2 hp'
  have eU : recip A + recip B = recip U :=
    sum_filter_add_sum_filter_not U (fun p => p ∈ T) _
  have eB : recip K + recip S = recip B :=
    sum_filter_add_sum_filter_not B (fun p => N ≤ p) _
  have he : ∑ x ∈ V, ({p | Nat.Prime p}.indicator (fun n => 1 / (n:ℝ))) x = recip U := by
    unfold recip U
    rw [sum_filter]
    simp only [Set.indicator,Set.mem_ofPred_eq]
  rw [he,←eU,←eB]
  exact add_le_add hA (add_le_add hK hS)

theorem finite_obstruction {T : Set ℕ} (hT : IsSieve T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ, 0<Q ∧ ((unitsMod Q).card:ℝ)/Q < δ ∧
      ∀ x : ℕ, 10≤x → x∈T → ds x % Q ∈ unitsMod Q := by
  obtain ⟨F,hF,hM⟩ := marked_recip_unbounded hT (-log δ)
  let Q := ∏ p ∈ F, p
  have hp : ∀ p ∈ F, p.Prime := fun p hp => (hF p hp).1
  have hQ : 0<Q := Finset.prod_pos (fun p h => (hp p h).pos)
  refine ⟨Q,hQ,lt_of_le_of_lt (density_units hp) ?_,?_⟩
  · exact (Real.exp_lt_exp.mpr (show -recip F < log δ by linarith)).trans_eq
      (Real.exp_log hδ)
  intro x hx ht
  have ha := (sieve_iff hT hx).mp ht
  have he : (ds x).Coprime Q :=
    Nat.Coprime.prod_right (fun p h => ((hp p h).coprime_iff_not_dvd.mpr
      (ha.2 p (hF p h).2)).symm)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hQ),?_⟩
  rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
  exact he.symm

theorem integer_sieve {T : Set ℕ} (ht : IsSieve T) : CentralMass T := by
  apply Brun.mass_of_obstruction ht
  intro δ hδ
  obtain ⟨Q,hQ,hsmall,hcover⟩ := finite_obstruction ht hδ
  exact ⟨Q,unitsMod Q,hQ,filter_subset _ _,hsmall,hcover⟩

end
end A397051Transfer.Model
end

-- A397051/MassLimit.lean
section
open Filter Real Finset Topology OMA.S_oeis_a397051
namespace A397051Transfer.Model
noncomputable section
open scoped Classical

def good (T : Set ℕ) (n : ℕ) := (range (10^n)).filter (fun x => allowed T (ds x))

lemma accepted_eq (T : Set ℕ) (n : ℕ) : accepted T n = (good T n).card/(10:ℝ)^n := by
  rw [accepted,total,good,←sum_boole];rfl

lemma prob_sum (n : ℕ) (A : Finset ℕ) :
    ∑ k ∈ A, prob n k = (((range (10^n)).filter fun x => ds x ∈ A).card:ℝ)/(10:ℝ)^n := by
  let V := (range (10^n)).filter fun x => ds x ∈ A
  have he := card_eq_sum_card_fiberwise (s:=V) (t:=A) (f:=ds) (fun _ hx => (mem_filter.mp hx).2)
  simp only [prob,←sum_div]
  change _ = (V.card:ℝ)/_
  rw [he,Nat.cast_sum]
  refine congrArg (· / (10:ℝ)^n) (sum_congr rfl ?_)
  intro k hk
  have he : V.filter (fun x => ds x = k) = (range (10^n)).filter (fun x => ds x=k) := by
    ext x;simp only [V,mem_filter];grind
  rw [he,bin_nat]

lemma prob_band_le (T : Set ℕ) (n : ℕ) (w : ℝ) : ∑ k ∈ band T n w, prob n k ≤ accepted T n := by
  rw [prob_sum,accepted_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hr,h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hr,(mem_filter.mp h).2.1⟩

theorem accepted_lower {T : Set ℕ} (ht : IsSieve T) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ 202000 * accepted T n * u n^2 := by
  filter_upwards [integer_sieve ht,eventually_ge_atTop 1] with n hC hn
  let V := band T n (5*u n^8)
  have hm (k : ℕ) (hk : k∈V) : 1 ≤ 202000 * prob n k * √(n:ℝ) :=
    prob_lower hn (by rw [sqrt_u];exact (mem_filter.mp hk).2.2)
  have he := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,mul_one,←sum_mul,←mul_sum,sqrt_u] at he
  have hle : (∑ k ∈ V, prob n k) ≤ accepted T n := prob_band_le _ _ _
  have hu : 0 < u n := by unfold u; positivity
  apply le_of_mul_le_mul_right _ (show 0 < u n^6 by positivity)
  rw [one_mul,mul_assoc,←pow_add]
  exact (hC.trans he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (by norm_num)) (by positivity))

lemma accepted_pos {T : Set ℕ} (ht : IsSieve T) : ∀ᶠ n in atTop, 0 < accepted T n := by
  filter_upwards [accepted_lower ht] with n h
  exact pos_of_mul_pos_right (pos_of_mul_pos_left (zero_lt_one.trans_le h) (sq_nonneg _))
    (by norm_num)

theorem accepted_ratio {T : Set ℕ} (ht : IsSieve T) :
    Tendsto (fun n => accepted T (n+1)/accepted T n) atTop (𝓝 1) := by
  have hz : Tendsto (fun n : ℕ => (606000:ℝ)/u n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop u_tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [accepted_lower ht,accepted_pos ht,u_tendsto.eventually_ge_atTop 1]
    with n hl hp hu
  have h0 : 0 < u n := by linarith
  have hs : u n^3 ≤ √((n:ℝ)+1) := (pow_le_pow_right₀ hu (show 3≤8 by decide)).trans
    ((sqrt_u n).ge.trans (Real.sqrt_le_sqrt (by linarith)))
  have ha := (mul_le_mul_of_nonneg_left hs (abs_nonneg (accepted T (n+1) - accepted T n))).trans
    (adjacent T n)
  rw [Real.norm_eq_abs,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_div_iff₀ hp h0]
  apply le_of_mul_le_mul_right _ (show 0<u n^2 by positivity)
  linarith only [ha,hl]
end
end A397051Transfer.Model
end

-- A397051/LawTails.lean
section
open Filter Real Finset Topology OMA.S_oeis_a397051
namespace A397051Transfer.Model
open MoranCount.Free
noncomputable section
open scoped Classical

private lemma power_lower (n : ℕ) : (n:ℝ)^2 ≤ 10^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ (10:ℝ)]
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n; norm_num
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast h
    nlinarith

lemma costs {n : ℕ} (hv : 648 ≤ u n) (ht : 8 * u n^32 * exp (-(u n/4)) ≤ 1) :
    factor (10^n) * (10+2*10^n*exp (-(u n/4))) + 3/2*(2*exp (-(u n/4))) ≤ 1/u n^3 := by
  have hu : 1 ≤ u n := by linarith
  have h0 : 0 < u n := by linarith
  have hn : (1:ℝ) ≤ n := by rw [←u_pow];exact one_le_pow₀ hu
  have hp : (0:ℝ)<n := by linarith
  have hl : log 10 ≤ 10 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have ha : factor (10^n) * 10 * n ≤ 100 := by
    rw [decimal_factor,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [power_lower n,mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))]
  have hb : (n:ℝ)^2 * exp (-(u n/4)) ≤ 1 := by
    rw [show (n:ℝ)^2 = u n^32 by rw [←u_pow n,←pow_mul]]
    linarith only [ht]
  have hc : (n:ℝ) * exp (-(u n/4)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hn (by decide : 2≠0)) (exp_pos _).le).trans hb
  have hd : factor (10^n) * (2*10^n*exp (-(u n/4))) * n ≤ 20 := by
    rw [decimal_factor]
    have he : (n:ℝ) * log 10 / 10^n * (2*10^n*exp (-(u n/4))) * n =
        2*log 10 * ((n:ℝ)^2*exp (-(u n/4))) := by field_simp
    rw [he]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤2))
      hb (by positivity) (by positivity)).trans (by norm_num)
  apply le_of_mul_le_mul_right _ hp
  have he : 1/u n^3*n = u n^13 := by
    conv_lhs => rhs;rw [←u_pow n]
    field_simp
  rw [he]
  linarith only [ha,hd,hc,hv,le_self_pow₀ hu (by decide : 13≠0)]

lemma tail_control {T : Set ℕ} (ht : IsSieve T) {n : ℕ} (hv : 648 ≤ u n) :
    let A := band T n (u n^9)
    |P T n - ∑ k ∈ A, primeSlice n k| ≤ 10 + 2*10^n*exp (-(u n/4)) ∧
    |accepted T n - ∑ k ∈ A, prob n k| ≤ 2*exp (-(u n/4)) := by
  intro A
  have hu : 1 ≤ u n := by linarith
  have h0 : 0 < u n := by linarith
  have hw : u n^9 ≤ n := (pow_le_pow_right₀ hu (show 9 ≤ 16 by decide)).trans_eq (u_pow n)
  have h₈ : 9 ≤ u n ^ 8 := (by linarith : (9:ℝ) ≤ u n).trans (le_self_pow₀ hu (by decide))
  have h₀ : 0 ≤ 1/u n^8 := by positivity
  have h₁ : 9 * (1/u n^8) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)];linarith
  have he : exp ((n:ℝ)*(81*(1/u n^8)^2)-1/u n^8*u n^9) ≤ exp (-(u n/4)) := by
    apply Real.exp_le_exp.mpr
    rw [←u_pow n]
    field_simp
    linarith
  constructor
  · have h := band_error (m:=n) ht hw (fun k hk => hk.le) h₀ h₁
    exact h.trans (by gcongr)
  let V := (good T n).filter fun x => ds x ∉ A
  have hs : V ⊆ range (10^n) := fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have hh : ((V.card:ℝ)) ≤ 2*10^n*exp (-(u n/4)) := by
    refine le_trans (tail_bound n V (w:=u n^9) h₀ h₁ hs ?_) (by gcongr)
    intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact le_of_not_ge (fun hle => h' ((mem_band hw).mpr ⟨(mem_filter.mp h).2,hle⟩))
  have hsub : ((good T n).filter (fun x => ds x ∈ A)) =
      ((range (10^n)).filter (fun x => ds x ∈ A)) := by
    ext x
    simp only [good,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).2.1⟩,h.2⟩⟩
  have hcard : (((range (10^n)).filter (fun x => ds x ∈ A)).card:ℝ)+(V.card:ℝ) =
      (good T n).card := by
    rw [←hsub]
    exact_mod_cast (card_filter_add_card_filter_not (s:=good T n) (fun x => ds x ∈ A))
  rw [accepted_eq,prob_sum,←hcard,←sub_div,add_sub_cancel_left,
    abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith only [hh]
end
end A397051Transfer.Model
end

-- A397051/Ratio.lean
section
open Real Finset Filter Topology OMA.S_oeis_a397051
namespace A397051Transfer.Model
open MoranCount.Free
noncomputable section
open scoped Classical

lemma cumulative_error {T : Set ℕ} (ht : IsSieve T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, |factor (10^n) * P T n - 3/2 * accepted T n| ≤
      3*ε/u n^2 + ε*accepted T n := by
  filter_upwards [close he,exp_tail_small,u_tendsto.eventually_ge_atTop 648,
    u_tendsto.eventually_ge_atTop (1/ε)] with n h₁ h₂ hv hε
  let A := band T n (u n^9)
  have hu : 1 ≤ u n := by linarith
  have hp : 0 < u n := by linarith
  have hw : (A.card:ℝ) ≤ 2*u n^9 :=
    (band_card T n (by positivity : 0 ≤ u n^9)).trans (by linarith [one_le_pow₀ hu (n:=9)])
  have hb (k : ℕ) (hk : k ∈ A) :
      |factor (10^n) * primeSlice n k - 3/2 * prob n k| ≤ ε/u n^11 + ε*prob n k := by
    obtain ⟨h,ha,_⟩ := mem_filter.mp hk
    exact h₁ k ha.1 (Nat.le_of_lt_succ (mem_range.mp h)) (allowed_coprime ht ha)
  have ha : |factor (10^n) * (∑ k ∈ A, primeSlice n k) -
      3/2 * ∑ k ∈ A, prob n k| ≤ 2*ε/u n^2 + ε*accepted T n := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (prob_band_le _ _ _) he.le)
    exact (mul_le_mul_of_nonneg_right hw (by positivity : 0≤ε/u n^11)).trans (le_of_eq
      (by field_simp))
  obtain ⟨hp',hr⟩ := tail_control ht hv
  have hu' : 1/u n^3 ≤ ε/u n^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ he] at hε
    linarith only [mul_le_mul_of_nonneg_right hε (sq_nonneg (u n))]
  have g₁ := mul_le_mul_of_nonneg_left hp' (factor_nn (10^n))
  have g₂ := mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤3/2 by norm_num)
  rw [←abs_of_nonneg (factor_nn (10^n)),←abs_mul,abs_of_nonneg (factor_nn (10^n)),mul_sub] at g₁
  rw [←abs_of_nonneg (show (0:ℝ)≤3/2 by norm_num),←abs_mul,
    abs_of_nonneg (show (0:ℝ)≤3/2 by norm_num),mul_sub (3/2:ℝ)] at g₂
  unfold A at ha
  have pay := (costs hv h₂).trans hu'
  rw [mul_div_assoc 2 ε (u n^2)] at ha
  rw [mul_div_assoc 3 ε (u n^2)]
  exact abs_le.mpr ⟨by linarith only [abs_le.mp g₁,abs_le.mp g₂,abs_le.mp ha,pay],
    by linarith only [abs_le.mp g₁,abs_le.mp g₂,abs_le.mp ha,pay]⟩

def normalizedCount (T : Set ℕ) (n : ℕ) := factor (10^n) * P T n / accepted T n

theorem prime_reference_limit {T : Set ℕ} (ht : IsSieve T) :
    Tendsto (normalizedCount T) atTop (𝓝 (3/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [cumulative_error ht (show 0<ε/1000000 by positivity),
    accepted_pos ht,accepted_lower ht,u_tendsto.eventually_ge_atTop 1]
    with n hh hp hl hu
  have hu' : 0 < u n := by linarith
  rw [Real.dist_eq,normalizedCount,div_sub' hp.ne',mul_comm (accepted T n) (3/2),abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  refine hh.trans_lt ?_
  have hs : 3*(ε/1000000)/u n^2 ≤ (606000*ε/1000000)*accepted T n := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl he.le]
  linarith only [hs,mul_pos he hp]

theorem factor_ratio : Tendsto (fun n : ℕ => factor (10^n) / factor (10^(n+1)))
    atTop (𝓝 10) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub 1).const_mul 10
  norm_num at h
  apply h.congr'
  filter_upwards with n
  rw [decimal_factor,decimal_factor,Nat.cast_succ,pow_succ (10:ℝ)]
  have hl := log_pos (show (1:ℝ)<10 by norm_num)
  field_simp
  ring

theorem positive_count {T : Set ℕ} (ht : IsSieve T) : ∀ᶠ n in atTop, 0 < P T n := by
  filter_upwards [(prime_reference_limit ht).eventually_const_lt (by norm_num : (0:ℝ)<3/2),
    accepted_pos ht] with n h hp
  have h' := (lt_div_iff₀ hp).mp h
  rw [zero_mul] at h'
  exact pos_of_mul_pos_right h' (factor_nn _)

theorem cumulative_limit {T : Set ℕ} (ht : IsSieve T) :
    Tendsto (fun n => P T (n+1) / P T n) atTop (𝓝 10) := by
  have h := prime_reference_limit ht
  have hg := (((h.comp (tendsto_add_atTop_nat 1)).div h (by norm_num)).mul
    (accepted_ratio ht)).mul factor_ratio
  norm_num at hg
  apply hg.congr'
  filter_upwards [accepted_pos ht,(tendsto_add_atTop_nat 1).eventually (accepted_pos ht),
    eventually_ge_atTop 1,positive_count ht] with n hn hn' hi hc
  have hl := log_pos (show (1:ℝ)<10 by norm_num)
  have h₁ : 0 < factor (10^n) := by rw [decimal_factor]; positivity
  have h₂ : 0 < factor (10^(n+1)) := by rw [decimal_factor]; positivity
  change normalizedCount T (n+1) / normalizedCount T n * (accepted T (n+1)/accepted T n) *
    (factor (10^n)/factor (10^(n+1))) = P T (n+1) / P T n
  unfold normalizedCount
  field_simp
end
end A397051Transfer.Model

theorem A397051Transfer.solution : (type_of% @OMA.S_oeis_a397051.main) :=
  A397051Transfer.from_cumulative (fun _ h =>
    ⟨A397051Transfer.Model.positive_count h,A397051Transfer.Model.cumulative_limit h⟩)
end

theorem OMA.solution : type_of% @OMA.S_oeis_a397051.main :=
  A397051Transfer.solution
