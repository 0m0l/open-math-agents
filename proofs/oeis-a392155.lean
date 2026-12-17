import OMAStatements.S_oeis_a392155

/-!
# OEIS A392155 and domination by prime-sum options

Credit: @Cameron-Lyons. Statement contributed by @max-otc.
Source: https://oeis.org/A392155

The main theorem below is PrimeGreedy.Route.exhaust. A sequence of distinct
positive integers may start anywhere. Suppose its next term never exceeds an
unused positive integer whose sum with the current term is prime. Then it
visits every positive integer. This formulation works with arbitrary additional
legal moves. For A392155 every two-term prime sum gives a legal move.

* Ordinary PNT and an upper-bound sieve give a window estimate and a second
  moment bound for the logarithmically weighted prime correlations.
* Counting prime edges twice gives positive lower density of the visited set.
  If even one value is missed, two prime reflections give positive lower
  density of the missed set in each fixed residue class.
* On scales of near-minimal visit density, many prime reflections agree
  closely. Their short differences are numerous by the same second moment.
* A packing argument gives small discrepancy along all short multiples of
  some bounded modulus, contradicting the two density bounds.

For background on the related two-term-only Watts sequence, see the work
of van Doorn and of Bennet Luis Koch (doi:10.5281/zenodo.25009749). The
skipped-neighbor observation also appears in the A128280 project notes.
This argument uses neither alternating parity nor a prime-pair asymptotic.

Attributions for the number-theoretic inputs and list lemmas appear inline.
-/

-- The prime number theorem, from Pavel Pleskov's project proof at
-- https://github.com/lefttosolve2/open-math-agents/blob/0fefed23acfc7b0f21497a95e2ef02b5882275d5/proofs/Erdos12.erdos_12.variants.example.lean
-- Only the ordinary prime number theorem is needed below.
/-
The proof of θ(x) ~ x (and of the weak prime number theorem it rests on, via the Wiener-Ikehara
tauberian theorem) is ported from the PrimeNumberTheoremAnd project,
  https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit 55270df807,
by Alex Kontorovich, Terence Tao and the project's contributors, used under the Apache License 2.0.
Files used, in this order (each in its own section below):
  PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
  PrimeNumberTheoremAnd/Sobolev.lean
  PrimeNumberTheoremAnd/Fourier.lean
  PrimeNumberTheoremAnd/SmoothExistence.lean
  PrimeNumberTheoremAnd/Wiener.lean (up to and including theorem WeakPNT)
  PrimeNumberTheoremAnd/Consequences.lean (only add_isLittleO'', WeakPNT', WeakPNT'',
    isLittleO_sqrt_mul_log and chebyshev_asymptotic)
Modifications: imports merged into the single import above; blueprint annotations and all
attributes (blueprint, ext, continuity, fun_prop, gcongr, norm_cast) and option settings removed,
with the call sites that relied on them adjusted (an explicit CS.ext lemma, explicit continuity
facts handed to fun_prop, an explicit monotonicity step in place of gcongr); the proofs of
second_fourier and limiting_cor_aux were rewritten so that they compile without the
backward.isDefEq.respectTransparency option; four unproved and unused lemmas of Wiener.lean
(prelim_decay_2, prelim_decay_3, decay_alt and the definition AbsolutelyContinuous) were deleted.
-/

-- Ported from PrimeNumberTheoremAnd: Mathlib/Algebra/Notation/Support.lean, Mathlib/Analysis/Asymptotics/Asymptotics.lean, Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function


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


open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNTX_Base

-- Ported from PrimeNumberTheoremAnd: Sobolev.lean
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

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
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

  -- Proof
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

-- Ported from PrimeNumberTheoremAnd: Fourier.lean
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

end PNTX_Fourier

-- Ported from PrimeNumberTheoremAnd: SmoothExistence.lean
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



lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith

end PNTX_Smooth

-- Ported from PrimeNumberTheoremAnd: Wiener.lean (up to and including theorem WeakPNT)
section PNTX_Wiener

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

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
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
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

-- Here compact support is used but perhaps it is not necessary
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

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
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

/-- Should this be a gcongr lemma? -/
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

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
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

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  -- Conclude the proof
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





-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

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

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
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

  -- Bound from below by a smooth function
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

  -- Combine the two bounds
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

-- TODO with `Ico`



/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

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



-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)

theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_setOf_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end PNTX_Wiener

-- Ported from PrimeNumberTheoremAnd: Consequences.lean (selected lemmas up to chebyshev_asymptotic), followed by the new proof of H1
section PNTX_Conseq

section PNTConseq
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact sub_isLittleO huv hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_setOf_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

/-- `√x · log x = o(x)` as `x → ∞`. -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end PNTConseq
end PNTX_Conseq

-- The second moment of the totient ratio is from Jiho Lee's project file
-- https://github.com/lefttosolve2/open-math-agents/blob/c969aa95e60bbd278748e952d170471199d08b46/proofs/Erdos912.erdos_912.R1.H1.lean
-- See that file for the credits to Daniel Larsen, Jake Mallen and Arend Mellendijk.
-- The two-dimensional sieve is adapted from mattdorman's project file
-- https://github.com/lefttosolve2/open-math-agents/blob/d9bb9127c59c7bb12607ca212c522cc2016bc929/proofs/Erdos387.erdos_387.R1.H1.lean
-- Here we retain the totient factor in the upper bound in order to sum its square.
namespace GreedySieve

open Finset Real Nat ArithmeticFunction BoundingSieve
open scoped Classical BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
lemma sum_two_div_sq_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 2 M, 2 / (((n:ℝ) - 1) ^ 2) ≤ 4 - 4 / (M:ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega)]
    norm_num
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 1)]
    have hM' : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
    have hM0 : (0:ℝ) < (M:ℝ) := by linarith
    have hM1 : (0:ℝ) < (M:ℝ) + 1 := by linarith
    have key : 2 / ((M:ℝ)) ^ 2 ≤ 4 / (M:ℝ) - 4 / ((M:ℝ) + 1) := by
      rw [div_sub_div _ _ hM0.ne' hM1.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((M:ℝ) - 1)]
    push_cast
    have e1 : (M:ℝ) + 1 - 1 = (M:ℝ) := by ring
    rw [e1]
    linarith [ih]
/-- The weight `(2p-1)/(p-1)²`, so that `(p/(p-1))² = 1 + totientWeight p`. -/
noncomputable def totientWeight (p : ℕ) : ℝ := (2 * (p:ℝ) - 1) / ((p:ℝ) - 1) ^ 2

lemma totientWeight_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ totientWeight p := by
  have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  unfold totientWeight
  apply div_nonneg
  · linarith
  · positivity

/-- Expansion of a product of `1 + g p` as a sum over subsets. -/
lemma prod_one_add_expand (P : Finset ℕ) (g : ℕ → ℝ) :
    ∏ p ∈ P, (1 + g p) = ∑ S ∈ P.powerset, ∏ p ∈ S, g p := by
  classical
  calc ∏ p ∈ P, (1 + g p)
      = ∏ p ∈ P, (g p + 1) := Finset.prod_congr rfl fun p _ => add_comm 1 (g p)
    _ = ∑ S ∈ P.powerset, (∏ p ∈ S, g p) * ∏ p ∈ P \ S, 1 := Finset.prod_add _ _ _
    _ = ∑ S ∈ P.powerset, ∏ p ∈ S, g p := by simp

/-- `(h/φ(h))² = ∏_{p ∣ h} (1 + (2p-1)/(p-1)²)`. -/
lemma totient_ratio_sq_eq_prod {h : ℕ} (hh : 1 ≤ h) :
    ((h:ℝ) / (Nat.totient h)) ^ 2 = ∏ p ∈ h.primeFactors, (1 + totientWeight p) := by
  have hφpos : 0 < Nat.totient h := Nat.totient_pos.mpr (by omega)
  have hφ : (0:ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast hφpos
  have hfac : ∀ p ∈ h.primeFactors, (2:ℝ) ≤ (p:ℝ) := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hprodpos : (0:ℝ) < ∏ p ∈ h.primeFactors, ((p:ℝ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := hfac p hp
    linarith
  have hkeyR : (Nat.totient h : ℝ) * ∏ p ∈ h.primeFactors, (p:ℝ)
      = (h:ℝ) * ∏ p ∈ h.primeFactors, ((p:ℝ) - 1) := by
    have hcast : ∏ p ∈ h.primeFactors, ((p:ℝ) - 1)
        = ((∏ p ∈ h.primeFactors, (p - 1) : ℕ) : ℝ) := by
      push_cast
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_pred (Nat.prime_of_mem_primeFactors hp).pos]
    have hcast2 : ∏ p ∈ h.primeFactors, (p:ℝ) = ((∏ p ∈ h.primeFactors, p : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, hcast2]
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) (Nat.totient_mul_prod_primeFactors h)
  have hratio : (h:ℝ) / (Nat.totient h : ℝ)
      = ∏ p ∈ h.primeFactors, ((p:ℝ) / ((p:ℝ) - 1)) := by
    rw [Finset.prod_div_distrib]
    rw [div_eq_div_iff hφ.ne' hprodpos.ne']
    linear_combination -hkeyR
  rw [hratio, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 := hfac p hp
  have hne : (p:ℝ) - 1 ≠ 0 := by linarith
  unfold totientWeight
  field_simp
  ring

/-- Swap the sum over `h` and over subsets of prime factors of `h`. -/
lemma totient_powerset_swap (N : ℕ) (g : Finset ℕ → ℝ) :
    ∑ h ∈ Finset.Icc 1 N, ∑ S ∈ h.primeFactors.powerset, g S
      = ∑ S ∈ ((Finset.Icc 1 N).filter Nat.Prime).powerset,
          ∑ _h ∈ (Finset.Icc 1 N).filter (fun h => (∏ p ∈ S, p) ∣ h), g S := by
  classical
  apply Finset.sum_comm'
  intro h S
  simp only [Finset.mem_Icc, Finset.mem_powerset, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, hS⟩
    refine ⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩
    · exact (Finset.prod_dvd_prod_of_subset S h.primeFactors (fun p => p) hS).trans
        (Nat.prod_primeFactors_dvd h)
    · intro p hp
      have hp' := hS hp
      rw [Nat.mem_primeFactors] at hp'
      obtain ⟨hpp, hpd, -⟩ := hp'
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpp.one_lt.le, (Nat.le_of_dvd (by omega) hpd).trans h2⟩, hpp⟩
  · rintro ⟨⟨⟨h1, h2⟩, hdvd⟩, hS⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    intro p hp
    have hpP := hS hp
    rw [Finset.mem_filter] at hpP
    rw [Nat.mem_primeFactors]
    exact ⟨hpP.2, dvd_trans (Finset.dvd_prod_of_mem (fun p => p) hp) hdvd, by omega⟩

lemma exp_four_le_55 : Real.exp 4 ≤ 55 := by
  have h1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [Real.exp_one_pow]
    norm_num
  rw [h4]
  calc Real.exp 1 ^ 4 ≤ (2.7182818286:ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
    _ ≤ 55 := by norm_num

theorem sum_totient_ratio_sq_le (N : ℕ) :
    ∑ h ∈ Finset.Icc 1 N, ((h:ℝ) / (Nat.totient h))^2 ≤ 200 * N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  set P := (Finset.Icc 1 N).filter Nat.Prime with hPdef
  have hPprime : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hSprime : ∀ S ∈ P.powerset, ∀ p ∈ S, Nat.Prime p := fun S hS p hp =>
    hPprime p (Finset.mem_powerset.mp hS hp)
  have hwtS : ∀ S ∈ P.powerset, 0 ≤ ∏ p ∈ S, totientWeight p := fun S hS =>
    Finset.prod_nonneg fun p hp => totientWeight_nonneg (hSprime S hS p hp).two_le
  -- the exponent bound
  have hexp4 : ∑ p ∈ P, totientWeight p / (p:ℝ) ≤ 4 := by
    have hstep : ∀ p ∈ P, totientWeight p / (p:ℝ) ≤ 2 / (((p:ℝ) - 1) ^ 2) := by
      intro p hp
      have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (hPprime p hp).two_le
      have hp1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
      have hp0 : (0:ℝ) < (p:ℝ) := by linarith
      unfold totientWeight
      rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos hp1 2) hp0) (pow_pos hp1 2)]
      nlinarith [sq_nonneg ((p:ℝ) - 1)]
    calc ∑ p ∈ P, totientWeight p / (p:ℝ)
        ≤ ∑ p ∈ P, 2 / (((p:ℝ) - 1) ^ 2) := Finset.sum_le_sum hstep
      _ ≤ ∑ n ∈ Finset.Icc 2 N, 2 / (((n:ℝ) - 1) ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Finset.mem_Icc]
            exact ⟨(hPprime p hp).two_le, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
          · intro n _ _
            positivity
      _ ≤ 4 - 4 / (N:ℝ) := sum_two_div_sq_le N hN
      _ ≤ 4 := by
          have : (0:ℝ) ≤ 4 / (N:ℝ) := by positivity
          linarith
  -- rewrite the summand and swap
  have hstep1 : ∑ h ∈ Finset.Icc 1 N, ((h:ℝ) / (Nat.totient h)) ^ 2
      = ∑ S ∈ P.powerset, ∑ h ∈ (Finset.Icc 1 N).filter (fun h => (∏ p ∈ S, p) ∣ h),
          ∏ p ∈ S, totientWeight p := by
    rw [← totient_powerset_swap N (fun S => ∏ p ∈ S, totientWeight p)]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [totient_ratio_sq_eq_prod (Finset.mem_Icc.mp hh).1, prod_one_add_expand]
  -- count multiples of ∏ S
  have hcount : ∀ S ∈ P.powerset,
      ∑ h ∈ (Finset.Icc 1 N).filter (fun h => (∏ p ∈ S, p) ∣ h), ∏ p ∈ S, totientWeight p
        = ((N / ∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, totientWeight p := by
    intro S _
    rw [Finset.sum_const]
    rw [show Finset.Icc 1 N = Finset.Ioc 0 N from rfl, Nat.Ioc_filter_dvd_card_eq_div]
    rw [nsmul_eq_mul]
  rw [hstep1, Finset.sum_congr rfl hcount]
  calc ∑ S ∈ P.powerset, ((N / ∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, totientWeight p
      ≤ ∑ S ∈ P.powerset, (N:ℝ) * ∏ p ∈ S, (totientWeight p / (p:ℝ)) := by
        apply Finset.sum_le_sum
        intro S hS
        have h1 : ((N / ∏ p ∈ S, p : ℕ) : ℝ) ≤ (N:ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) :=
          Nat.cast_div_le
        calc ((N / ∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, totientWeight p
            ≤ (N:ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, totientWeight p :=
              mul_le_mul_of_nonneg_right h1 (hwtS S hS)
          _ = (N:ℝ) * ∏ p ∈ S, (totientWeight p / (p:ℝ)) := by
              rw [Nat.cast_prod, Finset.prod_div_distrib]
              ring
    _ = (N:ℝ) * ∑ S ∈ P.powerset, ∏ p ∈ S, (totientWeight p / (p:ℝ)) := by
        rw [Finset.mul_sum]
    _ = (N:ℝ) * ∏ p ∈ P, (1 + totientWeight p / (p:ℝ)) := by
        rw [prod_one_add_expand]
    _ ≤ (N:ℝ) * ∏ p ∈ P, Real.exp (totientWeight p / (p:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hN0
        apply Finset.prod_le_prod
        · intro p hp
          have hw := totientWeight_nonneg (hPprime p hp).two_le
          have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast (hPprime p hp).pos
          positivity
        · intro p hp
          have := Real.add_one_le_exp (totientWeight p / (p:ℝ))
          linarith
    _ = (N:ℝ) * Real.exp (∑ p ∈ P, totientWeight p / (p:ℝ)) := by
        rw [Real.exp_sum]
    _ ≤ (N:ℝ) * Real.exp 4 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp4) hN0
    _ ≤ 200 * (N:ℝ) := by
        nlinarith [exp_four_le_55, hN0, Real.exp_pos (4:ℝ)]

lemma prod_ratio {h : ℕ} (hh : 1 ≤ h) :
    ∏ p ∈ h.primeFactors, ((p:ℝ) / ((p:ℝ) - 1)) = (h:ℝ) / (Nat.totient h : ℝ) := by
  have hφpos : 0 < Nat.totient h := Nat.totient_pos.mpr (by omega)
  have hφ : (0:ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast hφpos
  have hfac : ∀ p ∈ h.primeFactors, (2:ℝ) ≤ (p:ℝ) := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hprodpos : (0:ℝ) < ∏ p ∈ h.primeFactors, ((p:ℝ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := hfac p hp
    linarith
  have hkeyR : (Nat.totient h : ℝ) * ∏ p ∈ h.primeFactors, (p:ℝ)
      = (h:ℝ) * ∏ p ∈ h.primeFactors, ((p:ℝ) - 1) := by
    have hcast : ∏ p ∈ h.primeFactors, ((p:ℝ) - 1)
        = ((∏ p ∈ h.primeFactors, (p - 1) : ℕ) : ℝ) := by
      push_cast
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_pred (Nat.prime_of_mem_primeFactors hp).pos]
    have hcast2 : ∏ p ∈ h.primeFactors, (p:ℝ) = ((∏ p ∈ h.primeFactors, p : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, hcast2]
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) (Nat.totient_mul_prod_primeFactors h)
  have hratio : (h:ℝ) / (Nat.totient h : ℝ)
      = ∏ p ∈ h.primeFactors, ((p:ℝ) / ((p:ℝ) - 1)) := by
    rw [Finset.prod_div_distrib]
    rw [div_eq_div_iff hφ.ne' hprodpos.ne']
    linear_combination -hkeyR
  exact hratio.symm

lemma telescoping_odd_prime_prod {m : ℕ} (hm : 1 ≤ m) :
    ∏ p ∈ m.primeFactors.filter (2 < ·), (p : ℝ) / ((p : ℝ) - 1) ≤
      (1 + (m:ℝ) / Nat.totient m) := by
  have H (p : ℕ) (hp : p ∈ m.primeFactors) : 1 ≤ (p:ℝ) / ((p : ℝ) - 1) := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hu := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset (2 < ·) m.primeFactors)
    (f := fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))
    (fun p hp => le_trans zero_le_one (H p (mem_filter.mp hp).1)) (fun p hp _ => H p hp)
  rw [prod_ratio hm] at hu
  linarith


/- ### Section 1: Elementary harmonic, Mertens, and smooth-number bounds -/

/-- Harmonic sum lower bound: `log (N + 1) ≤ ∑_{k=1}^N 1/k`. -/
lemma log_succ_le_harmonic (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hm2.ne' hm1.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
      have hval : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1.ne']; ring
      linarith
    linarith

/-- Harmonic sum upper bound: `∑_{k=1}^M 1/k ≤ 1 + log M` for `M ≥ 1`. -/
lemma harmonic_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
        rw [Real.log_div hmpos.ne' hm1pos.ne'] at hlog
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1pos.ne']; ring
        linarith
      linarith [ih hm]

/-- Divisor sum upper bound: `∑_{m=1}^M τ(m) ≤ M * (1 + log M)` for `M ≥ 1`. -/
lemma sum_tau_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Icc 1 M, (m.divisors.card : ℝ) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hswap : ∑ m ∈ Icc 1 M, (m.divisors.card : ℝ) =
      ∑ d ∈ Icc 1 M, (((Icc 1 M).filter fun m => d ∣ m).card : ℝ) := by
    have hnat : ∑ m ∈ Icc 1 M, m.divisors.card =
        ∑ d ∈ Icc 1 M, ((Icc 1 M).filter fun m => d ∣ m).card := by
      simp_rw [Finset.card_eq_sum_ones]
      calc ∑ m ∈ Icc 1 M, ∑ _d ∈ m.divisors, 1
          = ∑ m ∈ Icc 1 M, ∑ d ∈ Icc 1 M, if d ∣ m then 1 else 0 := by
            refine sum_congr rfl fun m hm => ?_
            rw [← Finset.sum_filter]
            refine sum_congr ?_ fun _ _ => rfl
            ext d
            simp only [Nat.mem_divisors, mem_filter, mem_Icc]
            have hm1 := (mem_Icc.mp hm).1; have hm2 := (mem_Icc.mp hm).2
            exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
              (Nat.le_of_dvd (by omega) hd).trans hm2⟩, hd⟩, fun ⟨_, hd⟩ => ⟨hd, by omega⟩⟩
        _ = ∑ d ∈ Icc 1 M, ∑ m ∈ Icc 1 M, if d ∣ m then 1 else 0 := Finset.sum_comm
        _ = ∑ d ∈ Icc 1 M, ∑ _m ∈ (Icc 1 M).filter (fun m => d ∣ m), 1 := by
            refine sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
    exact_mod_cast hnat
  rw [hswap]
  have hmult : ∀ d ∈ Icc 1 M, (((Icc 1 M).filter fun m => d ∣ m).card : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 := (mem_Icc.mp hd).1
    have hcard : ((Icc 1 M).filter fun m => d ∣ m).card ≤ M / d := by
      have hsub : ((Icc 1 M).filter fun m => d ∣ m) ⊆ (Icc 1 (M / d)).image (d * ·) := by
        intro m hm
        obtain ⟨hmI, hdm⟩ := mem_filter.mp hm
        obtain ⟨hm1, hm2⟩ := mem_Icc.mp hmI
        obtain ⟨q, rfl⟩ := hdm
        refine mem_image.mpr ⟨q, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h0; have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hm1; omega
        · exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith)
      exact (card_le_card hsub).trans (card_image_le.trans (by rw [Nat.card_Icc]; exact (Nat.add_sub_cancel (M / d) 1).le))
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [le_div_iff₀ hdpos]
    exact_mod_cast (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self M d)
  calc ∑ d ∈ Icc 1 M, (((Icc 1 M).filter fun m => d ∣ m).card : ℝ)
      ≤ ∑ d ∈ Icc 1 M, (M : ℝ) / (d : ℝ) := sum_le_sum hmult
    _ = (M : ℝ) * ∑ d ∈ Icc 1 M, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun d _ => by ring
    _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hM) (by positivity)

/-- Subadditivity of nonnegative sums over finite `biUnion`. -/
lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    linarith [sum_nonneg (s := t a ∩ s.biUnion t) fun x _ => hf x]

/-- Finite Euler-product upper bound: for any finite set of primes `S`, any `σ > 0`, and any `X ≥ 1`,
    the sum of `(m : ℝ)^(-σ)` over `m ∈ Icc 1 X` whose prime factors all lie in `S` is bounded by
    `∏ p ∈ S, (1 - (p : ℝ)^(-σ))⁻¹`. -/
lemma sum_smooth_rpow_le_euler (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {σ : ℝ} (hσ : 0 < σ) (X : ℕ) :
    ∑ m ∈ (Icc 1 X).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∈ S), (m : ℝ) ^ (-σ) ≤
      ∏ p ∈ S, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    have hsub : (Icc 1 X).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro m hm
      obtain ⟨hmI, hmp⟩ := mem_filter.mp hm
      have hm1 := (mem_Icc.mp hmI).1
      rw [mem_singleton]
      by_contra hne
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.notMem_empty p (hmp p hp hpm)
    calc ∑ m ∈ (Icc 1 X).filter _, (m : ℝ) ^ (-σ)
        ≤ ∑ m ∈ ({1} : Finset ℕ), (m : ℝ) ^ (-σ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 - (p : ℝ) ^ (-σ))⁻¹ := by simp
  | @insert q S hq ih =>
    have hqp : q.Prime := hS q (mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    rw [prod_insert hq]
    let A := (Icc 1 X).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∈ insert q S)
    let B := (Icc 1 X).filter (fun u => ∀ p, p.Prime → p ∣ u → p ∈ S)
    let E := Nat.log q X + 1
    -- Every m ∈ A factors uniquely as q^a * u with a ∈ range E and u ∈ B!
    have hsub : A ⊆ ((range E) ×ˢ B).image (fun p => q ^ p.1 * p.2) := by
      intro m hm
      obtain ⟨hmI, hmp⟩ := mem_filter.mp hm
      have hm1 := (mem_Icc.mp hmI).1; have hmX := (mem_Icc.mp hmI).2
      let a := m.factorization q
      let u := m / q ^ a
      have hqa_dvd : q ^ a ∣ m := Nat.ordProj_dvd m q
      have hmul : q ^ a * u = m := Nat.mul_div_cancel' hqa_dvd
      have ha_lt : a < E := by
        dsimp only [E]
        have h1 : q ^ a ≤ X := (Nat.le_of_dvd (by omega) hqa_dvd).trans hmX
        exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hqp.one_lt h1)
      have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) hqa_dvd) (pow_pos hqp.pos a)
      have hu_le : u ≤ X := (Nat.div_le_self m _).trans hmX
      have hu_S : ∀ p, p.Prime → p ∣ u → p ∈ S := by
        intro p hp hpu
        have hpm : p ∣ m := by rw [← hmul]; exact dvd_mul_of_dvd_right hpu _
        rcases mem_insert.mp (hmp p hp hpm) with hpq | hpS
        · exfalso
          rw [hpq] at hpu
          have hq1 : q ^ (a + 1) ∣ m := by
            rw [← hmul, pow_succ]
            exact mul_dvd_mul_left (q ^ a) hpu
          exact Nat.pow_succ_factorization_not_dvd (by omega : m ≠ 0) hqp hq1
        · exact hpS
      exact mem_image.mpr ⟨(a, u), mem_product.mpr ⟨mem_range.mpr ha_lt, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos, hu_le⟩, hu_S⟩⟩, hmul⟩
    have hgeom : ∑ a ∈ range E, ((q : ℝ) ^ (-σ)) ^ a ≤ (1 - (q : ℝ) ^ (-σ))⁻¹ := by
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have hr_pos : 0 < (q : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hq_pos (-σ)
      have hr_lt1 : (q : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg hq_pos.le, inv_lt_one_iff₀]
        right
        calc (1 : ℝ) = (q : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
          _ < (q : ℝ) ^ σ := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hqp.one_lt) hσ
      rw [geom_sum_eq hr_lt1.ne, inv_eq_one_div]
      have h1 : (((q : ℝ) ^ (-σ)) ^ E - 1) / ((q : ℝ) ^ (-σ) - 1) =
          (1 - ((q : ℝ) ^ (-σ)) ^ E) / (1 - (q : ℝ) ^ (-σ)) := by
        field_simp [sub_ne_zero.mpr hr_lt1.ne, sub_ne_zero.mpr hr_lt1.ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le E]) (by linarith)
    calc ∑ m ∈ A, (m : ℝ) ^ (-σ)
        ≤ ∑ m ∈ ((range E) ×ˢ B).image (fun p : ℕ × ℕ => q ^ p.1 * p.2), (m : ℝ) ^ (-σ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ ∑ x ∈ (range E) ×ˢ B, ((q ^ x.1 * x.2 : ℕ) : ℝ) ^ (-σ) :=
          Finset.sum_image_le_of_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ = (∑ a ∈ range E, ((q : ℝ) ^ (-σ)) ^ a) * (∑ u ∈ B, (u : ℝ) ^ (-σ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
            ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_natCast ((q : ℝ) ^ (-σ)) a, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1; ring
      _ ≤ (1 - (q : ℝ) ^ (-σ))⁻¹ * (∏ p ∈ S, (1 - (p : ℝ) ^ (-σ))⁻¹) := by
          have hq1 : 0 < 1 - (q : ℝ) ^ (-σ) := by
            have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
            have : (q : ℝ) ^ (-σ) < 1 := by
              rw [Real.rpow_neg hq_pos.le, inv_lt_one_iff₀]; right
              calc (1 : ℝ) = (q : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
                _ < (q : ℝ) ^ σ := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hqp.one_lt) hσ
            linarith
          exact mul_le_mul hgeom (ih hS' X) (sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)

/-- General Selberg upper bound: for any `s : BoundingSieve` and level `Z ≥ 1`, letting
    `D = (divisors s.prodPrimes).filter (· ≤ Z)` and `S_sel = ∑ l ∈ D, s.selbergTerms l`,
    if `|s.rem (d1.lcm d2)| ≤ R d1 * R d2` for all `d1, d2 ∈ D` (with `0 ≤ R d`), then
    `s.siftedSum ≤ s.totalMass / S_sel + (∑ d ∈ D, R d) ^ 2`. -/
theorem selberg_upper_bound (s : BoundingSieve) {Z : ℕ} (hZ : 1 ≤ Z)
    (R : ℕ → ℝ) (_hR_nn : ∀ d, 0 ≤ R d)
    (hrem : ∀ d1 ∈ (divisors s.prodPrimes).filter (· ≤ Z),
            ∀ d2 ∈ (divisors s.prodPrimes).filter (· ≤ Z),
              |s.rem (d1.lcm d2)| ≤ R d1 * R d2) :
    s.siftedSum ≤
      s.totalMass / (∑ l ∈ (divisors s.prodPrimes).filter (· ≤ Z), s.selbergTerms l) +
      (∑ d ∈ (divisors s.prodPrimes).filter (· ≤ Z), R d) ^ 2 := by
  classical
  let P := s.prodPrimes
  have hP0 : P ≠ 0 := s.prodPrimes_ne_zero
  let D := (divisors P).filter (· ≤ Z)
  let S_sel : ℝ := ∑ l ∈ D, s.selbergTerms l
  have h1D : 1 ∈ D := mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hP0, hZ⟩
  have hS_pos : 0 < S_sel := by
    have h1 : 0 < s.selbergTerms 1 := s.selbergTerms_pos (one_dvd P)
    have hle : s.selbergTerms 1 ≤ S_sel :=
      Finset.single_le_sum (fun l hl => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)).le) h1D
    linarith
  let y : ℕ → ℝ := fun l => if l ∈ D then s.selbergTerms l / S_sel else 0
  let w : ℕ → ℝ := fun d =>
    if d ∈ D then ((μ d : ℝ) / s.nu d) * ∑ l ∈ D.filter (d ∣ ·), y l else 0
  have hw1 : w 1 = 1 := by
    dsimp only [w]
    rw [if_pos h1D, ArithmeticFunction.moebius_apply_one, Int.cast_one, s.nu_mult.map_one, div_one, one_mul]
    have hfilt : D.filter (1 ∣ ·) = D := by ext l; simp
    rw [hfilt]
    have hsum : ∑ l ∈ D, y l = ∑ l ∈ D, s.selbergTerms l / S_sel :=
      sum_congr rfl fun l hl => if_pos hl
    rw [hsum, ← Finset.sum_div, div_self hS_pos.ne']
  -- Key Möbius identity: for every l ∣ P, ∑_{d ∣ P, l ∣ d} nu d * w d = μ l * y l
  have hdiag : ∀ l ∈ divisors P,
      (∑ d ∈ divisors P, if l ∣ d then s.nu d * w d else 0) = (μ l : ℝ) * y l := by
    intro l hl
    have hlP : l ∣ P := Nat.dvd_of_mem_divisors hl
    have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
    have hl_pos : 0 < l := Nat.pos_of_ne_zero hl_sq.ne_zero
    have h1 : (∑ d ∈ divisors P, if l ∣ d then s.nu d * w d else 0) =
        ∑ d ∈ D.filter (l ∣ ·), s.nu d * w d := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset
        (fun d hd => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩) ?_
      intro d hd hd_not
      have hd_notD : d ∉ D := fun hdD => hd_not (mem_filter.mpr ⟨hdD, (mem_filter.mp hd).2⟩)
      dsimp only [w]; rw [if_neg hd_notD, mul_zero]
    rw [h1]
    have h2 : ∑ d ∈ D.filter (l ∣ ·), s.nu d * w d =
        ∑ d ∈ D.filter (l ∣ ·), (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), y m := by
      refine sum_congr rfl fun d hd => ?_
      have hdD : d ∈ D := (mem_filter.mp hd).1
      have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hdD).1
      dsimp only [w]; rw [if_pos hdD]
      have hnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
      field_simp [hnu]
    rw [h2]
    -- Swap sums over d and m:
    have hswap : (∑ d ∈ D.filter (l ∣ ·), (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), y m) =
        ∑ m ∈ D.filter (l ∣ ·), y m * ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) := by
      calc ∑ d ∈ D.filter (l ∣ ·), (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), y m
          = ∑ d ∈ D.filter (l ∣ ·), ∑ m ∈ D.filter (l ∣ ·), if d ∣ m then (μ d : ℝ) * y m else 0 := by
            refine sum_congr rfl fun d hd => ?_
            have hld : l ∣ d := (mem_filter.mp hd).2
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine sum_congr ?_ fun _ _ => rfl
            ext m; simp only [mem_filter]
            exact ⟨fun ⟨hmD, hdm⟩ => ⟨⟨hmD, hld.trans hdm⟩, hdm⟩, fun ⟨⟨hmD, _⟩, hdm⟩ => ⟨hmD, hdm⟩⟩
        _ = ∑ m ∈ D.filter (l ∣ ·), ∑ d ∈ D.filter (l ∣ ·), if d ∣ m then (μ d : ℝ) * y m else 0 := Finset.sum_comm
        _ = ∑ m ∈ D.filter (l ∣ ·), y m * ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) := by
            refine sum_congr rfl fun m hm => ?_
            have hmD : m ∈ D := (mem_filter.mp hm).1
            have hmP : m ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hmD).1
            have hmZ : m ≤ Z := (mem_filter.mp hmD).2
            have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hmP
            rw [← Finset.sum_filter, Finset.mul_sum]
            have hset : (D.filter (l ∣ ·)).filter (· ∣ m) = m.divisors.filter (l ∣ ·) := by
              ext d; simp only [mem_filter, Nat.mem_divisors, D]
              constructor
              · rintro ⟨⟨⟨_, _⟩, hld⟩, hdm⟩; exact ⟨⟨hdm, hm0⟩, hld⟩
              · rintro ⟨⟨hdm, _⟩, hld⟩
                exact ⟨⟨⟨⟨hdm.trans hmP, hP0⟩, (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm).trans hmZ⟩, hld⟩, hdm⟩
            rw [hset]
            exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hswap]
    have hinner : ∀ m ∈ D.filter (l ∣ ·),
        ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) = if m = l then (μ l : ℝ) else 0 := by
      intro m hm
      have hmD : m ∈ D := (mem_filter.mp hm).1
      have hlm : l ∣ m := (mem_filter.mp hm).2
      have hmP : m ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hmD).1
      have hm_sq : Squarefree m := s.squarefree_of_dvd_prodPrimes hmP
      have hm0 : m ≠ 0 := hm_sq.ne_zero
      let k := m / l
      have hlk : l * k = m := Nat.mul_div_cancel' hlm
      have hcop : Nat.Coprime l k := (Nat.squarefree_mul_iff.mp (hlk.symm ▸ hm_sq)).1
      have hbij : ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) = ∑ t ∈ k.divisors, (μ (l * t) : ℝ) := by
        refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hdm, hld⟩ := mem_filter.mp hd
          have hdm' := (Nat.mem_divisors.mp hdm).1
          have htk : d / l ∣ k := (mul_dvd_mul_iff_left hl_pos.ne').mp (by rw [Nat.mul_div_cancel' hld, hlk]; exact hdm')
          exact Nat.mem_divisors.mpr ⟨htk, by intro hk0; rw [hk0, mul_zero] at hlk; exact hm0 hlk.symm⟩
        · intro d1 hd1 d2 hd2 heq
          have h1 := Nat.mul_div_cancel' (mem_filter.mp hd1).2
          have h2 := Nat.mul_div_cancel' (mem_filter.mp hd2).2
          rw [← h1, ← h2, heq]
        · intro t ht
          have htk := (Nat.mem_divisors.mp ht).1
          refine ⟨l * t, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by rw [← hlk]; exact mul_dvd_mul_left l htk, hm0⟩, dvd_mul_right l t⟩,
            Nat.mul_div_cancel_left t hl_pos⟩
        · intro d hd; rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]
      rw [hbij]
      have hmul_mu : ∀ t ∈ k.divisors, (μ (l * t) : ℝ) = (μ l : ℝ) * (μ t : ℝ) := by
        intro t ht
        have hlt_cop : Nat.Coprime l t := hcop.coprime_dvd_right (Nat.mem_divisors.mp ht).1
        have := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hlt_cop
        exact_mod_cast this
      rw [sum_congr rfl hmul_mu, ← Finset.mul_sum]
      have hmob : ∑ t ∈ k.divisors, (μ t : ℝ) = if k = 1 then 1 else 0 := by
        have h : ((μ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) k = (1 : ArithmeticFunction ℤ) k :=
          congrArg (fun F => F k) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply] at h
        have hR : ∑ t ∈ k.divisors, (μ t : ℝ) = (((1 : ArithmeticFunction ℤ) k : ℤ) : ℝ) := by exact_mod_cast h
        rw [hR]
        by_cases hk1 : k = 1
        · rw [hk1]; simp
        · simp [hk1, ArithmeticFunction.one_apply_ne hk1]
      rw [hmob]
      have hiff : m = l ↔ k = 1 := by
        constructor
        · intro hml; subst hml; exact Nat.div_self hl_pos
        · intro hk1; rw [← hlk, hk1, mul_one]
      by_cases hml : m = l
      · have hk1 : k = 1 := hiff.mp hml
        simp [hml, hk1]
      · have hk1 : k ≠ 1 := fun h => hml (hiff.mpr h)
        simp [hml, hk1]
    rw [sum_congr rfl (fun m hm => by rw [hinner m hm])]
    by_cases hlD : l ∈ D
    · have hl_mem : l ∈ D.filter (l ∣ ·) := mem_filter.mpr ⟨hlD, dvd_rfl⟩
      rw [Finset.sum_eq_single l]
      · simp; ring
      · intro m _ hml; simp [hml]
      · intro hnot; exact False.elim (hnot hl_mem)
    · have hzero : ∀ m ∈ D.filter (l ∣ ·), y m * (if m = l then (μ l : ℝ) else 0) = 0 := by
        intro m hm
        have hmne : m ≠ l := fun h => hlD (h ▸ (mem_filter.mp hm).1)
        simp [hmne]
      rw [Finset.sum_eq_zero hzero]
      dsimp only [y]; rw [if_neg hlD, mul_zero]
  -- Evaluate mainSum (lambdaSquared w) = 1 / S_sel
  have hmain : s.mainSum (lambdaSquared w) = 1 / S_sel := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have hrew : ∑ l ∈ divisors P, (s.selbergTerms l)⁻¹ *
          (∑ d ∈ divisors P, if l ∣ d then s.nu d * w d else 0) ^ 2 =
        ∑ l ∈ divisors P, (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * y l) ^ 2 :=
      sum_congr rfl fun l hl => by rw [hdiag l hl]
    rw [hrew]
    have hmu_sq : ∀ l ∈ divisors P, ((μ l : ℝ) * y l) ^ 2 = (y l) ^ 2 := by
      intro l hl
      have hsq : Squarefree l := s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hl)
      rw [mul_pow, ArithmeticFunction.moebius_apply_of_squarefree hsq]
      have : (((-1 : ℤ) ^ cardFactors l : ℤ) : ℝ) ^ 2 = 1 := by
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, one_mul]
    rw [sum_congr rfl fun l hl => by rw [hmu_sq l hl]]
    have hD_sub : D ⊆ divisors P := filter_subset _ _
    have hsum_D : ∑ l ∈ divisors P, (s.selbergTerms l)⁻¹ * (y l) ^ 2 =
        ∑ l ∈ D, s.selbergTerms l / S_sel ^ 2 := by
      rw [← Finset.sum_subset hD_sub (fun l _ hlD => by dsimp only [y]; rw [if_neg hlD]; simp)]
      refine sum_congr rfl fun l hlD => ?_
      dsimp only [y]; rw [if_pos hlD]
      have hg0 : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hlD).1)).ne'
      field_simp [hg0, hS_pos.ne']
    rw [hsum_D, ← Finset.sum_div]
    change S_sel / S_sel ^ 2 = 1 / S_sel
    field_simp [hS_pos.ne']
  -- Prove |w d| ≤ 1 for all d
  have hw_abs : ∀ d, |w d| ≤ 1 := by
    intro d
    dsimp only [w]
    split_ifs with hdD
    · have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hdD).1
      have hdZ : d ≤ Z := (mem_filter.mp hdD).2
      have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
      have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
      have hmu_abs : |(μ d : ℝ)| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sq]; push_cast; simp
      have hsum_nn : 0 ≤ ∑ l ∈ D.filter (d ∣ ·), y l := sum_nonneg fun l hl => by
        dsimp only [y]; rw [if_pos (mem_filter.mp hl).1]
        exact div_nonneg (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hl).1).1)).le hS_pos.le
      rw [abs_mul, abs_div, hmu_abs, abs_of_pos hnu_pos, abs_of_nonneg hsum_nn]
      have hsum_eq : ∑ l ∈ D.filter (d ∣ ·), y l =
          (s.selbergTerms d / S_sel) * ∑ m ∈ ((divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d)), s.selbergTerms m := by
        have h1 : ∑ l ∈ D.filter (d ∣ ·), y l =
            (∑ l ∈ D.filter (d ∣ ·), s.selbergTerms l) / S_sel := by
          rw [Finset.sum_div]; refine sum_congr rfl fun l hl => by dsimp only [y]; rw [if_pos (mem_filter.mp hl).1]
        rw [h1]
        have hbij : ∑ l ∈ D.filter (d ∣ ·), s.selbergTerms l =
            s.selbergTerms d * ∑ m ∈ (divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d), s.selbergTerms m := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun l _ => l / d) ?_ ?_ ?_ ?_
          · intro l hl
            obtain ⟨hlD, hdl⟩ := mem_filter.mp hl
            obtain ⟨hlP', hlZ⟩ := mem_filter.mp hlD
            have hlP : l ∣ P := Nat.dvd_of_mem_divisors hlP'
            have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
            have hmul : d * (l / d) = l := Nat.mul_div_cancel' hdl
            have hcop : Nat.Coprime d (l / d) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hl_sq)).1
            refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hdl).trans hlP, hP0⟩, hcop.symm, ?_⟩
            exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hmul]; exact hlZ)
          · intro l1 hl1 l2 hl2 heq
            have h1 := Nat.mul_div_cancel' (mem_filter.mp hl1).2
            have h2 := Nat.mul_div_cancel' (mem_filter.mp hl2).2
            rw [← h1, ← h2, heq]
          · intro m hm
            obtain ⟨hmP', hcop, hmZd⟩ := mem_filter.mp hm
            have hmP : m ∣ P := Nat.dvd_of_mem_divisors hmP'
            have hdmP : d * m ∣ P := hcop.symm.mul_dvd_of_dvd_of_dvd hdP hmP
            have hdmZ : d * m ≤ Z := by
              have := (Nat.le_div_iff_mul_le hd_pos).mp hmZd; linarith
            exact ⟨d * m, mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdmP, hP0⟩, hdmZ⟩, dvd_mul_right d m⟩,
              Nat.mul_div_cancel_left m hd_pos⟩
          · intro l hl
            obtain ⟨hlD, hdl⟩ := mem_filter.mp hl
            have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors (mem_filter.mp hlD).1)
            have hmul : d * (l / d) = l := Nat.mul_div_cancel' hdl
            have hcop : Nat.Coprime d (l / d) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hl_sq)).1
            conv_lhs => rw [← hmul]
            exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        rw [hbij]; ring
      rw [hsum_eq]
      -- Use sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv:
      -- (selbergTerms d / nu d) = ∑ k ∣ d, selbergTerms k
      have hdiv_g : s.selbergTerms d / s.nu d = ∑ k ∈ d.divisors, s.selbergTerms k := by
        have h := (s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP).symm
        rw [div_eq_mul_inv, h, ← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP0 hdP]
      have hprod_le : (∑ k ∈ d.divisors, s.selbergTerms k) *
          (∑ m ∈ (divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d), s.selbergTerms m) ≤ S_sel := by
        let Mset := (divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d)
        rw [Finset.sum_mul]
        have hrew2 : (∑ k ∈ d.divisors, s.selbergTerms k * ∑ m ∈ Mset, s.selbergTerms m) =
            ∑ x ∈ d.divisors ×ˢ Mset, s.selbergTerms (x.1 * x.2) := by
          rw [Finset.sum_product]
          refine sum_congr rfl fun k hk => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun m hm => ?_
          have hkd : k ∣ d := Nat.dvd_of_mem_divisors hk
          have hcop : Nat.Coprime k m := ((mem_filter.mp hm).2.1.symm).coprime_dvd_left hkd
          exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
        rw [hrew2]
        have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((d.divisors ×ˢ Mset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro x hx y hy heq
          obtain ⟨hxk, hxm⟩ := mem_product.mp (Finset.mem_coe.mp hx)
          obtain ⟨hyk, hym⟩ := mem_product.mp (Finset.mem_coe.mp hy)
          have hkd1 : x.1 ∣ d := Nat.dvd_of_mem_divisors hxk
          have hkd2 : y.1 ∣ d := Nat.dvd_of_mem_divisors hyk
          have hcm1 : Nat.Coprime x.2 d := (mem_filter.mp hxm).2.1
          have hcm2 : Nat.Coprime y.2 d := (mem_filter.mp hym).2.1
          have hgcd1 : Nat.gcd (x.1 * x.2) d = x.1 := by
            rw [Nat.Coprime.gcd_mul_right_cancel x.1 hcm1, Nat.gcd_eq_left hkd1]
          have hgcd2 : Nat.gcd (y.1 * y.2) d = y.1 := by
            rw [Nat.Coprime.gcd_mul_right_cancel y.1 hcm2, Nat.gcd_eq_left hkd2]
          dsimp only at heq
          have hx1 : x.1 = y.1 := by rw [← hgcd1, heq, hgcd2]
          have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hkd1 hd_pos
          have hx2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [← hx1] at heq; exact heq)
          exact Prod.ext hx1 hx2
        have hmaps : (d.divisors ×ˢ Mset).image (fun x => x.1 * x.2) ⊆ D := by
          intro n hn
          obtain ⟨⟨k, m⟩, hkm, rfl⟩ := mem_image.mp hn
          obtain ⟨hk, hm⟩ := mem_product.mp hkm
          have hkd : k ∣ d := Nat.dvd_of_mem_divisors hk
          obtain ⟨hmP', hcop, hmZd⟩ := mem_filter.mp hm
          have hmP : m ∣ P := Nat.dvd_of_mem_divisors hmP'
          have hkmP : k * m ∣ P := ((hcop.symm).coprime_dvd_left hkd).mul_dvd_of_dvd_of_dvd (hkd.trans hdP) hmP
          have hk_le : k ≤ d := Nat.le_of_dvd hd_pos hkd
          have hkmZ : k * m ≤ Z := by
            calc k * m ≤ d * m := Nat.mul_le_mul_right m hk_le
              _ ≤ d * (Z / d) := Nat.mul_le_mul_left d hmZd
              _ ≤ Z := Nat.mul_div_le Z d
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkmP, hP0⟩, hkmZ⟩
        calc ∑ x ∈ d.divisors ×ˢ Mset, s.selbergTerms (x.1 * x.2)
            = ∑ n ∈ (d.divisors ×ˢ Mset).image (fun x => x.1 * x.2), s.selbergTerms n :=
              (Finset.sum_image (f := s.selbergTerms) hinj).symm
          _ ≤ ∑ n ∈ D, s.selbergTerms n := sum_le_sum_of_subset_of_nonneg hmaps
              fun n hn _ => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hn).1)).le
      have hlhs_eq : 1 / s.nu d * (s.selbergTerms d / S_sel *
            ∑ m ∈ (divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d), s.selbergTerms m) =
          (s.selbergTerms d / s.nu d *
            ∑ m ∈ (divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d), s.selbergTerms m) / S_sel := by ring
      rw [hlhs_eq, hdiv_g, div_le_one hS_pos]
      exact hprod_le
    · simp
  -- Bound errSum (lambdaSquared w) ≤ (∑ d ∈ D, R d) ^ 2
  have herr : s.errSum (lambdaSquared w) ≤ (∑ d ∈ D, R d) ^ 2 := by
    rw [errSum]
    have hstep1 : ∀ d ∈ divisors P,
        |lambdaSquared w d| * |s.rem d| ≤
          ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
      intro d hd
      rw [lambdaSquared]
      have htri : |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0| ≤
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      have hmul := mul_le_mul_of_nonneg_right htri (abs_nonneg (s.rem d))
      refine hmul.trans ?_
      rw [Finset.sum_mul]
      have hrew_in : (∑ d1 ∈ d.divisors, (∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0|) * |s.rem d|) =
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
        refine sum_congr rfl fun d1 _ => ?_
        rw [Finset.sum_mul]
        refine sum_congr rfl fun d2 _ => ?_
        split_ifs with heq
        · rw [heq, abs_mul]
        · simp
      rw [hrew_in]
      -- Terms with d1 ∉ D or d2 ∉ D vanish since w d1 = 0 or w d2 = 0
      have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
      have hsub1 : ∀ d1 ∈ d.divisors,
          (∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) ≤
          ∑ d2 ∈ D, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
        intro d1 _
        have h1 : (∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) =
            ∑ d2 ∈ d.divisors.filter (· ∈ D), if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
          symm; refine Finset.sum_filter_of_ne fun d2 _ hne => ?_
          by_contra hnot; exact hne (by dsimp only [w]; rw [if_neg hnot]; simp)
        rw [h1]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) fun _ _ _ => by split_ifs <;> positivity
      calc (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0))
          ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ D, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) :=
            sum_le_sum hsub1
        _ = ∑ d1 ∈ d.divisors.filter (· ∈ D), ∑ d2 ∈ D, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) := by
            symm; refine Finset.sum_filter_of_ne fun d1 _ hne => ?_
            by_contra hnot
            exact hne (Finset.sum_eq_zero fun d2 _ => by dsimp only [w]; rw [if_neg hnot]; simp)
        _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) :=
            sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) fun _ _ _ =>
              sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc ∑ d ∈ divisors P, |lambdaSquared w d| * |s.rem d|
        ≤ ∑ d ∈ divisors P, ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 :=
          sum_le_sum hstep1
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ d ∈ divisors P, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun d1 _ => Finset.sum_comm
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, |w d1| * |w d2| * |s.rem (d1.lcm d2)| := by
          refine sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => ?_
          have hlcm : d1.lcm d2 ∈ divisors P := Nat.mem_divisors.mpr
            ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd1).1) (Nat.dvd_of_mem_divisors (mem_filter.mp hd2).1), hP0⟩
          rw [Finset.sum_ite_eq_of_mem' (divisors P) (d1.lcm d2) _ hlcm]
      _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, R d1 * R d2 := by
          refine sum_le_sum fun d1 hd1 => sum_le_sum fun d2 hd2 => ?_
          have h1 : |w d1| * |w d2| ≤ 1 := by
            calc |w d1| * |w d2| ≤ 1 * 1 := mul_le_mul (hw_abs d1) (hw_abs d2) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |w d1| * |w d2| * |s.rem (d1.lcm d2)|
              ≤ 1 * (R d1 * R d2) := mul_le_mul h1 (hrem d1 hd1 d2 hd2) (abs_nonneg _) zero_le_one
            _ = R d1 * R d2 := one_mul _
      _ = (∑ d ∈ D, R d) ^ 2 := by
          rw [sq, Finset.sum_mul]
          exact sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hsift := s.siftedSum_le_mainSum_errSum_of_upperMoebius (lambdaSquared w) (upperMoebius_lambdaSquared w hw1)
  rw [hmain, mul_one_div] at hsift
  linarith

/- ### Section 3: Telescoping square-root bound & 2D Selberg sieve for prime pairs -/

/-- Lower bound on `∑_{n ≤ w, gcd(n, M) = 1} 1/n` via Euler-product factorization over `M.primeFactors`. -/
lemma sum_coprime_inv_ge {M w : ℕ} (hM : 1 ≤ M) (_hw : 1 ≤ w) :
    Real.log ((w + 1 : ℕ) : ℝ) ≤
      (∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
        ∑ u ∈ (Icc 1 w).filter (fun u => Nat.Coprime u M), (1 : ℝ) / (u : ℝ) := by
  let S := M.primeFactors
  let A := (Icc 1 w).filter (fun d => ∀ p, p.Prime → p ∣ d → p ∈ S)
  let B := (Icc 1 w).filter (fun u => Nat.Coprime u M)
  have hsub : Icc 1 w ⊆ (A ×ˢ B).image (fun p => p.1 * p.2) := by
    intro n hn
    obtain ⟨hn1, hnw⟩ := mem_Icc.mp hn
    let d := ∏ p ∈ S, p ^ (n.factorization p)
    let u := n / d
    have hd_dvd : d ∣ n := by
      have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → ∏ p ∈ T, p ^ (n.factorization p) ∣ n := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hT
          rw [prod_insert ha]
          have h1' : a ^ n.factorization a ∣ n := Nat.ordProj_dvd n a
          have h2' : ∏ p ∈ s, p ^ n.factorization p ∣ n := ih (fun p hp => hT p (mem_insert_of_mem hp))
          have hca : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ s, p ^ n.factorization p) :=
            Nat.coprime_prod_right_iff.mpr fun p hp =>
              ((Nat.coprime_primes (hT a (mem_insert_self a s)) (hT p (mem_insert_of_mem hp))).mpr
                (fun h => ha (h ▸ hp))).pow _ _
          exact hca.mul_dvd_of_dvd_of_dvd h1' h2'
      exact haux S (fun p hp => Nat.prime_of_mem_primeFactors hp)
    have hmul : d * u = n := Nat.mul_div_cancel' hd_dvd
    have hd_pos : 1 ≤ d := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
    have hd_S : ∀ p, p.Prime → p ∣ d → p ∈ S := by
      intro p hp hpd
      obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
      have hqp := Nat.prime_of_mem_primeFactors hqS
      have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
      exact this ▸ hqS
    have hu_cop : Nat.Coprime u M := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpu : p ∣ u := hpg.trans (Nat.gcd_dvd_left u M)
      have hpM : p ∣ M := hpg.trans (Nat.gcd_dvd_right u M)
      have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, hpM, by omega⟩
      have hpow : p ^ (n.factorization p) ∣ d := dvd_prod_of_mem (fun q => q ^ n.factorization q) hpS
      have hpow1 : p ^ (n.factorization p + 1) ∣ d * u := by
        rw [pow_succ]; exact mul_dvd_mul hpow hpu
      rw [hmul] at hpow1
      exact Nat.pow_succ_factorization_not_dvd (by omega : n ≠ 0) hp hpow1
    exact mem_image.mpr ⟨(d, u), mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, (Nat.le_of_dvd (by omega) hd_dvd).trans hnw⟩, hd_S⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos, (Nat.div_le_self n d).trans hnw⟩, hu_cop⟩⟩, hmul⟩
  have hA_le : ∑ d ∈ A, (1 : ℝ) / (d : ℝ) ≤ ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
    have h1 := sum_smooth_rpow_le_euler S (fun p hp => Nat.prime_of_mem_primeFactors hp) zero_lt_one w
    have hrew1 : ∑ d ∈ A, (1 : ℝ) / (d : ℝ) = ∑ d ∈ A, (d : ℝ) ^ (-(1 : ℝ)) := by
      refine sum_congr rfl fun d _ => by rw [Real.rpow_neg_one, one_div]
    have hrew2 : ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ = ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
      refine prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [Real.rpow_neg_one]; field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    rw [hrew1, ← hrew2]; exact h1
  calc Real.log ((w + 1 : ℕ) : ℝ)
      ≤ ∑ n ∈ Icc 1 w, (1 : ℝ) / (n : ℝ) := log_succ_le_harmonic w
    _ ≤ ∑ n ∈ (A ×ˢ B).image (fun p : ℕ × ℕ => p.1 * p.2), (1 : ℝ) / (n : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ x ∈ A ×ˢ B, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    _ = (∑ d ∈ A, (1 : ℝ) / (d : ℝ)) * (∑ u ∈ B, (1 : ℝ) / (u : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun u _ => by push_cast; ring
    _ ≤ (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) * (∑ u ∈ B, (1 : ℝ) / (u : ℝ)) :=
        mul_le_mul_of_nonneg_right hA_le (sum_nonneg fun _ _ => by positivity)

set_option maxHeartbeats 2600000 in
theorem two_dim_prime_pair_bound {a X : ℕ} {c : ℤ} (ha : 1 ≤ a) (hc : c ≠ 0)
    (hcop : Nat.Coprime a c.natAbs) (hX : 10000 ≤ X) :
    (((Icc 1 X).filter (fun q : ℕ => q.Prime ∧ 0 < (a : ℤ) * (q : ℤ) + c ∧
        ((a : ℤ) * (q : ℤ) + c).toNat.Prime)).card : ℝ) ≤
      600 * (1 + ((a * c.natAbs:ℕ):ℝ) / Nat.totient (a*c.natAbs)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
      (X : ℝ) ^ ((1 : ℝ) / 2) * (1 + Real.log (X : ℝ)) ^ 2 + 4 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
  classical
  have hXpos : (0 : ℝ) < X := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  let m : ℕ := a * c.natAbs
  have hm_pos : 1 ≤ m := Nat.mul_pos ha (Int.natAbs_pos.mpr hc)
  let Z : ℕ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))
  have hX14_ge : (10 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h3 : (10000 : ℝ) ^ ((1 : ℝ) / 4) = 10 := by
      rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hZ_ge10 : 10 ≤ Z := Nat.le_floor hX14_ge
  have hZ_le : (Z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  -- Support: Q0 = {q ∈ Icc 1 X : 0 < a * q + c} (actually an interval Icc L X!)
  let L : ℕ := if 0 ≤ c then 1 else c.natAbs / a + 1
  have hQ0_eq : (Icc 1 X).filter (fun q : ℕ => 0 < (a : ℤ) * (q : ℤ) + c) = Icc L X := by
    ext q; simp only [mem_filter, mem_Icc, L]
    split_ifs with hc0
    · constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by positivity⟩
    · have hc_neg : c = -((c.natAbs : ℤ)) := by omega
      constructor
      · rintro ⟨⟨h1, h2⟩, hpos⟩
        refine ⟨?_, h2⟩
        have hlt : c.natAbs < a * q := by omega
        have hle : c.natAbs / a < q := (Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm]; exact hlt)
        omega
      · rintro ⟨h1, h2⟩
        have hq1 : 1 ≤ q := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) h1
        have hgt : c.natAbs < a * q := by
          have hdm := Nat.div_add_mod c.natAbs a
          have hrem := Nat.mod_lt c.natAbs ha
          nlinarith
        exact ⟨⟨hq1, h2⟩, by omega⟩
  -- Handle empty interval L > X trivially
  by_cases hLX : X < L
  · have hemp : (Icc 1 X).filter (fun q : ℕ => q.Prime ∧ 0 < (a : ℤ) * (q : ℤ) + c ∧
        ((a : ℤ) * (q : ℤ) + c).toNat.Prime) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro q hq
      have hmem : q ∈ Icc L X := hQ0_eq ▸ mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩
      have := mem_Icc.mp hmem; omega
    rw [hemp, card_empty, Nat.cast_zero]
    positivity
  push Not at hLX
  have hL1 : 1 ≤ L := by dsimp only [L]; split_ifs <;> exact Nat.succ_le_succ (Nat.zero_le _)
  -- Map f(q) = q * (a * q + c).toNat is strictly increasing on Icc L X, hence injective!
  let f : ℕ → ℕ := fun q => q * ((a : ℤ) * (q : ℤ) + c).toNat
  have hpos_on : ∀ q ∈ Icc L X, 0 < (a : ℤ) * (q : ℤ) + c := by
    intro q hq
    have hq' : q ∈ (Icc 1 X).filter (fun q : ℕ => 0 < (a : ℤ) * (q : ℤ) + c) := by rwa [hQ0_eq]
    exact (mem_filter.mp hq').2
  have hf_inj : Set.InjOn f (Icc L X : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hpos_on q1 hq1; have h2 := hpos_on q2 hq2
    have hq1_pos : 0 < q1 := by have := (mem_Icc.mp hq1).1; omega
    have hq2_pos : 0 < q2 := by have := (mem_Icc.mp hq2).1; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hval : ((a : ℤ) * (q1 : ℤ) + c).toNat < ((a : ℤ) * (q2 : ℤ) + c).toNat := by
        have : (a : ℤ) * (q1 : ℤ) + c < (a : ℤ) * (q2 : ℤ) + c := by nlinarith
        omega
      have : f q1 < f q2 := Nat.mul_lt_mul'' hlt hval
      omega
    · have hval : ((a : ℤ) * (q2 : ℤ) + c).toNat < ((a : ℤ) * (q1 : ℤ) + c).toNat := by
        have : (a : ℤ) * (q2 : ℤ) + c < (a : ℤ) * (q1 : ℤ) + c := by nlinarith
        omega
      have : f q2 < f q1 := Nat.mul_lt_mul'' hgt hval
      omega
  -- Odd primes ≤ Z
  let Pset : Finset ℕ := (Icc 3 Z).filter Nat.Prime
  let P : ℕ := ∏ p ∈ Pset, p
  have hP_sq : Squarefree P := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    -- Product of distinct primes is squarefree
    have hprime_prod : ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime) → Squarefree (∏ q ∈ T, q) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [prod_insert hx]
        have hx_pr : x.Prime := hT x (mem_insert_self x s)
        have hs_sq := ih (fun q hq => hT q (mem_insert_of_mem hq))
        have hcop_xs : Nat.Coprime x (∏ q ∈ s, q) :=
          Nat.coprime_prod_right_iff.mpr fun q hq =>
            (Nat.coprime_primes hx_pr (hT q (mem_insert_of_mem hq))).mpr (fun h => hx (h ▸ hq))
        exact Nat.squarefree_mul_iff.mpr ⟨hcop_xs, hx_pr.squarefree, hs_sq⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp (hprime_prod Pset fun q hq => (mem_filter.mp hq).2) p hp) hpp
  -- Define multiplicative ν(p) = 1/p if p ∣ m, 2/p if p ∤ m (for odd primes; 1/2 at 2)
  let nu : ArithmeticFunction ℝ :=
    ArithmeticFunction.prodPrimeFactors (fun p => if p = 2 then 1 / 2 else if p ∣ m then 1 / (p : ℝ) else 2 / (p : ℝ))
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · simp [nu, ArithmeticFunction.prodPrimeFactors_apply]
    · intro x y hxy
      by_cases hx0 : x = 0
      · subst hx0; simp [nu]
      by_cases hy0 : y = 0
      · subst hy0; simp [nu]
      simp only [nu, ArithmeticFunction.prodPrimeFactors_apply (mul_ne_zero hx0 hy0),
        ArithmeticFunction.prodPrimeFactors_apply hx0, ArithmeticFunction.prodPrimeFactors_apply hy0]
      rw [Nat.primeFactors_mul hx0 hy0, Finset.prod_union hxy.disjoint_primeFactors]
  have hnu_prime : ∀ p : ℕ, p.Prime →
      nu p = if p = 2 then 1 / 2 else if p ∣ m then 1 / (p : ℝ) else 2 / (p : ℝ) := by
    intro p hp
    dsimp only [nu]
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
  have hP_prime_mem : ∀ p : ℕ, p.Prime → p ∣ P → 3 ≤ p ∧ p ≤ Z := by
    intro p hp hpP
    obtain ⟨q, hqP, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpP
    have hq_pr := (mem_filter.mp hqP).2
    have heq := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq
    subst heq; exact mem_Icc.mp (mem_filter.mp hqP).1
  -- Build the BoundingSieve instance
  let totalLen : ℕ := X - L + 1
  let bs : BoundingSieve := {
    support := (Icc L X).image f
    prodPrimes := P
    prodPrimes_squarefree := hP_sq
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := (totalLen : ℝ)
    nu := nu
    nu_mult := hnu_mult
    nu_pos_of_prime := fun p hp hpP => by
      have ⟨hp3, _⟩ := hP_prime_mem p hp hpP
      rw [hnu_prime p hp, if_neg (by omega)]; split_ifs <;> positivity
    nu_lt_one_of_prime := fun p hp hpP => by
      have ⟨hp3, _⟩ := hP_prime_mem p hp hpP
      rw [hnu_prime p hp, if_neg (by omega)]
      have hpR3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      split_ifs <;> rw [div_lt_one (by linarith)] <;> linarith
  }
  -- Step 1: Bound the remainder |bs.rem d| ≤ d.divisors.card for squarefree d ∣ P!
  -- First, for every odd prime p ∣ P, count solutions of p ∣ f(q) in Fin p (= ZMod p):
  have hmod_count_prime : ∀ p : ℕ, p.Prime → 3 ≤ p →
      ((range p).filter (fun r : ℕ => (p : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c))).card =
        if p ∣ m then 1 else 2 := by
    intro p hp hp3
    have : Fact p.Prime := ⟨hp⟩
    have hiff : ∀ r ∈ range p, (p : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c) ↔
        r = 0 ∨ ((a : ZMod p) * (r : ZMod p) + (c : ZMod p) = 0) := by
      intro r hr
      have hrp : r < p := mem_range.mp hr
      rw [Int.prime_iff_natAbs_prime.mpr (by simpa using hp) |>.dvd_mul]
      constructor
      · rintro (h1 | h2)
        · left
          have : p ∣ r := Int.natCast_dvd_natCast.mp h1
          exact Nat.eq_zero_of_dvd_of_lt this hrp
        · right
          have h0 : (((a : ℤ) * (r : ℤ) + c : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h2
          push_cast at h0; exact h0
      · rintro (rfl | h2)
        · left; simp
        · right
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          push_cast; exact h2
    split_ifs with hpm
    · -- p ∣ m = a * c.natAbs: only r = 0 works!
      have hfilt : (range p).filter (fun r : ℕ => (p : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c)) = {0} := by
        ext r; simp only [mem_filter, mem_singleton]
        constructor
        · intro ⟨hr, hd⟩
          rcases (hiff r hr).mp hd with rfl | h2
          · rfl
          · rcases hp.dvd_mul.mp hpm with hpa | hpc
            · exfalso
              have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
              rw [ha0, zero_mul, zero_add] at h2
              have hpc' : (p : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h2
              have hpc_nat : p ∣ c.natAbs := Int.natCast_dvd.mp hpc'
              have := Nat.dvd_gcd hpa hpc_nat
              rw [hcop.gcd_eq_one] at this
              exact hp.not_dvd_one this
            · have hc0 : (c : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr (Int.natCast_dvd.mpr hpc)
              have hpa : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hpc)
              have ha_ne : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp hpa
              rw [hc0, add_zero] at h2
              have hr0 : (r : ZMod p) = 0 := (mul_eq_zero.mp h2).resolve_left ha_ne
              exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff r p).mp hr0) (mem_range.mp hr)
        · rintro rfl; exact ⟨mem_range.mpr hp.pos, by simp⟩
      rw [hfilt, card_singleton]
    · -- p ∤ m: exactly 2 solutions: r = 0 and r = (-(c : ZMod p) * (a : ZMod p)⁻¹).val
      have hpa : ¬ p ∣ a := fun h => hpm (dvd_mul_of_dvd_left h _)
      have hpc : ¬ p ∣ c.natAbs := fun h => hpm (dvd_mul_of_dvd_right h _)
      have ha_ne : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp hpa
      have hc_ne : (c : ZMod p) ≠ 0 := fun h => hpc (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h))
      let z0 : ZMod p := -(c : ZMod p) * (a : ZMod p)⁻¹
      have hz0_ne : z0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc_ne) (inv_ne_zero ha_ne)
      let r1 : ℕ := z0.val
      have hr1_lt : r1 < p := z0.val_lt
      have hr1_ne0 : r1 ≠ 0 := fun h => hz0_ne (by rw [← ZMod.natCast_zmod_val z0]; simp [r1, h])
      have hfilt : (range p).filter (fun r : ℕ => (p : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c)) = {0, r1} := by
        ext r; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · intro ⟨hr, hd⟩
          rcases (hiff r hr).mp hd with rfl | h2
          · exact Or.inl rfl
          · right
            have hrz : (r : ZMod p) = z0 := by
              dsimp only [z0]
              have h1 : (a : ZMod p) * (r : ZMod p) = -(c : ZMod p) := eq_neg_of_add_eq_zero_left h2
              calc (r : ZMod p) = (a : ZMod p)⁻¹ * ((a : ZMod p) * (r : ZMod p)) := by rw [← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul]
                _ = -(c : ZMod p) * (a : ZMod p)⁻¹ := by rw [h1, mul_comm]
            have hval := congrArg ZMod.val hrz
            rwa [ZMod.val_natCast_of_lt (mem_range.mp hr)] at hval
        · rintro (rfl | hr1)
          · exact ⟨mem_range.mpr hp.pos, by simp⟩
          · rw [hr1]
            refine ⟨mem_range.mpr hr1_lt, (hiff r1 (mem_range.mpr hr1_lt)).mpr (Or.inr ?_)⟩
            have h1 : (r1 : ZMod p) = z0 := ZMod.natCast_zmod_val z0
            rw [h1]; dsimp only [z0]
            rw [mul_comm (-(c : ZMod p)), ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul, neg_add_cancel]
      rw [hfilt, card_pair hr1_ne0.symm]
  -- By CRT induction, for any squarefree d ∣ P, #{r ∈ range d : (d : ℤ) ∣ r * (a * r + c)} = d * nu d
  have hmod_count_dvd : ∀ d : ℕ, d ∣ P →
      (((range d).filter (fun r : ℕ => (d : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c))).card : ℝ) =
        (d : ℝ) * nu d := by
    intro d hdP
    have hd_sq : Squarefree d := Squarefree.squarefree_of_dvd hdP hP_sq
    have hd_eq : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd_sq).symm
    -- Induct on d.primeFactors
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
        let D' := ∏ p ∈ S, p
        (((range D').filter (fun r : ℕ => (D' : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c))).card : ℝ) =
          (D' : ℝ) * nu D' := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp [hnu_mult.map_one]
      | @insert p s hp ih =>
        intro hS
        have ⟨hpr, hp3⟩ := hS p (mem_insert_self p s)
        have hs_pr : ∀ q ∈ s, q.Prime ∧ 3 ≤ q := fun q hq => hS q (mem_insert_of_mem hq)
        set D0 := ∏ q ∈ s, q
        have hcop_pD0 : Nat.Coprime p D0 :=
          Nat.coprime_prod_right_iff.mpr fun q hq =>
            (Nat.coprime_primes hpr (hs_pr q hq).1).mpr (fun h => hp (h ▸ hq))
        have hD0_pos : 0 < D0 := prod_pos fun q hq => (hs_pr q hq).1.pos
        have hprod_eq : ∏ q ∈ insert p s, q = p * D0 := prod_insert hp
        dsimp only
        rw [hprod_eq]
        -- Bijection via CRT between solutions mod (p * D0) and pairs of solutions mod p and mod D0
        let Sp := (range p).filter (fun r : ℕ => (p : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c))
        let SD := (range D0).filter (fun r : ℕ => (D0 : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c))
        let Sboth := (range (p * D0)).filter (fun r : ℕ => ((p * D0 : ℕ) : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c))
        have hcard_prod : Sboth.card = Sp.card * SD.card := by
          rw [← Finset.card_product]
          refine Finset.card_bij (fun r _ => (r % p, r % D0)) ?_ ?_ ?_
          · intro r hr
            obtain ⟨hr_lt, hr_dvd⟩ := mem_filter.mp hr
            have hd1 : (p : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c) :=
              dvd_trans (by exact_mod_cast dvd_mul_right p D0) hr_dvd
            have hd2 : (D0 : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c) :=
              dvd_trans (by exact_mod_cast dvd_mul_left D0 p) hr_dvd
            have hcong_p : ((r % p : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD p] :=
              Int.natCast_modEq_iff.mpr (Nat.mod_modEq r p)
            have hcong_D : ((r % D0 : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD D0] :=
              Int.natCast_modEq_iff.mpr (Nat.mod_modEq r D0)
            have hp_sol : (p : ℤ) ∣ ((r % p : ℕ) : ℤ) * ((a : ℤ) * ((r % p : ℕ) : ℤ) + c) := by
              have h1 := ((hcong_p.mul_left (a : ℤ)).add_right c).mul_left ((r % p : ℕ) : ℤ)
              have h2 := hcong_p.mul_right ((a : ℤ) * (r : ℤ) + c)
              exact (Int.modEq_zero_iff_dvd.mp ((h1.trans h2).trans (Int.modEq_zero_iff_dvd.mpr hd1)))
            have hD_sol : (D0 : ℤ) ∣ ((r % D0 : ℕ) : ℤ) * ((a : ℤ) * ((r % D0 : ℕ) : ℤ) + c) := by
              have h1 := ((hcong_D.mul_left (a : ℤ)).add_right c).mul_left ((r % D0 : ℕ) : ℤ)
              have h2 := hcong_D.mul_right ((a : ℤ) * (r : ℤ) + c)
              exact (Int.modEq_zero_iff_dvd.mp ((h1.trans h2).trans (Int.modEq_zero_iff_dvd.mpr hd2)))
            exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hpr.pos), hp_sol⟩,
              mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hD0_pos), hD_sol⟩⟩
          · intro r1 hr1 r2 hr2 heq
            have hp1 : r1 ≡ r2 [MOD p] := congrArg Prod.fst heq
            have hD1 : r1 ≡ r2 [MOD D0] := congrArg Prod.snd heq
            have hboth : r1 ≡ r2 [MOD p * D0] := (Nat.modEq_and_modEq_iff_modEq_mul hcop_pD0).mp ⟨hp1, hD1⟩
            change r1 % (p * D0) = r2 % (p * D0) at hboth
            rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr1).1),
              Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr2).1)] at hboth
          · intro ⟨r1, r2⟩ hpair
            obtain ⟨hr1, hr2⟩ := mem_product.mp hpair
            let crt := Nat.chineseRemainder hcop_pD0 r1 r2
            let r := crt.val % (p * D0)
            have hr_lt : r < p * D0 := Nat.mod_lt _ (Nat.mul_pos hpr.pos hD0_pos)
            have hrmodp : r % p = r1 := by
              have h1 : r ≡ crt.val [MOD p] := (Nat.mod_modEq crt.val (p * D0)).of_dvd (dvd_mul_right p D0)
              have h2 : r ≡ r1 [MOD p] := h1.trans crt.prop.1
              change r % p = r1 % p at h2
              rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr1).1)] at h2
            have hrmodD : r % D0 = r2 := by
              have h1 : r ≡ crt.val [MOD D0] := (Nat.mod_modEq crt.val (p * D0)).of_dvd (dvd_mul_left D0 p)
              have h2 : r ≡ r2 [MOD D0] := h1.trans crt.prop.2
              change r % D0 = r2 % D0 at h2
              rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr2).1)] at h2
            have hcong_p : (r : ℤ) ≡ (r1 : ℤ) [ZMOD p] :=
              Int.natCast_modEq_iff.mpr (by rw [← hrmodp]; exact (Nat.mod_modEq r p).symm)
            have hcong_D : (r : ℤ) ≡ (r2 : ℤ) [ZMOD D0] :=
              Int.natCast_modEq_iff.mpr (by rw [← hrmodD]; exact (Nat.mod_modEq r D0).symm)
            have hp_sol : (p : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c) := by
              have h1 := ((hcong_p.mul_left (a : ℤ)).add_right c).mul_left (r : ℤ)
              have h2 := hcong_p.mul_right ((a : ℤ) * (r1 : ℤ) + c)
              exact Int.modEq_zero_iff_dvd.mp ((h1.trans h2).trans (Int.modEq_zero_iff_dvd.mpr (mem_filter.mp hr1).2))
            have hD_sol : (D0 : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c) := by
              have h1 := ((hcong_D.mul_left (a : ℤ)).add_right c).mul_left (r : ℤ)
              have h2 := hcong_D.mul_right ((a : ℤ) * (r2 : ℤ) + c)
              exact Int.modEq_zero_iff_dvd.mp ((h1.trans h2).trans (Int.modEq_zero_iff_dvd.mpr (mem_filter.mp hr2).2))
            have hcopZ : IsCoprime (p : ℤ) (D0 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_pD0
            have hboth_dvd : ((p * D0 : ℕ) : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c) := by
              rw [Nat.cast_mul]; exact hcopZ.mul_dvd hp_sol hD_sol
            exact ⟨r, mem_filter.mpr ⟨mem_range.mpr hr_lt, hboth_dvd⟩, Prod.ext hrmodp hrmodD⟩
        change (Sboth.card : ℝ) = ((p * D0 : ℕ) : ℝ) * nu (p * D0)
        rw [hcard_prod, Nat.cast_mul, hnu_mult.map_mul_of_coprime hcop_pD0, Nat.cast_mul, ih hs_pr]
        have hp_card : (Sp.card : ℝ) = (p : ℝ) * nu p := by
          have hp_ne2 : p ≠ 2 := by omega
          dsimp only [Sp]; rw [hmod_count_prime p hpr hp3, hnu_prime p hpr, if_neg hp_ne2]
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
          split_ifs <;> push_cast <;> field_simp [hp0]
        rw [hp_card]; ring
    rw [hd_eq]
    exact haux d.primeFactors fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, (hP_prime_mem p (Nat.prime_of_mem_primeFactors hp)
        ((Nat.dvd_of_mem_primeFactors hp).trans hdP)).1⟩
  -- Count solutions in Icc L X for any d ∣ P: |bs.rem d| ≤ d * nu d ≤ d.divisors.card
  have hrem_bd : ∀ d : ℕ, d ∣ P → |bs.rem d| ≤ (d.divisors.card : ℝ) := by
    intro d hdP
    have hd_sq : Squarefree d := Squarefree.squarefree_of_dvd hdP hP_sq
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
    let Sols := (range d).filter (fun r : ℕ => (d : ℤ) ∣ (r : ℤ) * ((a : ℤ) * (r : ℤ) + c))
    have hmult_eq : bs.multSum d = (((Icc L X).filter (fun q => q % d ∈ Sols)).card : ℝ) := by
      dsimp only [bs, BoundingSieve.multSum]
      rw [Finset.sum_image hf_inj, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext q; simp only [mem_filter, Sols, mem_range]
      constructor
      · rintro ⟨hq, hfq⟩
        refine ⟨hq, Nat.mod_lt q hd_pos, ?_⟩
        have hpos_q := hpos_on q hq
        have hfqZ : (d : ℤ) ∣ (q : ℤ) * ((a : ℤ) * (q : ℤ) + c) := by
          have h1 : ((f q : ℕ) : ℤ) = (q : ℤ) * ((a : ℤ) * (q : ℤ) + c) := by
            dsimp only [f]; rw [Nat.cast_mul, Int.toNat_of_nonneg hpos_q.le]
          rw [← h1]; exact Int.natCast_dvd_natCast.mpr hfq
        have hcong : ((q % d : ℕ) : ℤ) ≡ (q : ℤ) [ZMOD d] :=
          Int.natCast_modEq_iff.mpr (Nat.mod_modEq q d)
        have h1 := ((hcong.mul_left (a : ℤ)).add_right c).mul_left ((q % d : ℕ) : ℤ)
        have h2 := hcong.mul_right ((a : ℤ) * (q : ℤ) + c)
        exact Int.modEq_zero_iff_dvd.mp ((h1.trans h2).trans (Int.modEq_zero_iff_dvd.mpr hfqZ))
      · rintro ⟨hq, _, hdvd⟩
        refine ⟨hq, ?_⟩
        have hpos_q := hpos_on q hq
        have hcong : (q : ℤ) ≡ ((q % d : ℕ) : ℤ) [ZMOD d] :=
          Int.natCast_modEq_iff.mpr (Nat.mod_modEq q d).symm
        have h1 := ((hcong.mul_left (a : ℤ)).add_right c).mul_left (q : ℤ)
        have h2 := hcong.mul_right ((a : ℤ) * ((q % d : ℕ) : ℤ) + c)
        have hfqZ : (d : ℤ) ∣ (q : ℤ) * ((a : ℤ) * (q : ℤ) + c) :=
          Int.modEq_zero_iff_dvd.mp ((h1.trans h2).trans (Int.modEq_zero_iff_dvd.mpr hdvd))
        have h1' : ((f q : ℕ) : ℤ) = (q : ℤ) * ((a : ℤ) * (q : ℤ) + c) := by
          dsimp only [f]; rw [Nat.cast_mul, Int.toNat_of_nonneg hpos_q.le]
        rw [← h1'] at hfqZ
        exact Int.natCast_dvd_natCast.mp hfqZ
    -- For each residue r ∈ Sols, #{q ∈ Icc L X : q % d = r} is within 1 of totalLen / d
    have hres_count : ∀ r ∈ Sols,
        ((totalLen / d : ℕ) : ℝ) ≤ (((Icc L X).filter (fun q => q % d = r)).card : ℝ) ∧
        (((Icc L X).filter (fun q => q % d = r)).card : ℝ) ≤ ((totalLen / d + 1 : ℕ) : ℝ) := by
      intro r hr
      have hrd : r < d := mem_range.mp (mem_filter.mp hr).1
      -- Partition Icc L X into totalLen / d complete blocks of size d plus a tail of size totalLen % d < d
      let Q := totalLen / d
      let s0 := (Icc L X).filter (fun q => q % d = r)
      have hlo : Q ≤ s0.card := by
        -- Each block [L + t*d, L + (t+1)*d) for t ∈ range Q has a unique element ≡ r [MOD d]
        let pick : ℕ → ℕ := fun t => L + t * d + (r + d - (L + t * d) % d) % d
        have hmaps : ∀ t ∈ range Q, pick t ∈ s0 := by
          intro t ht
          have htQ : t < Q := mem_range.mp ht
          have hrem_lt : (r + d - (L + t * d) % d) % d < d := Nat.mod_lt _ hd_pos
          have hlt_X : pick t ≤ X := by
            have h1 : (t + 1) * d ≤ Q * d := Nat.mul_le_mul_right d htQ
            have h2 : Q * d ≤ totalLen := Nat.div_mul_le_self totalLen d
            have h3 : t * d + d ≤ totalLen := by linarith
            dsimp only [pick, totalLen] at h3 ⊢
            omega
          have hmod : pick t % d = r := by
            dsimp only [pick]
            have hmod_le : (L + t * d) % d < d := Nat.mod_lt _ hd_pos
            calc (L + t * d + (r + d - (L + t * d) % d) % d) % d
                = ((L + t * d) % d + ((r + d - (L + t * d) % d) % d) % d) % d := Nat.add_mod _ _ _
              _ = ((L + t * d) % d + (r + d - (L + t * d) % d) % d) % d := by rw [Nat.mod_mod]
              _ = (((L + t * d) % d) % d + (r + d - (L + t * d) % d) % d) % d := by rw [Nat.mod_mod]
              _ = ((L + t * d) % d + (r + d - (L + t * d) % d)) % d := (Nat.add_mod _ _ _).symm
              _ = (r + d) % d := by congr 1; omega
              _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hrd]
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only [pick]; omega, hlt_X⟩, hmod⟩
        have hinj : Set.InjOn pick (range Q : Set ℕ) := by
          intro t1 _ t2 _ heq
          dsimp only [pick] at heq
          have h1 : (r + d - (L + t1 * d) % d) % d < d := Nat.mod_lt _ hd_pos
          have h2 : (r + d - (L + t2 * d) % d) % d < d := Nat.mod_lt _ hd_pos
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmul : (t1 + 1) * d ≤ t2 * d := Nat.mul_le_mul_right d hlt
            have hmul' : t1 * d + d ≤ t2 * d := by linarith
            omega
          · have hmul : (t2 + 1) * d ≤ t1 * d := Nat.mul_le_mul_right d hgt
            have hmul' : t2 * d + d ≤ t1 * d := by linarith
            omega
        calc Q = (range Q).card := (card_range Q).symm
          _ = ((range Q).image pick).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ s0.card := card_le_card (Finset.image_subset_iff.mpr hmaps)
      have hhi : s0.card ≤ Q + 1 := by
        have hmaps : ∀ q ∈ s0, (q - L) / d ∈ range (Q + 1) := by
          intro q hq
          have hqI := mem_Icc.mp (mem_filter.mp hq).1
          rw [mem_range]
          have : q - L < totalLen := by dsimp only [totalLen]; omega
          have : (q - L) / d ≤ Q := Nat.div_le_div_right this.le
          omega
        have hinj : Set.InjOn (fun q => (q - L) / d) (s0 : Set ℕ) := by
          intro q1 hq1 q2 hq2 heq
          have hI1 := mem_Icc.mp (mem_filter.mp hq1).1
          have hI2 := mem_Icc.mp (mem_filter.mp hq2).1
          have hm1 : q1 % d = r := (mem_filter.mp hq1).2
          have hm2 : q2 % d = r := (mem_filter.mp hq2).2
          have hdiv1 := Nat.div_add_mod (q1 - L) d
          have hdiv2 := Nat.div_add_mod (q2 - L) d
          have hmod_eq : (q1 - L) % d = (q2 - L) % d := by
            have hc : q1 ≡ q2 [MOD d] := by change q1 % d = q2 % d; rw [hm1, hm2]
            have hc' : q1 - L ≡ q2 - L [MOD d] := by
              apply Nat.ModEq.add_right_cancel' L
              rw [Nat.sub_add_cancel hI1.1, Nat.sub_add_cancel hI2.1]; exact hc
            exact hc'
          dsimp only at heq
          have hsub_eq : q1 - L = q2 - L := by rw [← hdiv1, ← hdiv2, heq, hmod_eq]
          omega
        calc s0.card = (s0.image (fun q => (q - L) / d)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (range (Q + 1)).card := card_le_card (Finset.image_subset_iff.mpr hmaps)
          _ = Q + 1 := card_range _
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    have hfib : (((Icc L X).filter (fun q => q % d ∈ Sols)).card : ℝ) =
        ∑ r ∈ Sols, (((Icc L X).filter (fun q => q % d = r)).card : ℝ) := by
      have hnat : ((Icc L X).filter (fun q => q % d ∈ Sols)).card =
          ∑ r ∈ Sols, ((Icc L X).filter (fun q => q % d = r)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun q => q % d) (t := Sols)
          (fun q hq => (mem_filter.mp hq).2)]
        refine sum_congr rfl fun r hr => ?_
        rw [Finset.card_eq_sum_ones]
        refine sum_congr ?_ fun _ _ => rfl
        ext q; simp only [mem_filter]
        exact ⟨fun ⟨⟨hq, _⟩, heq⟩ => ⟨hq, heq⟩, fun ⟨hq, heq⟩ => ⟨⟨hq, heq ▸ hr⟩, heq⟩⟩
      exact_mod_cast hnat
    have hsol_card : (Sols.card : ℝ) = (d : ℝ) * nu d := hmod_count_dvd d hdP
    have hQ_lo : (totalLen : ℝ) / (d : ℝ) - 1 ≤ ((totalLen / d : ℕ) : ℝ) := by
      have hdm : d * (totalLen / d) + totalLen % d = totalLen := Nat.div_add_mod totalLen d
      have hrem_lt : totalLen % d < d := Nat.mod_lt totalLen hd_pos
      have hdposR : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have h1 : (totalLen : ℝ) < (d : ℝ) * (((totalLen / d : ℕ) : ℝ) + 1) := by
        have : totalLen < d * (totalLen / d + 1) := by nlinarith
        exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ hdposR]; linarith
    have hQ_hi : ((totalLen / d + 1 : ℕ) : ℝ) ≤ (totalLen : ℝ) / (d : ℝ) + 1 := by
      have h1 : ((totalLen / d : ℕ) : ℝ) ≤ (totalLen : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < d)]
        exact_mod_cast Nat.div_mul_le_self totalLen d
      push_cast; linarith
    have hrem_sols : |bs.rem d| ≤ (Sols.card : ℝ) := by
      dsimp only [BoundingSieve.rem]
      rw [hmult_eq, hfib]
      change |∑ r ∈ Sols, (((Icc L X).filter (fun q => q % d = r)).card : ℝ) - nu d * (totalLen : ℝ)| ≤ (Sols.card : ℝ)
      have hmain_eq : nu d * (totalLen : ℝ) = (Sols.card : ℝ) * ((totalLen : ℝ) / (d : ℝ)) := by
        rw [hsol_card]; field_simp [show (d : ℝ) ≠ 0 by positivity]
      rw [hmain_eq]
      have hsum_lo : (Sols.card : ℝ) * ((totalLen : ℝ) / (d : ℝ) - 1) ≤
          ∑ r ∈ Sols, (((Icc L X).filter (fun q => q % d = r)).card : ℝ) := by
        calc (Sols.card : ℝ) * ((totalLen : ℝ) / (d : ℝ) - 1)
            = ∑ _r ∈ Sols, ((totalLen : ℝ) / (d : ℝ) - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum fun r hr => hQ_lo.trans (hres_count r hr).1
      have hsum_hi : ∑ r ∈ Sols, (((Icc L X).filter (fun q => q % d = r)).card : ℝ) ≤
          (Sols.card : ℝ) * ((totalLen : ℝ) / (d : ℝ) + 1) := by
        calc _ ≤ ∑ _r ∈ Sols, ((totalLen : ℝ) / (d : ℝ) + 1) := sum_le_sum fun r hr => (hres_count r hr).2.trans hQ_hi
          _ = (Sols.card : ℝ) * ((totalLen : ℝ) / (d : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [abs_le]; constructor <;> nlinarith
    have hsol_le_tau : (Sols.card : ℝ) ≤ (d.divisors.card : ℝ) := by
      -- Since d is squarefree, d.divisors.card = 2^(d.primeFactors.card), and d * nu d = ∏_{p ∣ d} (1 or 2) ≤ 2^(d.primeFactors.card)!
      rw [hsol_card]
      have hd_eq : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd_sq).symm
      have hprod_nu_eq : nu d = ∏ p ∈ d.primeFactors, nu p := by
        dsimp only [nu]
        rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero]
        exact prod_congr rfl fun p hp => (hnu_prime p (Nat.prime_of_mem_primeFactors hp)).symm
      have hprod_nu : (d : ℝ) * nu d = ∏ p ∈ d.primeFactors, ((p : ℝ) * nu p) := by
        calc (d : ℝ) * nu d
            = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) * ∏ p ∈ d.primeFactors, nu p :=
              congrArg₂ (· * ·) (by exact_mod_cast hd_eq) hprod_nu_eq
          _ = (∏ p ∈ d.primeFactors, (p : ℝ)) * ∏ p ∈ d.primeFactors, nu p := by rw [Nat.cast_prod]
          _ = ∏ p ∈ d.primeFactors, ((p : ℝ) * nu p) := (Finset.prod_mul_distrib).symm
      have hle2 : ∏ p ∈ d.primeFactors, ((p : ℝ) * nu p) ≤ (2 : ℝ) ^ d.primeFactors.card := by
        calc ∏ p ∈ d.primeFactors, ((p : ℝ) * nu p)
            ≤ ∏ _p ∈ d.primeFactors, (2 : ℝ) := by
              refine prod_le_prod (fun p hp => mul_nonneg (Nat.cast_nonneg _)
                (bs.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hdP)).le) ?_
              intro p hp
              have hpr := Nat.prime_of_mem_primeFactors hp
              have ⟨hp3, _⟩ := hP_prime_mem p hpr ((Nat.dvd_of_mem_primeFactors hp).trans hdP)
              rw [hnu_prime p hpr, if_neg (by omega)]
              have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
              split_ifs <;> field_simp [hp0] <;> norm_num
          _ = (2 : ℝ) ^ d.primeFactors.card := by simp
      have htau_eq : d.divisors.card = 2 ^ d.primeFactors.card := by
        rw [Nat.card_divisors hd_sq.ne_zero]
        have h1 : ∀ p ∈ d.primeFactors, d.factorization p + 1 = 2 := by
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hpos : 1 ≤ d.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hd_sq.ne_zero (Nat.dvd_of_mem_primeFactors hp)
          have hle1 : d.factorization p ≤ 1 := by
            by_contra hgt
            have h2 : p * p ∣ d := by
              rw [← sq]; exact (Nat.pow_dvd_pow p (by omega : 2 ≤ d.factorization p)).trans (Nat.ordProj_dvd d p)
            exact hpr.ne_one (Nat.isUnit_iff.mp (hd_sq p h2))
          omega
        rw [Finset.prod_congr rfl h1]; simp
      rw [hprod_nu, htau_eq]; exact_mod_cast hle2
    exact hrem_sols.trans hsol_le_tau
  -- Step 2: Apply selberg_upper_bound with R d = d.divisors.card
  let D := (divisors P).filter (· ≤ Z)
  have hrem_lcm : ∀ d1 ∈ D, ∀ d2 ∈ D, |bs.rem (d1.lcm d2)| ≤ (d1.divisors.card : ℝ) * (d2.divisors.card : ℝ) := by
    intro d1 hd1 d2 hd2
    have h1P := Nat.dvd_of_mem_divisors (mem_filter.mp hd1).1
    have h2P := Nat.dvd_of_mem_divisors (mem_filter.mp hd2).1
    have hlP : d1.lcm d2 ∣ P := Nat.lcm_dvd h1P h2P
    refine (hrem_bd (d1.lcm d2) hlP).trans ?_
    -- τ(lcm d1 d2) ≤ τ(d1 * d2) ≤ τ(d1) * τ(d2) (for squarefree d1, d2)
    have h1sq := Squarefree.squarefree_of_dvd h1P hP_sq
    have h2sq := Squarefree.squarefree_of_dvd h2P hP_sq
    have hlsq := Squarefree.squarefree_of_dvd hlP hP_sq
    have hcard_l : (d1.lcm d2).divisors.card = 2 ^ (d1.lcm d2).primeFactors.card := by
      rw [Nat.card_divisors hlsq.ne_zero]
      have h1 : ∀ p ∈ (d1.lcm d2).primeFactors, (d1.lcm d2).factorization p + 1 = 2 := by
        intro p hp; have hpr := Nat.prime_of_mem_primeFactors hp
        have hpos : 1 ≤ (d1.lcm d2).factorization p := Nat.Prime.factorization_pos_of_dvd hpr hlsq.ne_zero (Nat.dvd_of_mem_primeFactors hp)
        have hle1 : (d1.lcm d2).factorization p ≤ 1 := by
          by_contra hgt
          exact hpr.ne_one (Nat.isUnit_iff.mp (hlsq p (by rw [← sq]; exact (Nat.pow_dvd_pow p (by omega : 2 ≤ _)).trans (Nat.ordProj_dvd _ p))))
        omega
      rw [Finset.prod_congr rfl h1]; simp
    have hcard_1 : d1.divisors.card = 2 ^ d1.primeFactors.card := by
      rw [Nat.card_divisors h1sq.ne_zero]
      have h1 : ∀ p ∈ d1.primeFactors, d1.factorization p + 1 = 2 := by
        intro p hp; have hpr := Nat.prime_of_mem_primeFactors hp
        have hpos : 1 ≤ d1.factorization p := Nat.Prime.factorization_pos_of_dvd hpr h1sq.ne_zero (Nat.dvd_of_mem_primeFactors hp)
        have hle1 : d1.factorization p ≤ 1 := by
          by_contra hgt
          exact hpr.ne_one (Nat.isUnit_iff.mp (h1sq p (by rw [← sq]; exact (Nat.pow_dvd_pow p (by omega : 2 ≤ _)).trans (Nat.ordProj_dvd _ p))))
        omega
      rw [Finset.prod_congr rfl h1]; simp
    have hcard_2 : d2.divisors.card = 2 ^ d2.primeFactors.card := by
      rw [Nat.card_divisors h2sq.ne_zero]
      have h1 : ∀ p ∈ d2.primeFactors, d2.factorization p + 1 = 2 := by
        intro p hp; have hpr := Nat.prime_of_mem_primeFactors hp
        have hpos : 1 ≤ d2.factorization p := Nat.Prime.factorization_pos_of_dvd hpr h2sq.ne_zero (Nat.dvd_of_mem_primeFactors hp)
        have hle1 : d2.factorization p ≤ 1 := by
          by_contra hgt
          exact hpr.ne_one (Nat.isUnit_iff.mp (h2sq p (by rw [← sq]; exact (Nat.pow_dvd_pow p (by omega : 2 ≤ _)).trans (Nat.ordProj_dvd _ p))))
        omega
      rw [Finset.prod_congr rfl h1]; simp
    have hpf_sub : (d1.lcm d2).primeFactors ⊆ d1.primeFactors ∪ d2.primeFactors := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d1 * d2 := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.lcm_dvd_mul d1 d2)
      rcases hpr.dvd_mul.mp hpd with h1 | h2
      · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr, h1, h1sq.ne_zero⟩)
      · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, h2, h2sq.ne_zero⟩)
    have hpf_le : (d1.lcm d2).primeFactors.card ≤ d1.primeFactors.card + d2.primeFactors.card :=
      (card_le_card hpf_sub).trans (card_union_le _ _)
    have hnat : (d1.lcm d2).divisors.card ≤ d1.divisors.card * d2.divisors.card := by
      rw [hcard_l, hcard_1, hcard_2, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) hpf_le
    exact_mod_cast hnat
  have hsel := selberg_upper_bound bs (by omega : 1 ≤ Z) (fun d => (d.divisors.card : ℝ))
    (fun _ => Nat.cast_nonneg _) hrem_lcm
  -- Step 3: Lower-bound S_sel = ∑ r ∈ D, bs.selbergTerms r using A * B ≤ S_sel!
  let w : ℕ := Nat.sqrt Z
  have hw_pos : 3 ≤ w := Nat.le_sqrt.mpr (by omega)
  have hw_sq : w * w ≤ Z := Nat.sqrt_le Z
  let Uset := (Icc 1 w).filter (fun u => Nat.Coprime u 2)
  let Vset := (Icc 1 w).filter (fun v => Nat.Coprime v (2 * m))
  have hAB_le_S : (∑ u ∈ Uset, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ Vset, (1 : ℝ) / (v : ℝ)) ≤
      ∑ r ∈ D, bs.selbergTerms r := by
    let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
    have hmaps : ∀ x ∈ Uset ×ˢ Vset, rad (x.1 * x.2) ∈ D := by
      intro ⟨u, v⟩ huv
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1; have huw := (mem_Icc.mp (mem_filter.mp hu).1).2
      have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1; have hvw := (mem_Icc.mp (mem_filter.mp hv).1).2
      have hu_odd := (mem_filter.mp hu).2
      have hv_odd : Nat.Coprime v 2 := (mem_filter.mp hv).2.coprime_dvd_right (dvd_mul_right 2 m)
      have huv_pos : 1 ≤ u * v := Nat.mul_pos hu1 hv1
      have huv_le : u * v ≤ Z := (Nat.mul_le_mul huw hvw).trans hw_sq
      have hrad_le : rad (u * v) ≤ Z := (Nat.le_of_dvd huv_pos (Nat.prod_primeFactors_dvd (u * v))).trans huv_le
      have hrad_dvd_P : rad (u * v) ∣ P := by
        have hsub_pf : (u * v).primeFactors ⊆ Pset := by
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hple : p ≤ Z := (Nat.le_of_dvd huv_pos (Nat.dvd_of_mem_primeFactors hp)).trans huv_le
          have hp_ne2 : p ≠ 2 := by
            intro h2; subst h2
            have h2uv := Nat.dvd_of_mem_primeFactors hp
            rcases Nat.prime_two.dvd_mul.mp h2uv with h2u | h2v
            · exact Nat.prime_two.not_dvd_one (hu_odd.gcd_eq_one ▸ Nat.dvd_gcd h2u dvd_rfl)
            · exact Nat.prime_two.not_dvd_one (hv_odd.gcd_eq_one ▸ Nat.dvd_gcd h2v dvd_rfl)
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hpr.two_le; omega, hple⟩, hpr⟩
        exact Finset.prod_dvd_prod_of_subset _ _ _ hsub_pf
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrad_dvd_P, bs.prodPrimes_ne_zero⟩, hrad_le⟩
    -- Group pairs (u, v) by r = rad (u * v)
    have hprod_sum : (∑ u ∈ Uset, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ Vset, (1 : ℝ) / (v : ℝ)) =
        ∑ r ∈ D, ∑ x ∈ (Uset ×ˢ Vset).filter (fun x => rad (x.1 * x.2) = r),
          (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := by
      rw [Finset.sum_mul]
      have h1 : (∑ u ∈ Uset, (1 : ℝ) / (u : ℝ) * ∑ v ∈ Vset, (1 : ℝ) / (v : ℝ)) =
          ∑ x ∈ Uset ×ˢ Vset, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := by
        rw [Finset.sum_product]
        refine sum_congr rfl fun u _ => by rw [Finset.mul_sum]; refine sum_congr rfl fun v _ => by ring
      rw [h1, Finset.sum_fiberwise_of_maps_to hmaps]
    rw [hprod_sum]
    refine sum_le_sum fun r hr => ?_
    have hrP : r ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hr).1
    have hr_sq : Squarefree r := Squarefree.squarefree_of_dvd hrP hP_sq
    -- Bound fiber sum over rad(u * v) = r by ∏_{p ∣ r} g(p) = bs.selbergTerms r!
    have hfiber_le : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
        ∑ x ∈ (Uset ×ˢ Vset).filter (fun x => (x.1 * x.2).primeFactors = S),
          (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) ≤
        ∏ p ∈ S, (bs.nu p / (1 - bs.nu p)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        have hsub : (Uset ×ˢ Vset).filter (fun x => (x.1 * x.2).primeFactors = ∅) ⊆ {(1, 1)} := by
          intro ⟨u, v⟩ h
          obtain ⟨huv, hpf⟩ := mem_filter.mp h
          have hu1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp huv).1).1).1
          have hv1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp huv).2).1).1
          have huv1 : u * v = 1 := by
            by_contra hne
            obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
            have : p ∈ (u * v).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by positivity⟩
            rw [hpf] at this; exact Finset.notMem_empty p this
          have : u = 1 ∧ v = 1 := mul_eq_one.mp huv1
          simp [this.1, this.2]
        calc ∑ x ∈ (Uset ×ˢ Vset).filter _, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))
            ≤ ∑ x ∈ ({(1, 1)} : Finset (ℕ × ℕ)), (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = 1 := by simp
          _ = ∏ p ∈ (∅ : Finset ℕ), (bs.nu p / (1 - bs.nu p)) := by simp
      | @insert q S hq ih =>
        intro hS
        have ⟨hqp, hq3⟩ := hS q (mem_insert_self q S)
        have hS' : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := fun p hp => hS p (mem_insert_of_mem hp)
        rw [prod_insert hq]
        let F := (Uset ×ˢ Vset).filter (fun x => (x.1 * x.2).primeFactors = insert q S)
        let F' := (Uset ×ˢ Vset).filter (fun x => (x.1 * x.2).primeFactors = S)
        let E := Nat.log q w + 1
        let Pairs : Finset (ℕ × ℕ) :=
          if q ∣ m then (Ico 1 E) ×ˢ ({0} : Finset ℕ)
          else ((range E) ×ˢ (range E)).filter (fun e => 1 ≤ e.1 + e.2)
        have hsub : F ⊆ (Pairs ×ˢ F').image (fun z => (q ^ z.1.1 * z.2.1, q ^ z.1.2 * z.2.2)) := by
          intro ⟨u, v⟩ huv
          obtain ⟨hmem, hpf⟩ := mem_filter.mp huv
          obtain ⟨hu, hv⟩ := mem_product.mp hmem
          have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1; have huw := (mem_Icc.mp (mem_filter.mp hu).1).2
          have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1; have hvw := (mem_Icc.mp (mem_filter.mp hv).1).2
          let e1 := u.factorization q
          let e2 := v.factorization q
          let u' := u / q ^ e1
          let v' := v / q ^ e2
          have hqu : q ^ e1 * u' = u := Nat.mul_div_cancel' (Nat.ordProj_dvd u q)
          have hqv : q ^ e2 * v' = v := Nat.mul_div_cancel' (Nat.ordProj_dvd v q)
          have he1_lt : e1 < E := Nat.lt_succ_of_le (Nat.le_log_of_pow_le hqp.one_lt
            ((Nat.le_of_dvd hu1 (Nat.ordProj_dvd u q)).trans huw))
          have he2_lt : e2 < E := Nat.lt_succ_of_le (Nat.le_log_of_pow_le hqp.one_lt
            ((Nat.le_of_dvd hv1 (Nat.ordProj_dvd v q)).trans hvw))
          have he_pos : 1 ≤ e1 + e2 := by
            have hq_mem : q ∈ (u * v).primeFactors := by rw [hpf]; exact mem_insert_self q S
            have hq_uv : q ∣ u * v := Nat.dvd_of_mem_primeFactors hq_mem
            have hfac : 1 ≤ (u * v).factorization q := Nat.Prime.factorization_pos_of_dvd hqp (by positivity) hq_uv
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.coe_add, Pi.add_apply] at hfac
            exact hfac
          have hpe_mem : (e1, e2) ∈ Pairs := by
            dsimp only [Pairs]
            split_ifs with hqm
            · have he2_zero : e2 = 0 := by
                have hq_ndvd_v : ¬ q ∣ v := fun hqv' => hqp.not_dvd_one
                  (((mem_filter.mp hv).2).gcd_eq_one ▸ Nat.dvd_gcd hqv' (dvd_mul_of_dvd_right hqm 2))
                exact Nat.factorization_eq_zero_of_not_dvd hq_ndvd_v
              exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, he1_lt⟩, mem_singleton.mpr he2_zero⟩
            · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr he1_lt, mem_range.mpr he2_lt⟩, he_pos⟩
          have hu'_pos : 1 ≤ u' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd u q)) (pow_pos hqp.pos _)
          have hv'_pos : 1 ≤ v' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd v q)) (pow_pos hqp.pos _)
          have hu'_U : u' ∈ Uset := mem_filter.mpr ⟨mem_Icc.mpr ⟨hu'_pos, (Nat.div_le_self u _).trans huw⟩,
            (mem_filter.mp hu).2.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.ordProj_dvd u q))⟩
          have hv'_V : v' ∈ Vset := mem_filter.mpr ⟨mem_Icc.mpr ⟨hv'_pos, (Nat.div_le_self v _).trans hvw⟩,
            (mem_filter.mp hv).2.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.ordProj_dvd v q))⟩
          have hq_ndvd_u'v' : ¬ q ∣ u' * v' := by
            intro hq_dvd
            rcases hqp.dvd_mul.mp hq_dvd with h1 | h2
            · have hpow : q ^ (e1 + 1) ∣ u := by rw [← hqu, pow_succ]; exact mul_dvd_mul_left _ h1
              exact Nat.pow_succ_factorization_not_dvd (by omega : u ≠ 0) hqp hpow
            · have hpow : q ^ (e2 + 1) ∣ v := by rw [← hqv, pow_succ]; exact mul_dvd_mul_left _ h2
              exact Nat.pow_succ_factorization_not_dvd (by omega : v ≠ 0) hqp hpow
          have hpf' : (u' * v').primeFactors = S := by
            ext p
            have huv_eq : u * v = q ^ (e1 + e2) * (u' * v') := by
              rw [← hqu, ← hqv, pow_add]; ring
            constructor
            · intro hp'
              have hpr := Nat.prime_of_mem_primeFactors hp'
              have hpd := Nat.dvd_of_mem_primeFactors hp'
              have hpne : p ≠ q := fun h => hq_ndvd_u'v' (h ▸ hpd)
              have hpm : p ∈ insert q S := by
                rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hpr, by rw [huv_eq]; exact dvd_mul_of_dvd_right hpd _, by positivity⟩
              exact (mem_insert.mp hpm).resolve_left hpne
            · intro hpS
              have hpm : p ∈ (u * v).primeFactors := by rw [hpf]; exact mem_insert_of_mem hpS
              have hpr := Nat.prime_of_mem_primeFactors hpm
              have hpd := Nat.dvd_of_mem_primeFactors hpm
              have hpne : p ≠ q := fun h => hq (h ▸ hpS)
              rw [huv_eq] at hpd
              rcases hpr.dvd_mul.mp hpd with h1 | h2
              · exfalso; exact hpne ((Nat.prime_dvd_prime_iff_eq hpr hqp).mp (hpr.dvd_of_dvd_pow h1))
              · exact Nat.mem_primeFactors.mpr ⟨hpr, h2, by positivity⟩
          exact mem_image.mpr ⟨((e1, e2), (u', v')),
            mem_product.mpr ⟨hpe_mem, mem_filter.mpr ⟨mem_product.mpr ⟨hu'_U, hv'_V⟩, hpf'⟩⟩, Prod.ext hqu hqv⟩
        have hPairs_le : ∑ e ∈ Pairs, (1 : ℝ) / ((q : ℝ) ^ (e.1 + e.2)) ≤ bs.nu q / (1 - bs.nu q) := by
          have hqR3 : (3 : ℝ) ≤ q := by exact_mod_cast hq3
          have hq_inv_lt1 : (q : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
          have hgeom1 : ∀ n : ℕ, ∑ k ∈ range n, ((q : ℝ)⁻¹) ^ k ≤ (q : ℝ) / ((q : ℝ) - 1) := by
            intro n
            rw [geom_sum_eq hq_inv_lt1.ne]
            have h1 : (((q : ℝ)⁻¹) ^ n - 1) / ((q : ℝ)⁻¹ - 1) = (1 - ((q : ℝ)⁻¹) ^ n) / (1 - (q : ℝ)⁻¹) := by
              have hs1 : (q : ℝ)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hq_inv_lt1.ne
              have hs2 : 1 - (q : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr hq_inv_lt1.ne'
              rw [div_eq_div_iff hs1 hs2]; ring
            rw [h1]
            have h2 : 1 / (1 - (q : ℝ)⁻¹) = (q : ℝ) / ((q : ℝ) - 1) := by
              field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 1 ≠ 0 by linarith]
            rw [← h2]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ q)) n]) (by linarith)
          dsimp only [Pairs, bs]
          have hq_ne2 : q ≠ 2 := by omega
          rw [hnu_prime q hqp, if_neg hq_ne2]
          split_ifs with hqm
          · have hrew : ∑ e ∈ (Ico 1 E) ×ˢ ({0} : Finset ℕ), (1 : ℝ) / ((q : ℝ) ^ (e.1 + e.2)) =
                (q : ℝ)⁻¹ * ∑ k ∈ range (E - 1), ((q : ℝ)⁻¹) ^ k := by
              rw [Finset.sum_product, Finset.mul_sum]
              have hIco : Ico 1 E = (range (E - 1)).image (· + 1) := by
                ext k; simp only [mem_Ico, mem_image, mem_range]
                constructor
                · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
                · rintro ⟨j, hj, rfl⟩; omega
              rw [hIco, Finset.sum_image (fun _ _ _ _ h => by omega)]
              refine sum_congr rfl fun k _ => ?_
              simp only [Finset.sum_singleton, add_zero, _root_.pow_succ', inv_pow]; field_simp [show (q : ℝ) ≠ 0 by linarith]
            rw [hrew]
            calc (q : ℝ)⁻¹ * ∑ k ∈ range (E - 1), ((q : ℝ)⁻¹) ^ k
                ≤ (q : ℝ)⁻¹ * ((q : ℝ) / ((q : ℝ) - 1)) := mul_le_mul_of_nonneg_left (hgeom1 (E - 1)) (by positivity)
              _ = 1 / (q : ℝ) / (1 - 1 / (q : ℝ)) := by
                  field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 1 ≠ 0 by linarith]
          · -- ∑_{e1, e2 < E, e1 + e2 ≥ 1} q^{-(e1 + e2)} = (∑ q^{-k})^2 - 1 ≤ (q/(q-1))^2 - 1 = (2q-1)/(q-1)^2 ≤ 2/(q-2)
            have h0_mem : (0, 0) ∈ (range E) ×ˢ (range E) := mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
            have hsplit : ∑ e ∈ ((range E) ×ˢ (range E)).filter (fun e => 1 ≤ e.1 + e.2), (1 : ℝ) / ((q : ℝ) ^ (e.1 + e.2)) =
                (∑ k ∈ range E, ((q : ℝ)⁻¹) ^ k) ^ 2 - 1 := by
              have hfilt : ((range E) ×ˢ (range E)).filter (fun e => 1 ≤ e.1 + e.2) =
                  ((range E) ×ˢ (range E)).erase (0, 0) := by
                ext ⟨a1, a2⟩; simp only [mem_filter, mem_erase, ne_eq, Prod.mk.injEq]
                exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, by omega⟩⟩
              rw [hfilt, Finset.sum_erase_eq_sub h0_mem]
              have hfull : ∑ e ∈ (range E) ×ˢ (range E), (1 : ℝ) / ((q : ℝ) ^ (e.1 + e.2)) =
                  (∑ k ∈ range E, ((q : ℝ)⁻¹) ^ k) ^ 2 := by
                rw [sq, Finset.sum_product, Finset.sum_mul]
                refine sum_congr rfl fun k1 _ => ?_
                rw [Finset.mul_sum]
                refine sum_congr rfl fun k2 _ => by rw [pow_add, inv_pow, inv_pow]; ring
              rw [hfull]; simp
            rw [hsplit]
            have hsq := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (hgeom1 E) 2
            have hcomp : ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 - 1 ≤ 2 / (q : ℝ) / (1 - 2 / (q : ℝ)) := by
              have h1 : ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 - 1 = (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 := by
                field_simp [show (q : ℝ) - 1 ≠ 0 by linarith]; ring
              have h2 : 2 / (q : ℝ) / (1 - 2 / (q : ℝ)) = 2 / ((q : ℝ) - 2) := by
                field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 2 ≠ 0 by linarith]
              rw [h1, h2, div_le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < (q : ℝ) - 1) 2) (by linarith)]
              nlinarith
            linarith
        calc ∑ x ∈ F, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))
            ≤ ∑ x ∈ (Pairs ×ˢ F').image (fun z : (ℕ × ℕ) × (ℕ × ℕ) => (q ^ z.1.1 * z.2.1, q ^ z.1.2 * z.2.2)),
                (1 : ℝ) / ((Nat.cast x.1 : ℝ) * (Nat.cast x.2 : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ × ℕ => (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) hsub fun _ _ _ => by positivity
          _ ≤ ∑ z ∈ Pairs ×ˢ F', (1 : ℝ) / (((q ^ z.1.1 * z.2.1 : ℕ) : ℝ) * ((q ^ z.1.2 * z.2.2 : ℕ) : ℝ)) :=
              Finset.sum_image_le_of_nonneg (f := fun x : ℕ × ℕ => (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) fun _ _ => by positivity
          _ = (∑ e ∈ Pairs, (1 : ℝ) / ((q : ℝ) ^ (e.1 + e.2))) *
                (∑ x ∈ F', (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) := by
              rw [Finset.sum_product, Finset.sum_mul]
              refine sum_congr rfl fun e _ => ?_
              rw [Finset.mul_sum]
              refine sum_congr rfl fun x _ => by push_cast; rw [pow_add]; ring
          _ ≤ (bs.nu q / (1 - bs.nu q)) * (∏ p ∈ S, (bs.nu p / (1 - bs.nu p))) := by
              have hnuq_pos : 0 < bs.nu q := by
                dsimp only [bs]; rw [hnu_prime q hqp, if_neg (by omega)]; split_ifs <;> positivity
              have hnuq_lt1 : bs.nu q < 1 := by
                dsimp only [bs]; rw [hnu_prime q hqp, if_neg (by omega)]
                have hqR3 : (3 : ℝ) ≤ q := by exact_mod_cast hq3
                split_ifs <;> rw [div_lt_one (by linarith)] <;> linarith
              exact mul_le_mul hPairs_le (ih hS') (sum_nonneg fun _ _ => by positivity)
                (div_nonneg hnuq_pos.le (by linarith))
    have hfilt_eq : (Uset ×ˢ Vset).filter (fun x => rad (x.1 * x.2) = r) =
        (Uset ×ˢ Vset).filter (fun x => (x.1 * x.2).primeFactors = r.primeFactors) := by
      ext ⟨u, v⟩; simp only [mem_filter]
      refine ⟨fun ⟨huv, hrad⟩ => ⟨huv, ?_⟩, fun ⟨huv, hpf⟩ => ⟨huv, ?_⟩⟩
      · have hu1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp huv).1).1).1
        have hv1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp huv).2).1).1
        -- rad (u * v) = r ⇒ primeFactors (rad (u * v)) = r.primeFactors, and rad has the same primeFactors!
        have hpf_rad : (rad (u * v)).primeFactors = (u * v).primeFactors := by
          ext p; simp only [Nat.mem_primeFactors, ne_eq, rad]
          have hprod_ne : ∏ q ∈ (u * v).primeFactors, q ≠ 0 :=
            (prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos).ne'
          constructor
          · rintro ⟨hp, hpd, _⟩
            obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
            have := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq
            exact this ▸ Nat.mem_primeFactors.mp hq
          · rintro ⟨hp, hpd, _⟩
            exact ⟨hp, dvd_prod_of_mem (fun q => q) (Nat.mem_primeFactors.mpr ⟨hp, hpd, by positivity⟩), hprod_ne⟩
        rw [← hpf_rad, hrad]
      · dsimp only [rad]; rw [hpf]; exact Nat.prod_primeFactors_of_squarefree hr_sq
    rw [hfilt_eq]
    have hsel_eq : ∏ p ∈ r.primeFactors, (bs.nu p / (1 - bs.nu p)) = bs.selbergTerms r := by
      rw [bs.selbergTerms_apply, ← bs.prod_primeFactors_nu hrP, ← Finset.prod_mul_distrib]
      exact prod_congr rfl fun _ _ => div_eq_mul_inv _ _
    rw [← hsel_eq]
    exact hfiber_le r.primeFactors fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, (hP_prime_mem p (Nat.prime_of_mem_primeFactors hp)
        ((Nat.dvd_of_mem_primeFactors hp).trans hrP)).1⟩
  -- Step 4: Lower-bound A * B via sum_coprime_inv_ge + telescoping_odd_prime_prod
  have hS_lower : (Real.log (X : ℝ)) ^ 2 / (600 * (1 + (m:ℝ) / Nat.totient m)) ≤
      ∑ r ∈ D, bs.selbergTerms r := by
    have hw_ge_X10 : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((w + 1 : ℕ) : ℝ) := by
      have hZ_gt : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 < (Z : ℝ) := Nat.sub_one_lt_floor _
      have hZ_ge : (9 / 10 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (Z : ℝ) := by linarith
      have hX20 : (10 / 9 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 20) := by
        have hp : (10 / 9 : ℝ) ^ (20 : ℕ) ≤ (10000 : ℝ) := by norm_num
        have h1 : (10 / 9 : ℝ) ^ (20 : ℕ) ≤ (X : ℝ) := hp.trans (by exact_mod_cast hX)
        have hr := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 20 by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr
        norm_num at hr; exact hr
      have hX15_le_Z : (X : ℝ) ^ ((1 : ℝ) / 5) ≤ (Z : ℝ) := by
        have h1 : (X : ℝ) ^ ((1 : ℝ) / 5) ≤ (9 / 10 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
          have hmul := mul_le_mul_of_nonneg_right hX20 (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 5))
          rw [← Real.rpow_add hXpos] at hmul; norm_num at hmul; linarith
        linarith
      have hsq : ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ≤ (((w + 1 : ℕ) : ℝ)) ^ 2 := by
        have hlt : (Z : ℝ) < (((w + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [sq]; exact_mod_cast Nat.lt_succ_sqrt Z
        have hlhs : ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 = (X : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le]; norm_num
        linarith
      nlinarith [Real.rpow_nonneg hXpos.le ((1 : ℝ) / 10), show (0 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) by positivity]
    have hlogw : Real.log (X : ℝ) / 10 ≤ Real.log ((w + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hw_ge_X10
      rw [Real.log_rpow hXpos] at h1; linarith
    have hA_lo : Real.log (X : ℝ) / 20 ≤ ∑ u ∈ Uset, (1 : ℝ) / (u : ℝ) := by
      have h1 := sum_coprime_inv_ge (M := 2) (w := w) (by norm_num) (by omega)
      have hpf2 : ∏ p ∈ (2 : ℕ).primeFactors, (p : ℝ) / ((p : ℝ) - 1) = 2 := by
        rw [Nat.prime_two.primeFactors, Finset.prod_singleton]; norm_num
      rw [hpf2] at h1
      change Real.log ((w + 1 : ℕ) : ℝ) ≤ 2 * ∑ u ∈ Uset, (1 : ℝ) / (u : ℝ) at h1
      linarith
    have hB_lo : Real.log (X : ℝ) / (20 * (1 + (m:ℝ) / Nat.totient m)) ≤
        ∑ v ∈ Vset, (1 : ℝ) / (v : ℝ) := by
      have h1 := sum_coprime_inv_ge (M := 2 * m) (w := w) (by omega) (by omega)
      have hpf_2m : (2 * m).primeFactors = insert 2 (m.primeFactors.filter (2 < ·)) := by
        ext p; simp only [Nat.mem_primeFactors, ne_eq, mem_insert, mem_filter]
        constructor
        · rintro ⟨hp, hd, _⟩
          by_cases hp2 : p = 2
          · exact Or.inl hp2
          · right
            have hpm : p ∣ m := (hp.dvd_mul.mp hd).resolve_left
              (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
            exact ⟨⟨hp, hpm, by omega⟩, by have := hp.two_le; omega⟩
        · rintro (rfl | ⟨⟨hp, hpm, _⟩, _⟩)
          · exact ⟨Nat.prime_two, dvd_mul_right 2 m, by omega⟩
          · exact ⟨hp, dvd_mul_of_dvd_right hpm 2, by omega⟩
      have hprod_2m : ∏ p ∈ (2 * m).primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
          2 * (1 + (m:ℝ) / Nat.totient m) := by
        rw [hpf_2m, Finset.prod_insert (by simp)]
        have h2eq : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
        rw [h2eq]
        exact mul_le_mul_of_nonneg_left (telescoping_odd_prime_prod hm_pos) (by norm_num)
      have hV_nn : 0 ≤ ∑ v ∈ Vset, (1 : ℝ) / (v : ℝ) := sum_nonneg fun _ _ => by positivity
      have h2 : Real.log ((w + 1 : ℕ) : ℝ) ≤
          (2 * (1 + (m:ℝ) / Nat.totient m)) * ∑ v ∈ Vset, (1 : ℝ) / (v : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_right hprod_2m hV_nn)
      have hsq_pos : 0 < (1 + (m:ℝ) / Nat.totient m) := by positivity
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hmul := mul_le_mul hA_lo hB_lo (by positivity) (sum_nonneg fun _ _ => by positivity)
    have h400 : Real.log (X : ℝ) / 20 * (Real.log (X : ℝ) / (20 * (1 + (m:ℝ) / Nat.totient m))) =
        (Real.log (X : ℝ)) ^ 2 / (400 * (1 + (m:ℝ) / Nat.totient m)) := by
      have H : 0 < (1 + (m:ℝ) / Nat.totient m) := by positivity
      field_simp
      <;> ring
    rw [h400] at hmul
    have h600 : (Real.log (X : ℝ)) ^ 2 / (600 * (1 + (m:ℝ) / Nat.totient m)) ≤
        (Real.log (X : ℝ)) ^ 2 / (400 * (1 + (m:ℝ) / Nat.totient m)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    exact (h600.trans hmul).trans hAB_le_S
  -- Step 5: Connect the prime-pair count to bs.siftedSum + 2 * Z and conclude!
  let Targets := (Icc 1 X).filter (fun q : ℕ => q.Prime ∧ 0 < (a : ℤ) * (q : ℤ) + c ∧
      ((a : ℤ) * (q : ℤ) + c).toNat.Prime)
  let T_small1 := Targets.filter (fun q : ℕ => q ≤ Z)
  let T_small2 := Targets.filter (fun q : ℕ => ((a : ℤ) * (q : ℤ) + c).toNat ≤ Z)
  let T_big := Targets.filter (fun q : ℕ => Z < q ∧ Z < ((a : ℤ) * (q : ℤ) + c).toNat)
  have hT_sub : Targets ⊆ T_small1 ∪ T_small2 ∪ T_big := by
    intro q hq
    by_cases h1 : q ≤ Z
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq, h1⟩))
    · by_cases h2 : ((a : ℤ) * (q : ℤ) + c).toNat ≤ Z
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, h2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, by omega, by omega⟩)
  have hcard_s1 : T_small1.card ≤ Z := by
    have hsub : T_small1 ⊆ Icc 1 Z := fun q hq =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1, (mem_filter.mp hq).2⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; exact (Nat.add_sub_cancel Z 1).le)
  have hcard_s2 : T_small2.card ≤ Z := by
    let g2 : ℕ → ℕ := fun q => ((a : ℤ) * (q : ℤ) + c).toNat
    have hinj2 : Set.InjOn g2 (T_small2 : Set ℕ) := by
      intro q1 hq1 q2 hq2 heq
      have hp1 := (mem_filter.mp (mem_filter.mp hq1).1).2.2.1
      have hp2 := (mem_filter.mp (mem_filter.mp hq2).1).2.2.1
      have hZ : (a : ℤ) * (q1 : ℤ) + c = (a : ℤ) * (q2 : ℤ) + c := by
        dsimp only [g2] at heq; omega
      have ha0 : (a : ℤ) ≠ 0 := by omega
      have : (q1 : ℤ) = (q2 : ℤ) := mul_left_cancel₀ ha0 (by linarith)
      exact_mod_cast this
    have hmaps2 : T_small2.image g2 ⊆ Icc 1 Z := by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
      have hpos := (mem_filter.mp (mem_filter.mp hq).1).2.2.1
      have hle := (mem_filter.mp hq).2
      exact mem_Icc.mpr ⟨by dsimp only [g2]; omega, hle⟩
    calc T_small2.card = (T_small2.image g2).card := (Finset.card_image_of_injOn hinj2).symm
      _ ≤ (Icc 1 Z).card := card_le_card hmaps2
      _ = Z := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel Z 1
  have hcard_big : (T_big.card : ℝ) ≤ bs.siftedSum := by
    have hTbig_sub_LX : T_big ⊆ Icc L X := by
      intro q hq
      have hqt := (mem_filter.mp hq).1
      exact hQ0_eq ▸ mem_filter.mpr ⟨(mem_filter.mp hqt).1, (mem_filter.mp hqt).2.2.1⟩
    have hcop_big : ∀ q ∈ T_big, Nat.Coprime P (f q) := by
      intro q hq
      obtain ⟨hqt, hqZ, hvalZ⟩ := mem_filter.mp hq
      obtain ⟨_, hqpr, _, hvalpr⟩ := mem_filter.mp hqt
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpP : p ∣ P := hpg.trans (Nat.gcd_dvd_left P (f q))
      have hpf : p ∣ f q := hpg.trans (Nat.gcd_dvd_right P (f q))
      have ⟨_, hpZ⟩ := hP_prime_mem p hp hpP
      rcases hp.dvd_mul.mp hpf with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hp hqpr).mp h1; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp hvalpr).mp h2; omega
    have hsub_sift : T_big.image f ⊆ bs.support.filter (Nat.Coprime P) := by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
      exact mem_filter.mpr ⟨mem_image_of_mem f (hTbig_sub_LX hq), hcop_big q hq⟩
    have hcard_nat : T_big.card ≤ (bs.support.filter (Nat.Coprime P)).card := by
      rw [← Finset.card_image_of_injOn (hf_inj.mono hTbig_sub_LX)]
      exact card_le_card hsub_sift
    have hsift_eq : bs.siftedSum = ((bs.support.filter (Nat.Coprime P)).card : ℝ) := by
      dsimp only [bs, BoundingSieve.siftedSum]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsift_eq]; exact_mod_cast hcard_nat
  have hmain_bd : bs.totalMass / (∑ r ∈ D, bs.selbergTerms r) ≤
      600 * (1 + (m:ℝ) / Nat.totient m) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have htot_le : bs.totalMass ≤ (X : ℝ) := by
      dsimp only [bs, totalLen]; exact_mod_cast (by omega : X - L + 1 ≤ X)
    have hS_pos : 0 < (Real.log (X : ℝ)) ^ 2 / (600 * (1 + (m:ℝ) / Nat.totient m)) := by positivity
    calc bs.totalMass / (∑ r ∈ D, bs.selbergTerms r)
        ≤ (X : ℝ) / ((Real.log (X : ℝ)) ^ 2 / (600 * (1 + (m:ℝ) / Nat.totient m))) :=
          div_le_div₀ hXpos.le htot_le hS_pos hS_lower
      _ = 600 * (1 + (m:ℝ) / Nat.totient m) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
          field_simp [hlogX_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * (Nat.log 2 m : ℝ) + 3)).ne']
  have herr_bd : (∑ d ∈ D, (d.divisors.card : ℝ)) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (1 + Real.log (X : ℝ)) ^ 2 := by
    have hD_sub : D ⊆ Icc 1 Z := by
      intro d hd
      obtain ⟨hdP, hdZ⟩ := mem_filter.mp hd
      have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero bs.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hdP))
      exact mem_Icc.mpr ⟨hd_pos, hdZ⟩
    have hsum_le : ∑ d ∈ D, (d.divisors.card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (1 + Real.log (X : ℝ)) := by
      have hlogZ : Real.log (Z : ℝ) ≤ Real.log (X : ℝ) := by
        apply Real.log_le_log (by exact_mod_cast (by omega : 0 < Z))
        have : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (X : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
        linarith
      calc ∑ d ∈ D, (d.divisors.card : ℝ)
          ≤ ∑ d ∈ Icc 1 Z, (d.divisors.card : ℝ) := sum_le_sum_of_subset_of_nonneg hD_sub fun _ _ _ => Nat.cast_nonneg _
        _ ≤ (Z : ℝ) * (1 + Real.log (Z : ℝ)) := sum_tau_le (by omega)
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (1 + Real.log (X : ℝ)) :=
            mul_le_mul hZ_le (by linarith) (by positivity) (by positivity)
    calc (∑ d ∈ D, (d.divisors.card : ℝ)) ^ 2
        ≤ ((X : ℝ) ^ ((1 : ℝ) / 4) * (1 + Real.log (X : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum_le 2
      _ = ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 := mul_pow _ _ 2
      _ = (X : ℝ) ^ ((1 : ℝ) / 2) * (1 + Real.log (X : ℝ)) ^ 2 := by
          congr 1; rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le]; norm_num
  have hT_card_nat : Targets.card ≤ T_small1.card + T_small2.card + T_big.card :=
    (card_le_card hT_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hT_card_R : (Targets.card : ℝ) ≤ (Z : ℝ) + (Z : ℝ) + (T_big.card : ℝ) := by
    have h1 : (Targets.card : ℝ) ≤ (T_small1.card : ℝ) + (T_small2.card : ℝ) + (T_big.card : ℝ) := by
      exact_mod_cast hT_card_nat
    have h2 : (T_small1.card : ℝ) ≤ Z := by exact_mod_cast hcard_s1
    have h3 : (T_small2.card : ℝ) ≤ Z := by exact_mod_cast hcard_s2
    linarith
  linarith [hT_card_R, hcard_big, hsel, hmain_bd, herr_bd, hZ_le]

end GreedySieve

open Finset Filter
namespace PrimeGreedy
noncomputable section

/-- We use the logarithmic mass of primes so the interval asymptotic has no
logarithmic denominator. -/
def w (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

lemma w_nonneg (n : ℕ) : 0 ≤ w n := by
  unfold w
  split
  · exact Real.log_natCast_nonneg n
  · exact le_rfl

lemma w_zero {n : ℕ} (hn : ¬ n.Prime) : w n = 0 := if_neg hn

lemma prime_of_w {n : ℕ} (hn : w n ≠ 0) : n.Prime := by
  by_contra h
  exact hn (w_zero h)

/-- The interval of positive integers up to N. -/
def seg (N : ℕ) := Icc 1 N

@[simp] lemma mem_seg {N i : ℕ} : i ∈ seg N ↔ 1 ≤ i ∧ i ≤ N := mem_Icc

@[simp] lemma card_seg (N : ℕ) : (seg N).card = N := by
  rw [seg, Nat.card_Icc]
  omega

def corr (f : ℕ → ℝ) (N h : ℕ) : ℝ := ∑ i ∈ seg N, f i * f (i+h)

lemma corr_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (N h : ℕ) : 0 ≤ corr f N h :=
  sum_nonneg fun _ _ => mul_nonneg (hf _) (hf _)

def Energy (C : ℝ) (t N : ℕ) : Prop :=
  ∑ h ∈ Icc 0 t, (corr w N h)^2 ≤ C * t * (N:ℝ)^2

/-- Only two number-theoretic estimates are needed at large scales. -/
structure Estimates (C : ℝ) : Prop where
  one : 1 ≤ C
  bounds : ∀ᶠ t : ℕ in atTop, ∀ N, t ≤ N → N ≤ t^2 → Energy C t N
  mass : ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ x ≤ K*t,
    (1-ε) * (t:ℝ) ≤ ∑ i ∈ seg t, w (x+i) ∧
    ∑ i ∈ seg t, w (x+i) ≤ (1+ε) * (t:ℝ)

variable {C : ℝ}

lemma Estimates.pos (A : Estimates C) : 0 < C := lt_of_lt_of_le one_pos A.one

lemma Estimates.freq (A : Estimates C) (K : ℕ) (h : 1 ≤ K) :
    ∀ᶠ t : ℕ in atTop, Energy C t (K*t) := by
  filter_upwards [A.bounds, eventually_ge_atTop K] with t ht hKt
  exact ht _ (by simpa using Nat.mul_le_mul_right t h)
    (by simpa [sq] using Nat.mul_le_mul_right t hKt)

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section

lemma mass_seg (N : ℕ) :
    ∑ i ∈ seg N, w i = Chebyshev.theta N := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, sum_filter]
  change _ = ∑ i ∈ Icc 0 N, w i
  have E : Icc 0 N = insert 0 (seg N) := by ext i; simp only [mem_insert, mem_seg, mem_Icc]; omega
  rw [E, sum_insert (by simp), w_zero Nat.not_prime_zero, zero_add]

lemma mass_window (x n : ℕ) :
    ∑ i ∈ seg n, w (x+i) = Chebyshev.theta (x+n:ℕ) - Chebyshev.theta x := by
  have e (t : ℕ) : seg t = Ioc 0 t := by ext; simp [Nat.lt_iff_add_one_le]
  rw [← mass_seg, ← mass_seg, e (x+n), e x, ← sum_Ioc_consecutive w
    (show 0 ≤ x by omega) (show x ≤ x+n by omega), add_sub_cancel_left]
  refine sum_bij (fun i _ => x + i) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [mem_Ioc, mem_seg]; omega
  · intros; omega
  · intro j hj
    refine ⟨j-x, ?_, by have := mem_Ioc.mp hj; omega⟩
    rw [mem_seg]; have := mem_Ioc.mp hj; omega

lemma theta_err {δ : ℝ} (hd : 0 < δ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ m : ℕ, |Chebyshev.theta m - m| ≤ a + δ*m := by
  have H := (chebyshev_asymptotic.isLittleO.bound hd).filter_mono
    (show map (Nat.cast : ℕ → ℝ) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  rw [eventually_map] at H
  obtain ⟨M, hM⟩ := eventually_atTop.1 H
  let f := fun j : ℕ => |Chebyshev.theta j - j|
  refine ⟨∑ j ∈ range M, f j, sum_nonneg (fun j _ => abs_nonneg _), fun i => ?_⟩
  rcases lt_or_ge i M with h|h
  · exact le_add_of_le_of_nonneg (single_le_sum (f:=f)
      (fun _ _ => abs_nonneg _) (mem_range.mpr h)) (by positivity)
  · apply le_add_of_nonneg_of_le (sum_nonneg (fun j _ => abs_nonneg _))
    simpa only [Pi.sub_apply, id, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)] using hM i h

theorem uniform_mass (K : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ x ≤ K*t, (1-ε) * (t:ℝ) ≤ ∑ i ∈ seg t, w (x+i) ∧
      ∑ i ∈ seg t, w (x+i) ≤ (1+ε) * (t:ℝ) := by
  let δ := ε / (2*(K:ℝ)+2)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a, _, h⟩ := theta_err hd
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*a/δ))] with t hT x hx
  have gt : 2*a ≤ t*δ := (div_le_iff₀ hd).mp hT
  have b : (x:ℝ) ≤ K*(t:ℝ) := by exact_mod_cast hx
  have eq : δ*(2*K+2:ℝ) = ε := div_mul_cancel₀ _ (by positivity)
  have d := mul_le_mul_of_nonneg_left b hd.le
  have h1 := abs_le.mp (h (x+t))
  have h2 := abs_le.mp (h x)
  rw [mass_window]
  push_cast at h1 ⊢
  constructor <;> linarith only [gt,h1,h2,d,congrArg (· * (t:ℝ)) eq]

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


lemma log_margins : ∀ᶠ N : ℕ in atTop,
    1 ≤ Real.log N ∧ (Real.log N)^4 ≤ (N:ℝ)^((1:ℝ)/2) := by
  have H := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/8 by norm_num)).eventuallyLE
  have T := (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [T.eventually H, (Real.tendsto_log_atTop.comp T).eventually
    (eventually_ge_atTop 1)] with N h h'
  refine ⟨h',?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg N),
    abs_of_nonneg (show 0 ≤ (N:ℝ)^((1:ℝ)/8) by positivity)] at h
  have H' := pow_le_pow_left₀ (Real.log_natCast_nonneg N) h 4
  rw [← Real.rpow_mul_natCast (by positivity)] at H'
  norm_num at H'
  exact H'

lemma pair_error {L X : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ L)
    (h4 : L^4 ≤ X^((1:ℝ)/2)) :
    (X^((1:ℝ)/2)*(1+L)^2 + 4*X^((1:ℝ)/4)) * L^2 ≤ 8*X := by
  have xp : 0 ≤ X := by linarith
  have lp : 0 ≤ L := by linarith
  have hx' : X ^ ((1:ℝ)/2) * X^((1:ℝ)/2) = X := by
    rw [← sq, ← Real.rpow_mul_natCast xp]
    norm_num
  calc
    _ ≤ (X^((1:ℝ)/2)*(L+L)^2 + 4*X^((1:ℝ)/2)) * L^2 := by
      have he := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/4 ≤ 1/2)
      gcongr ?_ * _
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add hl le_rfl) 2)
        (by positivity)) (mul_le_mul_of_nonneg_left he (by norm_num))
    _ = 4*X^((1:ℝ)/2)*(L^4+L^2) := by ring
    _ ≤ 4*X^((1:ℝ)/2)*(X^((1:ℝ)/2)+X^((1:ℝ)/2)) := by
      have h2 := (pow_le_pow_right₀ hl (by decide : 2 ≤ 4)).trans h4
      gcongr
    _ = 8*X := by linear_combination 8*hx'

def ratio (h : ℕ) : ℝ := (h:ℝ) / h.totient
def pairs (N h : ℕ) := (seg N).filter (fun i => i.Prime ∧ (i+h).Prime)

lemma corr_count {N h : ℕ} (hp : 2 ≤ N) (hh : h ≤ N) :
    corr w N h ≤ (pairs N h).card * (2 * (Real.log N)^2) := by
  have eq : corr w N h = ∑ i ∈ pairs N h, w i * w (i+h) := by
    rw [corr,pairs,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : i.Prime
    · by_cases f : (i+h).Prime
      · simp [e,f]
      · simp [f,w_zero f]
    · simp [e,w_zero e]
  rw [eq, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi, pi, pi'⟩ := mem_filter.mp hi
  obtain ⟨hi1,hiN⟩ := mem_seg.mp hi
  have hb : i+h ≤ N*N := by
    have := Nat.mul_le_mul_right N hp
    omega
  have hlog : Real.log (i+h:ℕ) ≤ 2 * Real.log N := by
    simpa [sq,Real.log_mul (show (N:ℝ) ≠ 0 by positivity) (show (N:ℝ) ≠ 0 by positivity),
      two_mul] using (Real.log_le_log (by positivity : (0:ℝ) < (i+h:ℕ))
        (Nat.cast_le.mpr hb))
  rw [w,w, if_pos pi, if_pos pi',show 2*Real.log N^2 = Real.log N * (2*Real.log N) by ring]
  exact mul_le_mul (Real.log_le_log (by positivity) (Nat.cast_le.mpr hiN)) hlog
    (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

def PairBound : Prop := ∀ N h : ℕ, 10000 ≤ N → 0 < h →
    ((pairs N h).card:ℝ) ≤
      600*(1 + ratio h)*N / (Real.log N)^2 +
      (N:ℝ)^((1:ℝ)/2)*(1+Real.log N)^2 + 4*(N:ℝ)^((1:ℝ)/4)

lemma corr_pos_shift (hb : PairBound) {N h : ℕ} (hp : 10000 ≤ N)
    (hl : 1 ≤ Real.log N) (h4 : (Real.log N)^4 ≤ (N:ℝ)^((1:ℝ)/2))
    (ha : 0 < h) (hh : h ≤ N) :
    (corr w N h)^2 ≤ 3000000 * (1 + (ratio h)^2) * (N:ℝ)^2 := by
  have B := hb N h hp ha
  have X : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have P : 0 < Real.log N := by linarith
  have hr : 0 ≤ ratio h := by unfold ratio; positivity
  have h' : corr w N h ≤ 1216 * (1+ratio h) * N := by
    refine (corr_count (by omega) hh).trans ?_
    have hm := mul_le_mul_of_nonneg_right B (sq_nonneg (Real.log N))
    rw [add_assoc, add_mul, div_mul_cancel₀ _ (by positivity)] at hm
    linarith only [hm, pair_error X hl h4, mul_nonneg hr (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  refine (pow_le_pow_left₀ (corr_nonneg w_nonneg N h) h' 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [sq_nonneg (1 - ratio h), sq_nonneg (ratio h)]


lemma corr_diag {N t : ℕ} (ht : N ≤ t^2)
    (h4 : (Real.log N)^4 ≤ (N:ℝ)^((1:ℝ)/2)) :
    (corr w N 0)^2 ≤ (t:ℝ) * (N:ℝ)^2 := by
  have h : corr w N 0 ≤ (N:ℝ)*(Real.log N)^2 := by
    calc
      _ ≤ ∑ _i ∈ seg N, (Real.log N)^2 := by
        refine sum_le_sum fun i hi => ?_
        rw [add_zero, ← sq]
        obtain ⟨hip,hin⟩ := mem_seg.mp hi
        apply pow_le_pow_left₀ (w_nonneg _)
        unfold w
        split
        · exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hin)
        · exact Real.log_natCast_nonneg _
      _ = _ := by simp
  have H : (N:ℝ)^((1:ℝ)/2) ≤ t := by
    have a := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ N)
      (show (N:ℝ) ≤ (t:ℝ)^2 by exact_mod_cast ht) (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← Real.rpow_natCast_mul (by positivity)] at a
    norm_num at a
    exact a
  refine (pow_le_pow_left₀ (corr_nonneg w_nonneg _ _) h 2).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h4.trans H) (sq_nonneg _)

lemma energy_eventually (hb : PairBound)
    (hr : ∀ t : ℕ, ∑ h ∈ seg t, (ratio h)^2 ≤ 200 * t) :
    ∀ᶠ t : ℕ in atTop, ∀ N, t ≤ N → N ≤ t^2 → Energy 603000001 t N := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp log_margins
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop 10000] with t ht ht' N hN hN'
  obtain ⟨hl,h4⟩ := hu N (ht.trans hN)
  have E : Icc 0 t = insert 0 (seg t) := by ext h; simp only [mem_insert,mem_seg,mem_Icc]; omega
  unfold Energy
  rw [E, sum_insert (by simp)]
  calc
    _ ≤ (t:ℝ)*N^2 + ∑ h ∈ seg t, 3000000*(1+(ratio h)^2)*(N:ℝ)^2 := by
      refine add_le_add (corr_diag hN' h4) (sum_le_sum fun h hh => ?_)
      obtain ⟨h1,h2⟩ := mem_seg.mp hh
      exact corr_pos_shift hb (ht'.trans hN) hl h4 h1 (h2.trans hN)
    _ ≤ (t:ℝ)*N^2 + 3000000*(t+200*(t:ℝ))*(N:ℝ)^2 := by
      rw [← sum_mul, ← mul_sum, sum_add_distrib]
      simp only [sum_const,card_seg,nsmul_eq_mul,mul_one]
      have := hr t
      gcongr
    _ = _ := by ring

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


lemma pairs_le : PairBound := by
  intro N h hN hh
  have b := GreedySieve.two_dim_prime_pair_bound (a:=1) (c:=(h:ℤ)) (X:=N)
    le_rfl (by omega) (by simp) hN
  have E : pairs N h = (Icc 1 N).filter (fun q : ℕ =>
      q.Prime ∧ 0 < (1:ℤ) * q + h ∧ ((1:ℤ)*q + h).toNat.Prime) := by
    ext q
    simp only [pairs,seg,mem_filter,one_mul, ← Nat.cast_add,Int.toNat_natCast]
    simp [show 0 < (q:ℤ)+h by omega]
  rw [E]
  simpa only [ratio, Int.natAbs_natCast, Nat.cast_one, one_mul] using b

theorem estimates_exist : ∃ C, Estimates C := by
  exact ⟨603000001, by
    constructor
    · norm_num
    · exact energy_eventually pairs_le GreedySieve.sum_totient_ratio_sq_le
    · exact uniform_mass⟩

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section

/-- A convenient form of Cauchy for the counting steps. -/
lemma sq_total {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

lemma inject_sum {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (i : α → β) {f : α → ℝ} {g : β → ℝ}
    (hm : ∀ x ∈ s, i x ∈ t) (hi : ∀ x ∈ s, ∀ y ∈ s, i x = i y → x = y)
    (hl : ∀ x ∈ s, f x ≤ g (i x)) (hp : ∀ x ∈ t, 0 ≤ g x) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  have sub : s.image i ⊆ t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hm x hx
  calc
    _ ≤ ∑ x ∈ s, g (i x) := sum_le_sum hl
    _ = ∑ y ∈ s.image i, g y := (sum_image (fun x hx y hy e => hi x hx y hy e)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun x h _ => hp x h)

lemma sum_sym {s : Finset ℕ} {F : ℕ → ℕ → ℝ}
    (sym : ∀ i j, F i j = F j i) (pos : ∀ i j, 0 ≤ F i j) :
    ∑ i ∈ s, ∑ j ∈ s, F i j ≤
      2 * ∑ i ∈ s, ∑ j ∈ s with i ≤ j, F i j := by
  let H (i j : ℕ) := if i ≤ j then F i j else 0
  have h (i j : ℕ) : F i j ≤ H i j + H j i := by
    unfold H
    rcases lt_trichotomy i j with h|h|h
    · simp [h.le,not_le.mpr h]
    · subst j; simp [pos]
    · simp [h.le,not_le.mpr h,sym j i]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (H i j + H j i) := sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun i j => H j i)]
      simp only [sum_filter, H, two_mul]

lemma corr_shift {t N : ℕ} {Y : Finset ℕ}
    (hy : ∀ y ∈ Y, 1 ≤ y ∧ t+y ≤ N) {i j : ℕ} (hi : i ≤ t) (hij : i ≤ j) :
    ∑ y ∈ Y, w (i+y) * w (j+y) ≤ corr w N (j-i) := by
  refine inject_sum (fun y => i+y) (g:=fun z => w z * w (z+(j-i))) ?_ ?_ ?_ ?_
  · intro y h
    rw [mem_seg]
    have := hy y h
    omega
  · intros; omega
  · intro y _
    rw [show i+y+(j-i)=j+y by omega]
  · exact fun _ _ => mul_nonneg (w_nonneg _) (w_nonneg _)

/-- Weighted prime neighbors of shifts in the support of f. -/
def edges (f : ℕ → ℝ) (t : ℕ) (Y : Finset ℕ) :=
  ∑ i ∈ seg t, f i * ∑ y ∈ Y, w (i+y)

lemma edges_nonneg {t : ℕ} {Y : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ edges f t Y :=
  sum_nonneg fun _ _ => mul_nonneg (hf _) (sum_nonneg fun _ _ => w_nonneg _)

lemma edges_sq {t N : ℕ} {Y : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hy : ∀ y ∈ Y, 1 ≤ y ∧ t+y ≤ N) :
    (edges f t Y)^2 ≤ (Y.card:ℝ) * (2 * ∑ h ∈ Icc 0 t, corr f t h * corr w N h) := by
  let V (y : ℕ) := ∑ i ∈ seg t, f i * w (i+y)
  let F (i j : ℕ) := (f i * f j) * ∑ y ∈ Y, w (i+y) * w (j+y)
  have E : edges f t Y = ∑ y ∈ Y, V y := by
    unfold edges V
    simp only [mul_sum]
    rw [sum_comm]
  have hF : ∑ y ∈ Y, (V y)^2 = ∑ i ∈ seg t, ∑ j ∈ seg t, F i j := by
    unfold V F
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => sum_congr rfl fun y _ => by ring)
  have H : (∑ i ∈ seg t, ∑ j ∈ seg t with i ≤ j, F i j) ≤
      ∑ h ∈ Icc 0 t, corr f t h * corr w N h := by
    simp only [corr, sum_mul]
    rw [sum_comm (s:=Icc 0 t)]
    refine sum_le_sum fun i hi => ?_
    refine inject_sum (fun j => j-i) ?_ ?_ ?_ ?_
    · simp only [mem_filter,mem_seg,mem_Icc]; omega
    · simp only [mem_filter]; intros; omega
    · intro j hj
      have hij := (mem_filter.mp hj).2
      rw [Nat.add_sub_of_le hij]
      exact mul_le_mul_of_nonneg_left (corr_shift hy (mem_seg.mp hi).2 hij) (mul_nonneg (hf _) (hf _))
    · exact fun _ _ => mul_nonneg (mul_nonneg (hf _) (hf _)) (corr_nonneg w_nonneg _ _)
  rw [E]
  refine (sq_total Y V).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [hF]
  refine (sum_sym (F:=F) ?_ ?_).trans (mul_le_mul_of_nonneg_left H (by norm_num))
  · intro i j
    unfold F
    rw [mul_comm (f i),show (∑ y ∈ Y, w (i+y)*w (j+y)) = ∑ y ∈ Y, w (j+y)*w (i+y)
      from sum_congr rfl fun _ _ => mul_comm _ _]
  · exact fun _ _ => mul_nonneg (mul_nonneg (hf _) (hf _))
      (sum_nonneg fun _ _ => mul_nonneg (w_nonneg _) (w_nonneg _))

lemma edges_four {t N : ℕ} {Y : Finset ℕ} {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hy : ∀ y ∈ Y, 1 ≤ y ∧ t+y ≤ N) (he : Energy C t N) :
    (edges f t Y)^4 ≤ 4 * (Y.card:ℝ)^2 * (∑ h ∈ Icc 0 t, corr f t h ^ 2) *
      (C * t * (N:ℝ)^2) := by
  have H := pow_le_pow_left₀ (sq_nonneg _) (edges_sq hf hy) 2
  rw [← pow_mul] at H
  refine H.trans ?_
  rw [mul_pow, mul_pow]
  have g := (sum_mul_sq_le_sq_mul_sq (Icc 0 t) (corr f t) (corr w N)).trans
    (mul_le_mul_of_nonneg_left he (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ (Y.card:ℝ)^2 * (2^2 * ((∑ h ∈ Icc 0 t, corr f t h ^ 2) * (C*t*(N:ℝ)^2))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


def hit (S : Finset ℕ) (i : ℕ) : ℝ := if i ∈ S then 1 else 0

lemma hit_nonneg (S : Finset ℕ) (i : ℕ) : 0 ≤ hit S i := by
  unfold hit; split <;> norm_num

lemma hit_sum {S Z : Finset ℕ} (h : S ⊆ Z) :
    ∑ i ∈ Z, hit S i = (S.card:ℝ) := by
  have e : Z.filter (· ∈ S) = S := by ext; simp; exact fun a => h a
  simp only [hit,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]

lemma hit_map {S Z : Finset ℕ} {g : ℕ → ℕ} (hg : Function.Injective g) :
    ∑ i ∈ Z, hit S (g i) ≤ (S.card:ℝ) := by
  unfold hit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card_of_injOn g (fun i hi => (mem_filter.mp hi).2) hg.injOn)

lemma hit_squares {S : Finset ℕ} {t : ℕ} (hS : S ⊆ seg t) :
    ∑ h ∈ Icc 0 t, corr (hit S) t h ^ 2 ≤ (S.card:ℝ)^3 := by
  have hc (h : ℕ) : corr (hit S) t h ≤ S.card := by
    rw [← hit_sum hS]
    refine sum_le_sum fun i _ => mul_le_of_le_one_right (hit_nonneg _ _) ?_
    unfold hit; split <;> norm_num
  calc
    _ ≤ ∑ h ∈ Icc 0 t, (S.card : ℝ) * corr (hit S) t h := by
      refine sum_le_sum fun h _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hc h) (corr_nonneg (hit_nonneg _) _ _)
    _ ≤ (S.card:ℝ) * ∑ i ∈ seg t, hit S i * S.card := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold corr
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hit_map (g:=fun j => i+j)
        (by intro a b h; exact Nat.add_left_cancel h)) (hit_nonneg _ _)
    _ = _ := by rw [← sum_mul,hit_sum hS]; ring

variable {C : ℝ}

lemma covered_mass {t : ℕ} {S U : Finset ℕ} (hS : S ⊆ seg (2*t))
    (hm : ∀ x ≤ 2*t, (1-1/2) * (t:ℝ) ≤ ∑ i ∈ seg t, w (x+i))
    (cov : ∀ x ∈ S, ∀ y ∈ seg t, (x+y).Prime → y ∈ U) :
    (S.card:ℝ) * t / 2 ≤ edges (hit S) (2*t) U := by
  have e : (seg (2*t)).filter (· ∈ S) = S := by ext; simp; exact fun a => mem_seg.mp (hS a)
  unfold edges hit
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,e]
  calc
    _ = ∑ _i ∈ S, (1-1/2)*(t:ℝ) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      refine sum_le_sum fun x hx => (hm x (mem_seg.mp (hS hx)).2).trans ?_
      have se : ((seg t).filter (fun y => (x+y).Prime)) ⊆ U := by
        intro y hy
        exact cov x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg se (f:=fun y => w (x+y))
        (fun _ _ _ => w_nonneg _))
      rw [sum_filter]
      refine sum_le_sum fun i _ => ?_
      split
      · exact le_rfl
      · rename_i h; exact le_of_eq (w_zero h)

lemma quartic_cover {x t u : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hc : 0 ≤ C)
    (h : (x*t/2)^4 ≤ 4*u^2*x^3*(C*(2*t)*(3*t)^2)) :
    x*t ≤ 1152*C*u^2 := by
  rcases hx.eq_or_lt with z|p
  · rw [← z, zero_mul]; positivity
  apply le_of_mul_le_mul_left _ (show 0 < x^3*t^3 by positivity)
  linear_combination 16*h

/-- If the prime neighbors up to t of every x in S have already been used,
the supply of such x up to 2t is small. -/
lemma Estimates.cover (A : Estimates C) :
    ∀ᶠ t : ℕ in atTop, ∀ S U : Finset ℕ, S ⊆ seg (2*t) → U ⊆ seg t →
      (∀ x ∈ S, ∀ y ∈ seg t, (x+y).Prime → y ∈ U) →
      (S.card:ℝ)*t ≤ 1152*C*(U.card:ℝ)^2 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp A.bounds
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop 1,
    A.mass 2 (1/2) (by norm_num)] with t hat ht hm S U hS hU cov
  have e := ha (2*t) (by omega) (3*t) (by omega) (by nlinarith)
  have E := edges_four (hit_nonneg S) (Y:=U) (by
    intro y hy
    have := mem_seg.mp (hU hy)
    omega) e
  have hc := A.pos
  have b := covered_mass hS (fun x hx => (hm x hx).1) cov
  have g := (pow_le_pow_left₀ (by positivity) b 4).trans E
  refine quartic_cover (Nat.cast_nonneg _) (by positivity) hc.le (g.trans ?_)
  push_cast
  have := hit_squares hS
  gcongr

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


/-- An injective sequence in which every unused prime-sum option bounds
the next term. No restriction on additional options is imposed. -/
structure Route where
  val : ℕ → ℕ
  inj : Function.Injective val
  pos : ∀ i, 1 ≤ val i
  greed : ∀ i y, 1 ≤ y → y < val (i+1) → (val i + y).Prime → ∃ j ≤ i, val j = y

namespace Route

variable (s : Route)

def Seen (x : ℕ) : Prop := ∃ i, s.val i = x

open Classical

def visits (t : ℕ) := (seg t).filter s.Seen

@[simp] lemma mem_visits {t x : ℕ} : x ∈ s.visits t ↔ x ∈ seg t ∧ s.Seen x :=
  mem_filter

lemma visits_le (t : ℕ) : (s.visits t).card ≤ t :=
  (card_le_card (filter_subset _ _)).trans (card_seg t).le

/-- All visited numbers that could precede a value at most t lie in this
one exceptional set, simultaneously for all skipped options up to t. -/
def exc (t : ℕ) := (seg t).image (fun y => s.val (Function.invFun s.val y - 1))

lemma exc_le (t : ℕ) : (s.exc t).card ≤ t := card_image_le.trans (card_seg t).le

lemma in_exc {t i : ℕ} (h : s.val (i+1) ≤ t) : s.val i ∈ s.exc t := by
  refine mem_image.mpr ⟨s.val (i+1), mem_seg.mpr ⟨s.pos _,h⟩,?_⟩
  rw [Function.leftInverse_invFun s.inj]
  simp

lemma force {x y t : ℕ} (hx : s.Seen x) (h : x ∉ s.exc t)
    (hy : y ∈ seg t) (hp : (x+y).Prime) : s.Seen y := by
  obtain ⟨i,rfl⟩ := hx
  have : t < s.val (i+1) := lt_of_not_ge (fun h' => h (s.in_exc h'))
  obtain ⟨hy1,hyt⟩ := mem_seg.mp hy
  obtain ⟨j,_,e⟩ := s.greed i y hy1 (by omega) hp
  exact ⟨j,e⟩

def high (T t : ℕ) := (range T).filter (fun i => t < s.val i)

@[simp] lemma high_iff {i T t : ℕ} : i ∈ s.high T t ↔ i < T ∧ t < s.val i := by
  simp [high]

variable {C : ℝ}

lemma high_step (A : Estimates C) :
    ∀ᶠ t : ℕ in atTop, ∀ T : ℕ, ((s.high T t).card:ℝ)*t ≤
      1152*C*(T:ℝ)^2 + (s.high T (2*t)).card*t := by
  classical
  filter_upwards [A.cover, eventually_ge_atTop (s.val 0)] with t cov h0 T
  let U := seg t ∩ (range T).image s.val
  let S := (seg (2*t)).filter (fun x => ∃ i < T, s.val i = x ∧ t < s.val (i+1))
  have uc : U.card ≤ T :=
    (card_le_card inter_subset_right).trans (card_image_le.trans (card_range T).le)
  have c := cov S U (filter_subset _ _) inter_subset_left (by
    intro x hx y hy hp
    obtain ⟨_,i,hi,rfl,hn⟩ := mem_filter.mp hx
    obtain ⟨hy1,hyt⟩ := mem_seg.mp hy
    obtain ⟨j,hj,e⟩ := s.greed i y hy1 (by omega) hp
    exact mem_inter.mpr ⟨hy,mem_image.mpr ⟨j,mem_range.mpr (by omega),e⟩⟩)
  have cnt : (s.high T t).card ≤ S.card + (s.high T (2*t)).card := by
    have b : (s.high T t).card ≤ (S ∪ (s.high T (2*t)).image s.val).card := by
      refine card_le_card_of_injOn (fun i => s.val (i-1)) ?_ ?_
      · intro i hi
        obtain ⟨hiT,hi'⟩ := (s.high_iff).mp hi
        cases i with
        | zero => omega
        | succ i =>
          simp only [SetLike.mem_coe,Nat.succ_sub_one, mem_union]
          rcases le_or_gt (s.val i) (2*t) with e|e
          · exact Or.inl (mem_filter.mpr ⟨mem_seg.mpr ⟨s.pos _,e⟩,i,by omega,rfl,hi'⟩)
          · exact Or.inr (mem_image.mpr ⟨i,s.high_iff.mpr ⟨by omega,e⟩,rfl⟩)
      · intro i hi j hj he
        have eq : i-1 = j-1 := s.inj he
        obtain ⟨_,a⟩ := s.high_iff.mp hi
        obtain ⟨_,b⟩ := s.high_iff.mp hj
        have : i ≠ 0 := by rintro rfl; omega
        have : j ≠ 0 := by rintro rfl; omega
        omega
    refine b.trans ((card_union_le _ _).trans ?_)
    rw [card_image_of_injective _ s.inj]
  have hc := A.pos
  calc
    _ ≤ ((S.card:ℝ) + (s.high T (2*t)).card)*t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [add_mul]
      refine add_le_add (c.trans ?_) le_rfl
      gcongr

lemma high_le (A : Estimates C) :
    ∀ᶠ t : ℕ in atTop, ∀ T : ℕ, ((s.high T t).card:ℝ)*t ≤ 2304*C*(T:ℝ)^2 := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (s.high_step A)
  have hc := A.pos
  have b (d : ℕ) : ∀ t T : ℕ, u ≤ t → 1 ≤ t → (range T).sup s.val ≤ t+d →
      ((s.high T t).card:ℝ)*t ≤ 2304*C*(T:ℝ)^2 := by
    induction d with
    | zero =>
      intro t T _ _ h
      have e : s.high T t = ∅ := by
        ext i
        simp only [high_iff,notMem_empty,iff_false]
        intro ⟨hi,ht⟩
        have := le_sup (f:=s.val) (mem_range.mpr hi)
        omega
      rw [e,card_empty,Nat.cast_zero,zero_mul]
      positivity
    | succ d ih =>
      intro t T ht ht' h
      have g := ih (2*t) T (by omega) (by omega) (by omega)
      push_cast at g
      linarith only [g, hu t ht T]
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop 1] with t ht ht' T
  exact b ((range T).sup s.val) t T ht ht' (by omega)

lemma high_add_visits (T t : ℕ) : T ≤ (s.high T t).card + (s.visits t).card := by
  have b : ((range T) \ s.high T t).card ≤ (s.visits t).card := by
    refine card_le_card_of_injOn s.val ?_ s.inj.injOn
    intro i hi
    obtain ⟨hi,hl⟩ := mem_sdiff.mp hi
    have h : s.val i ≤ t := le_of_not_gt (fun h => hl (s.high_iff.mpr ⟨mem_range.mp hi,h⟩))
    exact s.mem_visits.mpr ⟨mem_seg.mpr ⟨s.pos _,h⟩,i,rfl⟩
  have e := card_le_card_sdiff_add_card (s:=range T) (t:=s.high T t)
  rw [card_range] at e
  omega

end Route

lemma div_scale {K u V : ℕ} (hk : 0 < K) (hu : 1 ≤ u) (hv : u*K ≤ V) :
    u ≤ V/K ∧ (V/K)*K ≤ V ∧ V ≤ 2*(V/K)*K := by
  have e := (Nat.le_div_iff_mul_le hk).mpr hv
  refine ⟨e,Nat.div_mul_le_self V K,?_⟩
  have b := Nat.lt_mul_div_succ V hk
  rw [mul_comm K] at b
  exact (le_of_lt b).trans (Nat.mul_le_mul_right _ (by omega))

lemma Route.visits_dense {C : ℝ} (s : Route) (A : Estimates C) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℕ in atTop, a*t ≤ (s.visits t).card := by
  obtain ⟨K,hk⟩ := exists_nat_gt (4608*C)
  have hc := A.pos
  have hp : 0 < K := by exact_mod_cast (show (0:ℝ) < K by linarith)
  obtain ⟨u,hu⟩ := eventually_atTop.mp (s.high_le A)
  refine ⟨1/(4*K),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((u+1)*K)] with t ht
  let T := t / K
  obtain ⟨hT,hl,hr⟩ := div_scale hp (by omega : 1 ≤ u+1) ht
  have ht' : u ≤ t := by
    have := Nat.mul_le_mul_left (u+1) hp
    omega
  have ht0 : 0 < (T:ℝ) := by exact_mod_cast (show 0 < t/K by omega)
  have h1 : (T:ℝ)*K ≤ t := by exact_mod_cast hl
  have h2 : (t:ℝ) ≤ 2*T*(K:ℝ) := by exact_mod_cast hr
  have h3 : (T:ℝ) ≤ (s.high T t).card + (s.visits t).card := by
    exact_mod_cast s.high_add_visits T t
  have h4 : ((s.high T t).card:ℝ)*((T:ℝ)*K) ≤ 2304*C*(T:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans (hu t ht' T)
  have h5 : 2*((s.high T t).card:ℝ) ≤ T := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<T*K by positivity)
    linarith only [h4,mul_le_mul_of_nonneg_right hk.le (sq_nonneg (T:ℝ))]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h2,mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg K : (0:ℝ) ≤ K),
    mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg K : (0:ℝ) ≤ K)]

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


namespace Route

variable (s : Route)

def Skip (x : ℕ) := 1 ≤ x ∧ ¬ s.Seen x

lemma reflect_skip {m p : ℕ} (hm : s.Skip m) (hp : p.Prime)
    (hb : m + (s.exc m).sup id < p) : s.Skip (p-m) := by
  have he : p-m ∉ s.exc m := by
    intro h
    have : p-m ≤ (s.exc m).sup id := le_sup (f:=id) h
    omega
  refine ⟨by omega, fun h => hm.2 (s.force h he (mem_seg.mpr ⟨hm.1,le_rfl⟩) ?_)⟩
  rwa [Nat.sub_add_cancel (by omega)]

variable {q : ℕ} [NeZero q]

def Gap (a : ZMod q) := ∃ m, s.Skip m ∧ (m:ZMod q) = a

lemma reflect_residue {a b : ZMod q} (h : s.Gap a) (hb : IsUnit b) :
    s.Gap (b-a) := by
  obtain ⟨m,hm,rfl⟩ := h
  obtain ⟨p,hp,pr,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hb (m + (s.exc m).sup id)
  refine ⟨p-m,s.reflect_skip hm pr hp,?_⟩
  rw [Nat.cast_sub (by omega),eq]

lemma gap_step {a : ZMod q} (h : s.Gap a) : s.Gap (a+2) := by
  have h' := s.reflect_residue h (isUnit_one.neg : IsUnit (-1 : ZMod q))
  have h'' := s.reflect_residue h' (isUnit_one : IsUnit (1 : ZMod q))
  rwa [show (1:ZMod q)-(-1-a)=a+2 by ring] at h''

lemma gap_even {a : ZMod q} (h : s.Gap a) (k : ℕ) : s.Gap (a+2*(k:ZMod q)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    push_cast
    rw [show a+2*((k:ZMod q)+1) = (a+2*(k:ZMod q))+2 by ring]
    exact s.gap_step ih

/-- Reflections at primes in the two classes ±1 suffice, even for an even modulus. -/
lemma every_gap {m : ℕ} (hm : s.Skip m) (r : ZMod q) : s.Gap r := by
  have h : s.Gap (m : ZMod q) := ⟨m,hm,rfl⟩
  obtain ⟨k,hk⟩ := ZMod.natCast_zmod_surjective (r-(m:ZMod q))
  rw [← sub_add_cancel r (m:ZMod q), ← hk]
  rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj,Nat.cast_add,show (j:ZMod q)+(j:ZMod q)+(m:ZMod q) = (m:ZMod q)+2*(j:ZMod q) by ring]
    exact s.gap_even h j
  · have g := s.reflect_residue h (isUnit_one : IsUnit (1:ZMod q))
    have g' := s.gap_even g (m+j)
    rw [hj]
    push_cast at g' ⊢
    convert g' using 1
    ring

lemma finite_gaps {m : ℕ} (hm : s.Skip m) (q : ℕ) [NeZero q] :
    ∃ M : Finset ℕ, (∀ x ∈ M, s.Skip x) ∧
      ∀ r : ZMod q, ∃ x ∈ M, (x:ZMod q) = r := by
  choose f hf eq using (fun r : ZMod q => (show ∃ x, s.Skip x ∧ (x:ZMod q)=r from s.every_gap hm r))
  refine ⟨univ.image f,?_,fun r => ⟨f r,mem_image_of_mem _ (mem_univ _),eq r⟩⟩
  intro x hx
  obtain ⟨r,_,rfl⟩ := mem_image.mp hx
  exact hf r

end Route

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


def wt (S : Finset ℕ) : ℝ := ∑ i ∈ S, w i

lemma wt_nonneg (S : Finset ℕ) : 0 ≤ wt S := sum_nonneg fun _ _ => w_nonneg _

lemma wt_mono {S T : Finset ℕ} (h : S ⊆ T) : wt S ≤ wt T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => w_nonneg _)

lemma wt_seg {C : ℝ} (A : Estimates C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, (1-ε)*t ≤ wt (seg t) ∧ wt (seg t) ≤ (1+ε)*t := by
  filter_upwards [A.mass 0 ε he] with t h
  simpa only [zero_add, wt] using h 0 (by simp)

lemma wt_split {t V : ℕ} (h : t ≤ V) : wt (seg V) = wt (seg t) + wt (Ioc t V) := by
  have e (n : ℕ) : seg n = Ioc 0 n := by ext; simp only [mem_seg,mem_Ioc]; omega
  rw [wt,wt,wt,e,e,sum_Ioc_consecutive _ (Nat.zero_le _) h]

def tailw (R i : ℕ) := if R < i then w i else (0:ℝ)

lemma tailw_nonneg (R i : ℕ) : 0 ≤ tailw R i := by
  unfold tailw
  split
  · exact w_nonneg _
  · exact le_rfl

lemma tailw_le (R i : ℕ) : tailw R i ≤ w i := by
  unfold tailw
  split
  · exact le_rfl
  · exact w_nonneg _

lemma tailw_sq (R t h : ℕ) : corr (tailw R) t h ^ 2 ≤ corr w t h ^ 2 := by
  apply pow_le_pow_left₀ (corr_nonneg (tailw_nonneg R) _ _)
  exact sum_le_sum fun i _ => mul_le_mul (tailw_le _ _) (tailw_le _ _) (tailw_nonneg _ _) (w_nonneg _)

lemma difference_edges {R t V : ℕ} {Y : Finset ℕ}
    (hy : ∀ p ∈ Ioc R t, p.Prime → ∀ r ∈ Ioc t V, r.Prime → r-p ∈ Y) :
    wt (Ioc R t) * wt (Ioc t V) ≤ edges (tailw R) t Y := by
  have e : (seg t).filter (R < ·) = Ioc R t := by
    ext; simp only [mem_seg,mem_filter,mem_Ioc]; omega
  unfold edges tailw
  simp only [ite_mul,zero_mul,← sum_filter,e]
  rw [wt,sum_mul]
  refine sum_le_sum fun p hp => ?_
  by_cases h : p.Prime
  · apply mul_le_mul_of_nonneg_left _ (w_nonneg _)
    have eq : wt (Ioc t V) = ∑ r ∈ (Ioc t V).filter Nat.Prime, w r := by
      rw [wt,sum_filter]
      refine sum_congr rfl fun r _ => ?_
      split
      · rfl
      · rename_i hn; exact w_zero hn
    rw [eq]
    have hp' := (mem_Ioc.mp hp).2
    refine inject_sum (fun r => r-p) ?_ ?_ ?_ (fun _ _ => w_nonneg _)
    · intro r hr
      exact hy p hp h r (mem_filter.mp hr).1 (mem_filter.mp hr).2
    · simp only [mem_filter,mem_Ioc]; intros; omega
    · intro r hr
      have := (mem_Ioc.mp (mem_filter.mp hr).1).1
      rw [Nat.add_sub_of_le (by omega)]
  · simp [w_zero h]

lemma quartic_diff {C y v t : ℝ} (hc : 0 < C) (hy : 0 ≤ y) (hv : 0 < v) (ht : 0 < t)
    (h : (t*v/4)^4 ≤ 4*y^2*(C*t*t^2)*(C*t*(2*v)^2)) :
    v ≤ 64*C*y := by
  have h' : v^2 ≤ (64*C*y)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < t^4*v^2 by positivity)
    linear_combination 256*h
  exact le_of_sq_le_sq h' (by positivity)

lemma difference_count {C : ℝ} (A : Estimates C) {R t V : ℕ} {Y : Finset ℕ}
    (ht : 0 < t) (hv : 0 < V) (h1 : (t:ℝ)/2 ≤ wt (Ioc R t)) (h2 : (V:ℝ)/2 ≤ wt (Ioc t V))
    (e : Energy C t t) (e' : Energy C t (2*V)) (h : t ≤ V)
    (hY : Y ⊆ seg V)
    (hy : ∀ p ∈ Ioc R t, p.Prime → ∀ r ∈ Ioc t V, r.Prime → r-p ∈ Y) :
    (V:ℝ) ≤ 64*C*Y.card := by
  have l : (t:ℝ)*V/4 ≤ edges (tailw R) t Y := by
    rw [show (t:ℝ)*V/4 = (t:ℝ)/2*((V:ℝ)/2) by ring]
    exact (mul_le_mul h1 h2 (by positivity) (wt_nonneg _)).trans (difference_edges hy)
  have b := edges_four (Y:=Y) (tailw_nonneg R) (by
    intro y hy'
    have := mem_seg.mp (hY hy')
    omega) e'
  have E := (sum_le_sum fun i (_ : i ∈ Icc 0 t) => tailw_sq R t i).trans e
  have hc := A.pos
  refine quartic_diff hc (Nat.cast_nonneg _) (by positivity) (by positivity)
    ((pow_le_pow_left₀ (by positivity) l 4).trans (b.trans ?_))
  push_cast
  gcongr


lemma many_differences {C : ℝ} (A : Estimates C) (R : ℕ)
    {K : ℕ} (hk : 8 ≤ K) : ∀ᶠ V : ℕ in atTop, ∀ Y ⊆ seg V,
      (∀ p ∈ Ioc R (V/K), p.Prime → ∀ r ∈ Ioc (V/K) V, r.Prime → r-p ∈ Y) →
      (V:ℝ) ≤ 64*C*Y.card := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (A.bounds.and (wt_seg A (by norm_num : (0:ℝ)<1/4)))
  obtain ⟨w0,hw⟩ := exists_nat_gt (4*wt (seg R))
  let a := 1+4*K+R+u+w0
  filter_upwards [eventually_ge_atTop (a*K)] with V hV Y hy p
  let t := V/K
  obtain ⟨ht,lt,gt⟩ := div_scale (by omega : 0 < K) (by unfold a; omega : 1 ≤ a) hV
  change a ≤ t at ht
  change t*K ≤ V at lt
  change V ≤ 2*t*K at gt
  have e8 := (Nat.mul_le_mul_left t hk).trans lt
  have tV : t ≤ V := by omega
  have ht0 : 0 < t := by unfold a at ht; omega
  have tu : u ≤ t := by unfold a at ht; omega
  obtain ⟨b,lo,hi⟩ := hu t tu
  have vlo := (hu V (tu.trans tV)).2.1
  have h1 : (t:ℝ)/2 ≤ wt (Ioc R t) := by
    have h' : (w0:ℝ) ≤ t := by exact_mod_cast (show w0 ≤ t by unfold a at ht; omega)
    linarith only [h', hw, lo, wt_split (by unfold a at ht; omega : R ≤ t)]
  have h2 : (V:ℝ)/2 ≤ wt (Ioc t V) := by
    have h' : (t:ℝ)*8 ≤ V := by exact_mod_cast e8
    linarith only [h', vlo, hi, wt_split tV]
  have V2 : 2*V ≤ t^2 := by
    calc
      _ ≤ 2*(2*t*K) := by omega
      _ = t*(4*K) := by ring
      _ ≤ t*t := Nat.mul_le_mul_left _ (by unfold a at ht; omega)
      _ = _ := (sq t).symm
  exact difference_count A ht0 (by omega) h1 h2 (b t le_rfl (by omega))
    (b (2*V) (by omega) V2) tV hy p

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


namespace Route

open Classical

variable (s : Route) {q : ℕ}

def holes (a : ZMod q) (V : ℕ) : Finset ℕ :=
  (seg V).filter (fun x => ¬s.Seen x ∧ (x:ZMod q) = a)

@[simp] lemma mem_holes {a : ZMod q} {x V : ℕ} :
    x ∈ s.holes a V ↔ x ∈ seg V ∧ ¬s.Seen x ∧ (x:ZMod q) = a := mem_filter

/-- Prime differences give a large set of forced holes, up to one shared
exceptional set. Both primes are ordinary primes in unrestricted intervals. -/
lemma gaps_bound {C : ℝ} (A : Estimates C) {M : Finset ℕ} (hM : ∀ x ∈ M, s.Skip x)
    (hc : ∀ a : ZMod q, ∃ x ∈ M, (x:ZMod q) = a)
    {K : ℕ} (hk : 8 ≤ K) :
    ∀ᶠ V : ℕ in atTop, ∀ a : ZMod q,
      (V:ℝ) ≤ 64*C*M.card*((s.holes a V).card + ((V/K : ℕ):ℝ)) := by
  let R := M.sup (fun x => x + (s.exc x).sup id)
  filter_upwards [many_differences A R hk] with V hV a
  let t := V/K
  let B := s.holes a V ∪ s.exc t
  let Y := seg V ∩ (M ×ˢ B).image (fun e => e.2-e.1)
  have h : (V:ℝ) ≤ 64*C*Y.card := by
    apply hV Y inter_subset_left
    intro p hp pr r hr pr'
    obtain ⟨hp1,hp2⟩ := mem_Ioc.mp hp
    obtain ⟨hr1,hr2⟩ := mem_Ioc.mp hr
    obtain ⟨m,hm,hm'⟩ := hc (a-((r-p:ℕ):ZMod q))
    have hb : m + (s.exc m).sup id < p :=
      lt_of_le_of_lt (le_sup (f:=fun x => x+(s.exc x).sup id) hm) hp1
    have hu := s.reflect_skip (hM m hm) pr hb
    have hmem : r-p+m ∈ B := by
      by_cases hx : r-p+m ∈ s.exc t
      · exact mem_union_right _ hx
      apply mem_union_left
      apply s.mem_holes.mpr
      refine ⟨mem_seg.mpr ⟨by omega,by omega⟩,?_,?_⟩
      · intro seen
        refine hu.2 (s.force seen hx (mem_seg.mpr ⟨hu.1,by unfold t; omega⟩) ?_)
        rwa [show r-p+m+(p-m) = r by omega]
      · rw [Nat.cast_add,hm',add_sub_cancel]
    exact mem_inter.mpr ⟨mem_seg.mpr ⟨by omega,by omega⟩,mem_image.mpr
      ⟨(m,r-p+m),mem_product.mpr ⟨hm,hmem⟩,Nat.add_sub_cancel _ _⟩⟩
  have b : Y.card ≤ M.card*((s.holes a V).card+t) := by
    refine (card_le_card inter_subset_right).trans (card_image_le.trans ?_)
    rw [card_product]
    exact Nat.mul_le_mul_left _ ((card_union_le _ _).trans (Nat.add_le_add_left (s.exc_le t) _))
  refine h.trans ?_
  rw [mul_assoc (64*C)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) (mul_nonneg (by norm_num) A.pos.le)

lemma holes_dense {C : ℝ} (A : Estimates C) {m : ℕ} (hm : s.Skip m)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ V : ℕ in atTop, ∀ a : ZMod q,
      b*V ≤ (s.holes a V).card := by
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨M,hM,hc⟩ := s.finite_gaps hm q
  obtain ⟨x,hx,_⟩ := hc 0
  have hpos : 0 < M.card := card_pos.mpr ⟨x,hx⟩
  have cp := A.pos
  let D := 64*C*M.card
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨K,hk⟩ := exists_nat_gt (8+2*D)
  have h8 : 8 ≤ K := by exact_mod_cast (show (8:ℝ) ≤ K by linarith)
  refine ⟨1/(2*D),by positivity,?_⟩
  filter_upwards [s.gaps_bound A hM hc h8] with V hV a
  have h1 : (V:ℝ) ≤ D*((s.holes a V).card + ((V/K:ℕ):ℝ)) := hV a
  have h2 : 2*D*((V/K:ℕ):ℝ) ≤ V := by
    calc
      _ ≤ (K:ℝ)*((V/K:ℕ):ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast Nat.mul_div_le V K
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [h1,h2]

lemma holes_uniform {C : ℝ} (A : Estimates C) {m : ℕ} (hm : s.Skip m)
    (H : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ V : ℕ in atTop,
      ∀ q, 1 ≤ q → q ≤ H → ∀ a : ZMod q, b*V ≤ (s.holes a V).card := by
  induction H with
  | zero =>
    exact ⟨1,one_pos,Eventually.of_forall fun V q h₁ h₂ => by omega⟩
  | succ H ih =>
    obtain ⟨b,hb,g⟩ := ih
    obtain ⟨c,hc,f⟩ := s.holes_dense A hm (H+1) (by omega)
    refine ⟨min b c,lt_min hb hc,?_⟩
    filter_upwards [g,f] with V hV hV' q h₁ h₂ a
    rcases h₂.eq_or_lt with e|e
    · subst q
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans (hV' a)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans
        (hV _ h₁ (by omega) a)

end Route

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


/-- Take a scale near the infimum of the tail of the densities. -/
lemma Route.flat (s : Route) {δ : ℝ} (hd : 0 < δ) {K : ℕ} (hk : 1 ≤ K) (U : ℕ) :
    ∃ u ≥ U, (K:ℝ)*(s.visits (4*u)).card ≤ (s.visits (K*(4*u))).card + δ*(K*(4*u:ℕ):ℕ) := by
  let f (u : ℕ) := ((s.visits (4*u)).card:ℝ) / (4*u:ℕ)
  let S := f '' (Set.Ici (U+1))
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,_,rfl⟩
    unfold f; positivity
  have hne : S.Nonempty := ⟨_,U+1,Set.mem_Ici.mpr le_rfl,rfl⟩
  obtain ⟨_,⟨u,hu,rfl⟩,h⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right _ hd)
  change U+1 ≤ u at hu
  have hk' : U+1 ≤ K*u := hu.trans (by simpa using Nat.mul_le_mul_right u hk)
  have b : f u ≤ f (K*u)+δ :=
    h.le.trans (add_le_add (csInf_le hb (show f (K*u) ∈ S from ⟨K*u,hk',rfl⟩)) le_rfl)
  refine ⟨u,by omega,?_⟩
  unfold f at b
  rw [show 4*(K*u)=K*(4*u) by ring] at b
  have ht : 0 < (4*u:ℕ) := by omega
  have hp : 0 < ((4*u:ℕ):ℝ) := by positivity
  have kp : 0 < (K:ℝ) := by positivity
  rw [Nat.cast_mul K,div_le_iff₀ hp] at b
  rw [Nat.cast_mul K]
  have h' := mul_le_mul_of_nonneg_left b kp.le
  rw [mul_left_comm _ _ ((4*u:ℕ):ℝ)] at h'
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at h'
  exact h'

def shadow (G : Finset ℕ) (t p : ℕ) := (seg t).filter (fun i => p-i ∈ G)

@[simp] lemma mem_shadow {G : Finset ℕ} {t p i : ℕ} :
    i ∈ shadow G t p ↔ i ∈ seg t ∧ p-i ∈ G := mem_filter

lemma shadow_mass {t V : ℕ} {G : Finset ℕ} (hg : ∀ y ∈ G, t ≤ y ∧ y+t ≤ V)
    {δ : ℝ} (hm : ∀ y ≤ V, (1-δ)*(t:ℝ) ≤ ∑ i ∈ seg t, w (y+i)) :
    (G.card:ℝ)*((1-δ)*t) ≤ ∑ p ∈ Ioc t V, w p * (shadow G t p).card := by
  have e (p : ℕ) : (w p * (shadow G t p).card:ℝ) =
      ∑ i ∈ seg t, if p-i ∈ G then w p else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl
  calc
    _ = ∑ _y ∈ G, (1-δ)*(t:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ G, ∑ i ∈ seg t, w (y+i) :=
      sum_le_sum fun y hy => hm y (by have := hg y hy; omega)
    _ ≤ _ := by
      simp only [e]
      rw [sum_comm, sum_comm (s:=Ioc t V)]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi1,hit⟩ := mem_seg.mp hi
      refine inject_sum (fun y => y+i) ?_ ?_ ?_ ?_
      · intro y hy
        have := hg y hy
        rw [mem_Ioc]; omega
      · intro y _ z _; exact Nat.add_right_cancel
      · intro y hy
        simp [hy]
      · intro _ _
        split
        · exact w_nonneg _
        · exact le_rfl

namespace Route

variable (s : Route)

def center (t V : ℕ) := s.visits V \ (s.exc t ∪ seg t ∪ Ioc (V-t) V)

lemma center_le (t V : ℕ) : s.center t V ⊆ s.visits V := sdiff_subset

lemma center_size (t V : ℕ) : (s.visits V).card ≤ (s.center t V).card + 3*t := by
  refine card_le_card_sdiff_add_card.trans (Nat.add_le_add le_rfl ?_)
  have e := card_union_le (s.exc t ∪ seg t) (Ioc (V-t) V)
  have f := card_union_le (s.exc t) (seg t)
  rw [Nat.card_Ioc] at e
  rw [card_seg] at f
  have := s.exc_le t
  omega

lemma center_inner {y t V : ℕ} (hy : y ∈ s.center t V) : t ≤ y ∧ y+t ≤ V := by
  have h := s.mem_visits.mp (s.center_le _ _ hy)
  have := mem_seg.mp h.1
  have b := (mem_sdiff.mp hy).2
  simp only [mem_union,mem_seg,mem_Ioc] at b
  omega

lemma center_shadow {t V p : ℕ} (h : t < p) (hp : p.Prime) :
    shadow (s.center t V) t p ⊆ s.visits t := by
  intro i hi
  obtain ⟨hi,hc⟩ := mem_shadow.mp hi
  obtain ⟨hv,hb⟩ := mem_sdiff.mp hc
  have b : p-i ∉ s.exc t := fun e => hb (mem_union_left _ (mem_union_left _ e))
  have := mem_seg.mp hi
  exact s.mem_visits.mpr ⟨hi,s.force (s.mem_visits.mp hv).2 b hi (by rwa [Nat.sub_add_cancel
    (by omega)])⟩

def lost (G : Finset ℕ) (t p : ℕ) := s.visits t \ shadow G t p

def loss (t V : ℕ) : ℝ := ∑ p ∈ Ioc t V, w p * (s.lost (s.center t V) t p).card

lemma loss_id (t V : ℕ) : s.loss t V +
    (∑ p ∈ Ioc t V, w p * (shadow (s.center t V) t p).card) =
      wt (Ioc t V) * (s.visits t).card := by
  rw [loss, ← sum_add_distrib,wt,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : p.Prime
  · rw [← mul_add,← Nat.cast_add,lost,
      card_sdiff_add_card_eq_card (s.center_shadow (mem_Ioc.mp hp).1 h)]
  · simp [w_zero h]

end Route

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


namespace Route

variable (s : Route)

lemma loss_small {K t : ℕ} {δ : ℝ} (hd : 0 < δ) (hK : 3 ≤ δ*K)
    (h : (K:ℝ)*(s.visits t).card ≤ (s.visits (K*t)).card + δ*(K*t:ℕ))
    (hm : ∀ y ≤ K*t, (1-δ)*(t:ℝ) ≤ ∑ i ∈ seg t, w (y+i))
    (hv : wt (seg (K*t)) ≤ (1+δ)*(K*t:ℕ)) :
    s.loss t (K*t) ≤ 4*δ*(K*t:ℕ)*t := by
  let V := K*t
  let G := s.center t V
  have b := shadow_mass (G:=G) (fun _ hy => s.center_inner hy) hm
  have e := s.loss_id t V
  have r : s.loss t V + (G.card:ℝ)*((1-δ)*t) ≤ wt (seg V)*(s.visits t).card := by
    refine (add_le_add le_rfl b).trans (e.le.trans ?_)
    refine mul_le_mul_of_nonneg_right (wt_mono ?_) (Nat.cast_nonneg _)
    intro i hi
    rw [mem_seg]; have := mem_Ioc.mp hi; omega
  have bV : (s.visits V).card ≤ (G.card:ℝ)+3*t := by exact_mod_cast s.center_size t V
  have eV : (V:ℝ) = K*(t:ℝ) := Nat.cast_mul K t
  have bG : (G.card:ℝ) ≤ V := Nat.cast_le.mpr
    ((card_le_card (s.center_le t V)).trans (s.visits_le V))
  have bt : ((s.visits t).card:ℝ) ≤ t := Nat.cast_le.mpr (s.visits_le t)
  have h1 : (V:ℝ)*(s.visits t).card ≤ (G.card:ℝ)*t + 2*δ*V*t := by
    have b' : 3*(t:ℝ) ≤ δ*V := by
      rw [eV, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
    have a : (K:ℝ)*(s.visits t).card ≤ (G.card:ℝ)+2*δ*V := by
      change (K:ℝ)*(s.visits t).card ≤ (s.visits V).card + δ*V at h
      linarith only [h,bV,b']
    rw [eV] at a ⊢
    linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  change wt (seg V) ≤ (1+δ)*V at hv
  change s.loss t V ≤ 4*δ*V*t
  linarith only [r,h1,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (s.visits t).card : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left bG (show 0 ≤ δ*t by positivity),
    mul_le_mul_of_nonneg_left bt (show 0 ≤ δ*V by positivity)]

def good (t V : ℕ) (η : ℝ) :=
  (Ioc t V).filter (fun p => p.Prime ∧ ((s.lost (s.center t V) t p).card:ℝ) ≤ η*t)

lemma good_heavy {t V : ℕ} (ht : 1 ≤ t) {η : ℝ} (he : 0 < η)
    (h : s.loss t V ≤ η/4*V*t) (hm : 3/4*(V:ℝ) ≤ wt (Ioc t V)) :
    (V:ℝ)/2 ≤ wt (s.good t V η) := by
  have m : wt (Ioc t V)*(η*t) ≤ wt (s.good t V η)*(η*t) + s.loss t V := by
    unfold wt good loss
    rw [sum_filter,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    by_cases hp : p.Prime
    · simp only [hp,true_and]
      split
      · exact le_add_of_nonneg_right (mul_nonneg (w_nonneg p) (Nat.cast_nonneg _))
      · rename_i hn
        rw [zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge hn) (w_nonneg _)
    · simp [hp,w_zero hp]
  apply le_of_mul_le_mul_right _ (show 0 < η*t by positivity)
  linarith only [h,m,mul_le_mul_of_nonneg_right hm (show 0 ≤ η*t by positivity)]

/-- At arbitrarily large scales t = 4u a set of primes with at least
half the full logarithmic mass gives almost identical reflections. -/
lemma good_scales {C : ℝ} (A : Estimates C) {η : ℝ} (he : 0 < η) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ U : ℕ, ∃ u ≥ U, ((K*(4*u):ℕ):ℝ)/2 ≤
      wt (s.good (4*u) (K*(4*u)) η) := by
  let δ := min (η/16) (1/16)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/16 := min_le_right _ _
  obtain ⟨K,hk⟩ := exists_nat_gt (16+3/δ)
  have h16 : 16 ≤ K := by
    exact_mod_cast (show (16:ℝ) ≤ K by linarith [show (0:ℝ)<3/δ by positivity])
  have hK : 3 ≤ δ*K := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (by linarith)
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((wt_seg A hd).and (A.mass K δ hd))
  refine ⟨K,by omega,fun U => ?_⟩
  obtain ⟨u,hu,flat⟩ := s.flat hd (by omega : 1 ≤ K) (U+a+1)
  let t := 4*u
  let V := K*t
  have ht : a ≤ t := by unfold t; omega
  have htV : 16*t ≤ V := Nat.mul_le_mul_right t h16
  obtain ⟨⟨_,hi⟩,hm⟩ := ha t ht
  obtain ⟨lo,hi'⟩ := (ha V (by omega)).1
  have b := s.loss_small hd hK flat (fun y hy => (hm y hy).1) hi'
  refine ⟨u,by omega,s.good_heavy (by omega) he (b.trans ?_) ?_⟩
  · have d : 4*δ ≤ η/4 := by linarith [show δ ≤ η/16 from min_le_left _ _]
    gcongr
  · have hvt : 16*(t:ℝ) ≤ V := by exact_mod_cast htV
    have c := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg t : (0:ℝ) ≤ t)
    have d := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg V : (0:ℝ) ≤ V)
    change 3/4*(V:ℝ) ≤ wt (Ioc t V)
    linarith only [lo,hi,hvt,c,d,wt_split (show t ≤ V by omega),Nat.cast_nonneg t (α:=ℝ)]

end Route

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


open Classical in
/-- Realized differences, including zero. -/
def shifts (P : Finset ℕ) (u : ℕ) :=
  (Icc 0 u).filter (fun h => ∃ p ∈ P, p+h ∈ P)

@[simp] lemma mem_shifts {P : Finset ℕ} {u h : ℕ} :
    h ∈ shifts P u ↔ h ≤ u ∧ ∃ p ∈ P, p+h ∈ P := by
  classical
  simp [shifts]

def box (u p : ℕ) := Ioc p (p+u)

lemma box_size (N u p : ℕ) (h : p ≤ N) :
    ∑ z ∈ seg (N+u), hit (box u p) z = (u:ℝ) := by
  have he : box u p ⊆ seg (N+u) := by
    intro i hi
    rw [mem_seg]
    have := mem_Ioc.mp hi
    omega
  rw [hit_sum he,box,Nat.card_Ioc,Nat.add_sub_cancel_left]

def common (N u p q : ℕ) : ℝ := w p * w q *
  ∑ z ∈ seg (N+u), hit (box u p) z * hit (box u q) z

lemma common_sym (N u p q : ℕ) : common N u p q = common N u q p := by
  unfold common
  simp only [mul_comm (w p), mul_comm (hit (box u p) _)]

lemma common_nonneg (N u p q : ℕ) : 0 ≤ common N u p q :=
  mul_nonneg (mul_nonneg (w_nonneg _) (w_nonneg _))
    (sum_nonneg fun _ _ => mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _))

lemma common_le {N u p q : ℕ} (hp : p ≤ N) : common N u p q ≤ w p * w q * u := by
  unfold common
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (w_nonneg _) (w_nonneg _))
  rw [← box_size N u p hp]
  refine sum_le_sum fun z _ => mul_le_of_le_one_right (hit_nonneg _ _) ?_
  unfold hit; split <;> norm_num

lemma common_zero {N u p q : ℕ} (h : u < q-p) : common N u p q = 0 := by
  unfold common
  rw [show (∑ z ∈ seg (N+u), hit (box u p) z * hit (box u q) z) = 0 from ?_,mul_zero]
  refine sum_eq_zero fun z _ => ?_
  unfold hit box
  simp only [mem_Ioc]
  split_ifs <;> first | omega | norm_num

lemma collide_lower {P : Finset ℕ} {N : ℕ} (hP : P ⊆ seg N) (u : ℕ) :
    (wt P*u)^2 ≤ ((N:ℝ)+u) * (2 * ∑ p ∈ P, ∑ q ∈ P with p ≤ q, common N u p q) := by
  let F (z p : ℕ) := w p * hit (box u p) z
  have e : wt P*u = ∑ z ∈ seg (N+u), ∑ p ∈ P, F z p := by
    rw [sum_comm,wt,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    unfold F
    rw [← mul_sum,box_size N u p (mem_seg.mp (hP hp)).2]
  have f : (∑ z ∈ seg (N+u), (∑ p ∈ P, F z p)^2) =
      ∑ p ∈ P, ∑ q ∈ P, common N u p q := by
    simp only [F,common,sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun z _ => by ring
  rw [e]
  refine (sq_total _ _).trans ?_
  rw [f,card_seg,Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (sum_sym (common_sym N u) (common_nonneg N u)) (by positivity)

lemma collide_upper {P : Finset ℕ} {N : ℕ} (hP : P ⊆ seg N) (u : ℕ) :
    (∑ p ∈ P, ∑ q ∈ P with p ≤ q, common N u p q) ≤
      (∑ h ∈ shifts P u, corr w N h) * u := by
  simp only [corr,sum_mul]
  rw [sum_comm (s:=shifts P u)]
  refine le_trans (b:=∑ p ∈ P, ∑ h ∈ shifts P u, w p * w (p+h) * u) ?_
    (sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (w_nonneg _) (w_nonneg _)) (Nat.cast_nonneg _)))
  refine sum_le_sum fun p hp => ?_
  have e : (∑ q ∈ P with p ≤ q, common N u p q) =
      ∑ q ∈ (P.filter (p ≤ ·)).filter (fun q => q-p ≤ u), common N u p q := by
    rw [sum_filter (s:=P.filter (p ≤ ·))]
    refine sum_congr rfl fun q _ => ?_
    split
    · rfl
    · rename_i hn; exact common_zero (by omega)
  rw [e]
  refine inject_sum (fun q => q-p) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨h,hl⟩ := mem_filter.mp hq
    obtain ⟨hq',hpq⟩ := mem_filter.mp h
    exact mem_shifts.mpr ⟨hl,p,hp,by rwa [Nat.add_sub_of_le hpq]⟩
  · simp only [mem_filter]; intros; omega
  · intro q hq
    have := (mem_filter.mp (mem_filter.mp hq).1).2
    rw [Nat.add_sub_of_le this]
    exact common_le (mem_seg.mp (hP hp)).2
  · exact fun _ _ => mul_nonneg (mul_nonneg (w_nonneg _) (w_nonneg _)) (Nat.cast_nonneg _)


/-- The number of short prime differences is large uniformly in the
ratio of the two scales. Only an upper bound for the second moment is used. -/
lemma shifts_many {u N : ℕ} {C : ℝ} {P : Finset ℕ} (hu : 1 ≤ u) (hun : u ≤ N)
    (hP : P ⊆ seg N) (hw : (N:ℝ)/2 ≤ wt P) (e : Energy C u N) :
    (u:ℝ) ≤ 256*C*(shifts P u).card := by
  have hp : 0 < N := by omega
  let D := shifts P u
  let S := ∑ h ∈ D, corr w N h
  have hs : 0 ≤ S := sum_nonneg fun _ _ => corr_nonneg w_nonneg _ _
  have b : ((N:ℝ)/2*u)^2 ≤ (2*N:ℝ)*(2*(S*u)) := by
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hw
      (Nat.cast_nonneg u : (0:ℝ) ≤ u)) 2).trans ((collide_lower hP u).trans ?_)
    have a : (N:ℝ)+u ≤ 2*N := by linarith only [show (u:ℝ) ≤ N by exact_mod_cast hun]
    exact mul_le_mul a (mul_le_mul_of_nonneg_left (collide_upper hP u) (by norm_num))
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        common_nonneg _ _ _ _)) (by positivity)
  have b' : (N:ℝ)*u ≤ 16*S := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<N*u by positivity)
    linear_combination 4*b
  have e' : S^2 ≤ (D.card:ℝ)*(C*u*(N:ℝ)^2) := by
    refine (sq_total _ _).trans (mul_le_mul_of_nonneg_left (le_trans ?_ e) (Nat.cast_nonneg _))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(N:ℝ)^2*u by positivity)
  change (N:ℝ)^2*u*u ≤ (N:ℝ)^2*u*(256*C*D.card)
  linear_combination pow_le_pow_left₀ (by positivity) b' 2 + 256*e'

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


/-- More pairs than sums, for every list of H translates. -/
structure Crowded (D : Finset ℕ) (H u : ℕ) : Prop where
  bound : ∀ h ∈ D, h ≤ u
  many : 2*u+1 < H*D.card

variable {D : Finset ℕ} {H u : ℕ}

lemma shifts_crowded {N : ℕ} {C : ℝ} {P : Finset ℕ} (hu : 1 ≤ u) (hun : u ≤ N)
    (hP : P ⊆ seg N) (hw : (N:ℝ)/2 ≤ wt P) (e : Energy C u N)
    (hc : 1024*C ≤ H) : Crowded (shifts P u) H u := by
  refine ⟨fun _ h => (mem_shifts.mp h).1,?_⟩
  have b := shifts_many hu hun hP hw e
  have h : 4*u ≤ H*(shifts P u).card := by
    have := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (shifts P u).card : (0:ℝ) ≤ _)
    exact_mod_cast (show 4*(u:ℝ) ≤ (H:ℝ)*(shifts P u).card by linarith only [b,this])
  omega

lemma Crowded.overlap (hc : Crowded D H u) (f : ℕ → ℕ) (hf : ∀ i ∈ seg H, f i ≤ u) :
    ∃ i ∈ seg H, ∃ j ∈ seg H, i < j ∧ ∃ h ∈ D, ∃ k ∈ D, f i+h = f j+k := by
  let g (e : ℕ × ℕ) := f e.1 + e.2
  have a : (Icc 0 (2*u)).card < (seg H ×ˢ D).card := by
    rw [card_product,card_seg,Nat.card_Icc]
    simpa using hc.many
  have b : Set.MapsTo g ↑(seg H ×ˢ D) ↑(Icc 0 (2*u)) := by
    rintro ⟨i,h⟩ hi
    obtain ⟨hi,hh⟩ := mem_product.mp hi
    exact mem_Icc.mpr ⟨Nat.zero_le _,by
      change f i + h ≤ 2*u
      rw [two_mul]
      exact Nat.add_le_add (hf _ hi) (hc.bound _ hh)⟩
  obtain ⟨⟨i,h⟩,hih,⟨j,k⟩,hjk,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to a b
  obtain ⟨hi,hh⟩ := mem_product.mp hih
  obtain ⟨hj,hk⟩ := mem_product.mp hjk
  change f i + h = f j + k at e
  rcases lt_trichotomy i j with h'|h'|h'
  · exact ⟨i,hi,j,hj,h',h,hh,k,hk,e⟩
  · subst j
    exact (ne (Prod.ext rfl (Nat.add_left_cancel e))).elim
  · exact ⟨j,hj,i,hi,h',k,hk,h,hh,e.symm⟩

lemma level_crossing {F : ℕ → ℝ} {d u : ℕ} {x τ : ℝ}
    (h0 : F 0 = 0) (hx : 0 < x)
    (step : ∀ z, z+d ≤ u → F (z+d) ≤ F z + τ)
    (h : ∃ n : ℕ, n*d ≤ u ∧ x ≤ F (n*d)) :
    ∃ z ≤ u, x ≤ F z ∧ F z ≤ x+τ := by
  classical
  have e := Nat.find_spec h
  have p : Nat.find h ≠ 0 := by
    intro ht
    rw [ht,zero_mul,h0] at e
    exact (not_le.mpr hx) e.2
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero p
  have prev := Nat.find_min h (show n < Nat.find h by omega)
  rw [hn,Nat.succ_mul] at e
  refine ⟨n*d+d,e.1,e.2,(step (n*d) e.1).trans (add_le_add (le_of_not_ge ?_) le_rfl)⟩
  exact fun he => prev ⟨by omega,he⟩

/-- If translating by two offsets gives a shared point, the two discrepancy
values are close. A small difference d occurs, so along its multiples one
cannot jump over many levels. Distinct such levels cannot share a point. -/
lemma Crowded.pack (hc : Crowded D H u) (hu : H ≤ u)
    {F : ℕ → ℝ} {τ : ℝ} (ht : 0 < τ) (h0 : F 0 = 0)
    (meet : ∀ x ≤ u, ∀ y ≤ u, ∀ h ∈ D, ∀ k ∈ D, x+h = y+k → F y ≤ F x+τ) :
    ∃ d, 1 ≤ d ∧ d ≤ H ∧ ∀ z ≤ u, d ∣ z → F z ≤ 3*H*τ := by
  obtain ⟨i,hi,j,hj,lt,h,hh,k,hk,e⟩ :=
    hc.overlap id (fun _ hi => (mem_seg.mp hi).2.trans hu)
  change i+h = j+k at e
  have hj' := (mem_seg.mp hj).2
  let d := j-i
  have hstep (z : ℕ) (hz : z+d ≤ u) : F (z+d) ≤ F z + τ :=
    meet z (by omega) _ hz h hh k hk (by unfold d; omega)
  refine ⟨d,by unfold d; omega,by unfold d; omega,?_⟩
  intro z hz hd
  by_contra! hlarge
  have L (m : ℕ) : ∃ y ≤ u, m ∈ seg H →
      3*m*τ ≤ F y ∧ F y ≤ 3*m*τ + τ := by
    by_cases hm : m ∈ seg H
    · obtain ⟨hm1,hm2⟩ := mem_seg.mp hm
      have ht' : 0 < 3*m*τ := by positivity
      obtain ⟨n,hn⟩ := hd
      have hz' : ∃ r : ℕ, r*d ≤ u ∧ 3*m*τ ≤ F (r*d) := by
        refine ⟨n,?_⟩
        rw [mul_comm,← hn]
        exact ⟨hz,le_trans (by gcongr) hlarge.le⟩
      obtain ⟨y,hy,he⟩ := level_crossing h0 ht' hstep hz'
      exact ⟨y,hy,fun _ => he⟩
    · exact ⟨0,Nat.zero_le _,fun e => (hm e).elim⟩
  choose f hf hf' using L
  obtain ⟨r,hr,t,ht',e',p,hp,q,hq,eq⟩ := hc.overlap f (fun m _ => hf m)
  have b := meet _ (hf r) _ (hf t) p hp q hq eq
  have c : (r:ℝ)+1 ≤ t := by exact_mod_cast e'
  linarith only [b,(hf' r hr).2,(hf' t ht').1,mul_le_mul_of_nonneg_right c ht.le,ht]

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


namespace Route

open Classical

variable (s : Route)

def discord (u x y : ℕ) :=
  (seg u).filter (fun i => ¬ (s.Seen (i+x) ↔ s.Seen (i+y)))

def dist (u x y : ℕ) : ℝ := (s.discord u x y).card

lemma dist_self (u x : ℕ) : s.dist u x x = 0 := by
  simp [dist,discord]

lemma dist_comm (u x y : ℕ) : s.dist u x y = s.dist u y x := by
  unfold dist discord
  simp only [iff_comm (a:=s.Seen (_+x))]

lemma dist_triangle (u x y z : ℕ) : s.dist u x z ≤ s.dist u x y + s.dist u y z := by
  have b : s.discord u x z ⊆ s.discord u x y ∪ s.discord u y z := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    by_cases e : s.Seen (i+x) ↔ s.Seen (i+y)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,fun e' => he (e.trans e')⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,e⟩)
  unfold dist
  exact_mod_cast (card_le_card b).trans (card_union_le _ _)

lemma matched {i p t V : ℕ} (hi : i ∈ seg t) (hp : t < p) (pr : p.Prime)
    (h : i ∉ s.lost (s.center t V) t p) :
    s.Seen i ↔ p-i ∈ s.center t V := by
  constructor
  · intro hx
    by_contra hn
    exact h (mem_sdiff.mpr ⟨s.mem_visits.mpr ⟨hi,hx⟩,fun h' => hn (mem_shadow.mp h').2⟩)
  · intro hx
    exact (s.mem_visits.mp (s.center_shadow hp pr (mem_shadow.mpr ⟨hi,hx⟩))).2

lemma shift_dist {V u h x : ℕ} {η : ℝ} (hx : x ≤ u)
    (hh : h ∈ shifts (s.good (4*u) V η) u) :
    s.dist u x (x+h) ≤ 2*η*((4*u:ℕ):ℝ) := by
  let t := 4*u
  let G := s.center t V
  let E (y p : ℕ) := (seg u).filter (fun i => i+y ∈ s.lost G t p)
  have b (y p : ℕ) : (E y p).card ≤ (s.lost G t p).card := by
    refine card_le_card_of_injOn (fun i => i+y) (fun _ hi => (mem_filter.mp hi).2) ?_
    exact fun _ _ _ _ e => Nat.add_right_cancel e
  obtain ⟨hu,p,hp,hp'⟩ := mem_shifts.mp hh
  obtain ⟨hp,pr,hc⟩ := mem_filter.mp hp
  obtain ⟨hp',pr',hc'⟩ := mem_filter.mp hp'
  have a : s.discord u x (x+h) ⊆ E x p ∪ E (x+h) (p+h) := by
    intro i hi
    obtain ⟨hi,hne⟩ := mem_filter.mp hi
    have := mem_seg.mp hi
    by_cases h₁ : i+x ∈ s.lost G t p
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h₁⟩)
    by_cases h₂ : i+(x+h) ∈ s.lost G t (p+h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h₂⟩)
    exfalso
    have hx' := s.matched (mem_seg.mpr (by unfold t; omega : 1 ≤ i+x ∧ i+x ≤ t))
      (mem_Ioc.mp hp).1 pr h₁
    have hy' := s.matched (mem_seg.mpr (by unfold t; omega : 1 ≤ i+(x+h) ∧ i+(x+h) ≤ t))
      (mem_Ioc.mp hp').1 pr' h₂
    rw [show p+h-(i+(x+h)) = p-(i+x) by omega] at hy'
    exact hne (hx'.trans hy'.symm)
  have c := ((card_le_card a).trans (card_union_le _ _)).trans
    (Nat.add_le_add (b x p) (b (x+h) (p+h)))
  have c' : s.dist u x (x+h) ≤ ((s.lost G t p).card:ℝ) + (s.lost G t (p+h)).card := by
    unfold dist; exact_mod_cast c
  exact c'.trans (by rw [mul_assoc,two_mul]; exact add_le_add hc hc')

lemma shift_meet {V u : ℕ} {η : ℝ} (x : ℕ) (hx : x ≤ u) (y : ℕ) (hy : y ≤ u)
    (h : ℕ) (hh : h ∈ shifts (s.good (4*u) V η) u)
    (k : ℕ) (hk : k ∈ shifts (s.good (4*u) V η) u) (he : x+h = y+k) :
    s.dist u 0 y ≤ s.dist u 0 x + 16*η*u := by
  have a := s.shift_dist hx hh
  have b := s.shift_dist hy hk
  rw [he] at a
  rw [s.dist_comm u y (y+k)] at b
  push_cast at a b
  linarith only [s.dist_triangle u 0 x y,s.dist_triangle u x (y+k) y,a,b]

end Route

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


namespace Route

open Classical

variable (s : Route)

def cross (d i j : ℕ) : ℝ :=
  if (i:ZMod d) = (j:ZMod d) ∧ ¬ (s.Seen i ↔ s.Seen j) then 1 else 0

lemma cross_sym (d i j : ℕ) : s.cross d i j = s.cross d j i := by
  simp only [cross,eq_comm (a:=(i:ZMod d)) (b:=(j:ZMod d)),iff_comm (a:=s.Seen i) (b:=s.Seen j)]

lemma cross_pos (d i j : ℕ) : 0 ≤ s.cross d i j := by
  unfold cross; split <;> norm_num

lemma cross_lower {a b : ℝ} (hb : 0 < b) {u d : ℕ}
    (ha : a*u ≤ (s.visits u).card) (hholes : ∀ r : ZMod d, b*u ≤ (s.holes r u).card) :
    a*u*(b*u) ≤ ∑ i ∈ seg u, ∑ j ∈ seg u, s.cross d i j := by
  have hv : s.visits u ⊆ seg u := filter_subset _ _
  calc
    _ ≤ (s.visits u).card * (b*u) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = ∑ _i ∈ s.visits u, b*u := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s.visits u, ∑ j ∈ seg u, s.cross d i j := by
      refine sum_le_sum fun i hi => ?_
      have hh := (s.mem_visits.mp hi).2
      refine (hholes i).trans ?_
      rw [← hit_sum (show s.holes (i:ZMod d) u ⊆ seg u from filter_subset _ _)]
      refine sum_le_sum fun j _ => ?_
      unfold hit
      split
      · rename_i hm
        obtain ⟨_,hn,he⟩ := s.mem_holes.mp hm
        rw [cross,if_pos ⟨he.symm,fun h => hn (h.mp hh)⟩]
      · exact s.cross_pos _ _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ =>
      sum_nonneg fun _ _ => s.cross_pos _ _ _)

lemma cross_row {i u d : ℕ} (hi : i ∈ seg u) :
    ∑ j ∈ seg u with i ≤ j, s.cross d i j ≤
      ∑ z ∈ Icc 0 u, if d ∣ z then hit (s.discord u 0 z) i else 0 := by
  refine inject_sum (fun j => j-i) ?_ ?_ ?_ ?_
  · simp only [mem_filter,mem_seg,mem_Icc]; omega
  · simp only [mem_filter]; intros; omega
  · intro j hj
    have h := (mem_filter.mp hj).2
    unfold cross
    split
    · rename_i h'
      obtain ⟨he,hn⟩ := h'
      have hd := (ZMod.natCast_eq_zero_iff (j-i) d).mp
        (by rw [Nat.cast_sub h,he,sub_self])
      have hm : i ∈ s.discord u 0 (j-i) :=
        mem_filter.mpr ⟨hi,by rwa [add_zero,Nat.add_sub_of_le h]⟩
      simp [hd,hit,hm]
    · split
      · exact hit_nonneg _ _
      · exact le_rfl
  · intro _ _
    split
    · exact hit_nonneg _ _
    · exact le_rfl

lemma cross_upper {u d : ℕ} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ z ≤ u, d ∣ z → s.dist u 0 z ≤ L) :
    ∑ i ∈ seg u, ∑ j ∈ seg u, s.cross d i j ≤ 2*((u:ℝ)+1)*L := by
  refine (sum_sym (s.cross_sym d) (s.cross_pos d)).trans ?_
  have B := sum_le_sum fun i (hi : i ∈ seg u) => s.cross_row (d:=d) hi
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (B.trans ?_) (by norm_num)
  rw [sum_comm]
  calc
    _ ≤ ∑ _z ∈ Icc 0 u, L := by
      refine sum_le_sum fun z hz => ?_
      by_cases hd : d ∣ z
      · simp only [if_pos hd]
        rw [hit_sum (show s.discord u 0 z ⊆ seg u from filter_subset _ _)]
        exact h _ (mem_Icc.mp hz).2 hd
      · simpa [hd] using hl
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.sub_zero]; push_cast; rfl

end Route

end
end PrimeGreedy

open Finset Filter
namespace PrimeGreedy
noncomputable section


/-- The packing bound contradicts the positive cross-density. -/
lemma final_sizes {a b η : ℝ} {H u : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 < η) (eq : η*(384*H) = a*b) (hu : 1 ≤ u)
    (h : a*u*(b*u) ≤ 2*((u:ℝ)+1)*(3*H*(16*η*u))) : False := by
  have u' : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have b' : (u:ℝ)+1 ≤ 2*u := by linarith only [u']
  have v : a*u*(b*u) ≤ 2*(2*(u:ℝ))*(3*H*(16*η*u)) :=
    h.trans (by gcongr)
  have e := congrArg (· * ((u:ℝ)^2)) eq
  have pos : 0 < a*b*(u:ℝ)^2 := by positivity
  linarith only [e,pos,v]

/-- Every route satisfying prime-sum domination visits every positive integer. -/
theorem Route.exhaust {C : ℝ} (s : Route) (A : Estimates C) (m : ℕ) (hm : 1 ≤ m) :
    s.Seen m := by
  by_contra hn
  have skip : s.Skip m := ⟨hm,hn⟩
  obtain ⟨H,hH⟩ := exists_nat_gt (1024*C)
  have hC := A.pos
  have hH' : 0 < H := by exact_mod_cast (show (0:ℝ) < H by linarith)
  obtain ⟨a,ha,ha'⟩ := s.visits_dense A
  obtain ⟨b,hb,hb'⟩ := s.holes_uniform A skip H
  let η := a*b/(384*H)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hk⟩ := s.good_scales A he
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ha'.and (hb'.and A.bounds))
  obtain ⟨u,hu,hw⟩ := hk (T+H+4*K)
  obtain ⟨vis,holes,energy⟩ := hT u (by omega)
  let N := K*(4*u)
  have ln : u ≤ N := by
    have := Nat.mul_le_mul_right (4*u) hK
    unfold N; omega
  have un : N ≤ u^2 := by
    rw [show N = (4*K)*u by unfold N; ring,sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hu' : 1 ≤ u := by omega
  have p : s.good (4*u) N η ⊆ seg N := by
    intro i hi
    have := mem_Ioc.mp (mem_filter.mp hi).1
    rw [mem_seg]; omega
  have crowded := shifts_crowded hu' ln p hw (energy N ln un) hH.le
  have ht : 0 < 16*η*u := by positivity
  obtain ⟨d,hd,dh,f⟩ := crowded.pack (by omega) ht (s.dist_self u 0)
    (s.shift_meet (V:=N) (u:=u) (η:=η))
  have l := s.cross_lower hb vis (holes d hd dh)
  have r := s.cross_upper (by positivity) f
  exact final_sizes ha hb he (H:=H) (div_mul_cancel₀ _ (by positivity)) hu' (l.trans r)

end
end PrimeGreedy

/-! ## Application to the suffix rule

The elementary facts about lists through a_inj are from
reductions/oeis-a392155.R1.lean by @perturbedmuffin.
The next two lemmas are from reductions/oeis-a392155.R1.H2.R1.lean.
-/
namespace SuffixGreedy

open OMA.S_oeis_a392155 PrimeGreedy

/-- Some unused prime is always admissible. -/
theorem adm_nonempty (L : List ℕ) :
    {m : ℕ | 0 < m ∧ m ∉ L ∧ ∃ j ≤ L.length, Nat.Prime ((L.drop j).sum + m)}.Nonempty := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (L.sum + 1)
  refine ⟨p, hp.pos, ?_, L.length, le_rfl, ?_⟩
  · intro hmem
    have := List.le_sum_of_mem hmem
    omega
  · rw [List.drop_length, List.sum_nil, zero_add]
    exact hp

theorem next_spec (L : List ℕ) : 0 < next L ∧ next L ∉ L := by
  have h := Nat.sInf_mem (adm_nonempty L)
  exact ⟨h.1, h.2.1⟩

theorem pref_succ (n : ℕ) : pref (n + 1) = pref n ++ [next (pref n)] := rfl

theorem pref_length (n : ℕ) : (pref n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pref_succ, List.length_append, ih, List.length_singleton]

theorem a_succ (n : ℕ) : a (n + 1) = next (pref n) := by
  unfold a
  rw [show n + 1 - 1 = n by omega, pref_succ,
    List.getD_append_right _ _ _ _ (by rw [pref_length])]
  simp [pref_length]

theorem a_mem_pref {i j : ℕ} (h : i < j) : a (i + 1) ∈ pref j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [pref_succ]
    rcases Nat.lt_or_ge i j with h' | h'
    · exact List.mem_append_left _ (ih h')
    · have : i = j := by omega
      subst this
      rw [a_succ]
      exact List.mem_append_right _ (List.mem_singleton_self _)

theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_succ]
  exact (next_spec (pref k)).1

theorem a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (show i ≠ j by omega) with hij | hji
  · have hm := a_mem_pref hij
    rw [h, a_succ] at hm
    exact (next_spec (pref j)).2 hm
  · have hm := a_mem_pref hji
    rw [← h, a_succ] at hm
    exact (next_spec (pref i)).2 hm

private theorem pref_membership {m n : ℕ} : m ∈ pref n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ a i = m := by
  constructor
  · intro member
    induction n with
    | zero => simp [pref] at member
    | succ n ih =>
      rw [pref_succ] at member
      rcases List.mem_append.mp member with old | fresh
      · obtain ⟨i, hi, hn, eq⟩ := ih old
        exact ⟨i, hi, by omega, eq⟩
      · exact ⟨n+1, by omega, le_rfl, by
          rw [a_succ]
          exact (List.mem_singleton.mp fresh).symm⟩
  · rintro ⟨i, hi, hn, eq⟩
    have mem := a_mem_pref (i := i-1) (j := n) (by omega)
    simpa only [show i-1+1=i by omega, eq] using mem

private theorem next_le_after {i m : ℕ} (hi : 1 ≤ i) (hm : 0 < m)
    (prime : Nat.Prime (a i+m)) (new : m ∉ pref i) : a (i+1) ≤ m := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by omega⟩
  rw [a_succ (n := j+1)]
  apply Nat.sInf_le
  refine ⟨hm,new,j,?_,?_⟩
  · rw [pref_length]
    omega
  · have drop : List.drop j (pref j ++ [next (pref j)]) = [next (pref j)] := by
      simpa only [pref_length] using
        (show List.drop (pref j).length (pref j ++ [next (pref j)]) = [next (pref j)] by
          rw [List.drop_left])
    rw [pref_succ, drop, List.sum_singleton, ← a_succ]
    exact prime

noncomputable def route : Route where
  val i := a (i+1)
  pos i := a_pos (by omega)
  inj := by
    intro i j e
    exact Nat.succ.inj (a_inj (by omega) (by omega) e)
  greed := by
    intro i y hy lt pr
    have h : y ∈ pref (i+1) := by
      by_contra hn
      exact (not_le.mpr lt) (next_le_after (by omega) hy pr hn)
    obtain ⟨j,hj,hji,e⟩ := pref_membership.mp h
    exact ⟨j-1,by omega,by rwa [show j-1+1 = j by omega]⟩

end SuffixGreedy

open SuffixGreedy in
theorem OMA.solution : type_of% @OMA.S_oeis_a392155.main := by
  obtain ⟨C,est⟩ := PrimeGreedy.estimates_exist
  refine ⟨fun _ hn => a_pos hn,fun _ hi _ hj h => a_inj hi hj h,?_⟩
  intro m hm
  obtain ⟨i,hi⟩ := route.exhaust est m hm
  exact ⟨i+1,by show 1 ≤ i+1; omega,hi⟩
