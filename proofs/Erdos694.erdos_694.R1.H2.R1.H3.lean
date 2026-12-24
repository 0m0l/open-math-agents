import OMAReductions.R_Erdos694_erdos_694_R1_H2_R1
import Mathlib

-- Step Erdos694.erdos_694.R1.H2.R1.H3 (MMT Proposition 11.5 for the class 1), proved in one file:
-- Siegel-based L(1,psi) bound, level of distribution of 1*psi, a two-dimensional sieve, Mertens,
-- and the Buchstab argument of their Section 11.4.
-- Credit: @ennui2342

section

-- Step Erdos694.erdos_694.R1.H2.R1.H3.R1.H4: Mertens' second theorem with error term O(1/log x).
-- Credit: @ennui2342. The development below is copied unchanged from the merged proof
-- proofs/Erdos50.erdos_50_singular.R1.H2.R1.H2.R1.H1.lean (adapted there from @Ciphore's merged proof,
-- ChironTheCentaur/rh-lab-erdos50, Zeta23 by Anthropic PBC and PrimeNumberTheoremAnd), with its notices.


/- The Mertens estimates and the logarithmic first moment below are adapted from @Ciphore’s merged proof of the singularity theorem. Original notices follow. -/
/-!
Adapted for the pinned Lean and Mathlib versions from the Apache-2.0 project
https://github.com/ChironTheCentaur/rh-lab-erdos50/tree/5f908e5325b283e6449a224a197a42a35c9458fb
Copyright 2026 Sky (ChironTheCentaur). Mathematical result due to Paul Erdős.
The bundled Zeta23 development is Copyright 2026 Anthropic, PBC, Apache-2.0.
Its Euler–Maclaurin and Mertens modules derive from PrimeNumberTheoremAnd
and Mathlib under Apache-2.0 with original notices below.
License: https://www.apache.org/licenses/LICENSE-2.0
-/
-- Zeta23.FromPNTPlus.EulerMaclaurin
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/- We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/


open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The 1st Bernoulli function. -/
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2


lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_B1) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end

-- Zeta23.FromPNTPlus.Mertens
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 10e1218932db7e2432aa5881d750acb819e91f19, file
PrimeNumberTheoremAnd/Mertens.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Original authors per that project's blueprint (Euler–Maclaurin and Mertens
sections drawn from Leo Goldmakher, "A quick proof of Mertens' theorem",
https://web.williams.edu/Mathematics/lg5/mertens.pdf).

Declarations ported (source lines 1–371):
  Mertens.sum_Ioc_one_eq_sum_Ioc_zero, Mertens.sum_log_eq, Mertens.sum_log_le,
  Mertens.integral_log_le, Mertens.sum_log_ge, Mertens.sum_log_eq_log_factorial,
  Mertens.sum_log_eq_sum_mangoldt, Mertens.E₁Λ, Mertens.sum_mangoldt_div_eq,
  Mertens.E₁Λ.ge, Mertens.E₁Λ.le, Mertens.sum_mangoldt_div_eq_log,
  Mertens.E₁Λ.bounded'.

Local modifications:
  * the source's `section EulerMaclaurin` (B1 ... sum_eq_integral_add_integral_deriv)
    now lives in Zeta23/FromPNTPlus/EulerMaclaurin.lean (re-ported from upstream
    v4.32.2, where that section was split out of Mertens.lean into its own file),
    imported here;
  * dropped `import Architect` and all `@[blueprint ...]` attributes and
    `blueprint_comment` blocks (blueprint tooling we do not vendor); statement
    text retained as plain docstrings on the main theorems;
  * dropped three root-level helpers unused by the ported region (each is
    referenced only past our truncation point): Filter.EventuallyEq.iff_eventually,
    Real.inv_log_eq_o_one, Real.one_eq_o_log_log — nothing is injected into the
    Real or Filter namespaces by this file;
  * dropped a stray `#check ArithmeticFunction.vonMangoldt_sum`;
  * truncated after E₁Λ.bounded' (everything later — the sorry'd E₁Λ.bounded,
    the prime-form/second/third theorems — is not ported; no sorry enters);
  * added the closing `end Mertens`.
Modified 2026 by Anthropic PBC.
-/




namespace Mertens


open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

/-- For any `x ≥ 1`, `∑ n ≤ x, log n = x log x - ({x} - 1/2) log x - x + 1 + ∫ t in 1..x, ({t} - 1/2)/t`. -/
theorem sum_log_eq {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n =
      x * log x - (x - ⌊x⌋₊ - 1 / 2) * log x - x + 1 + ∫ t in 1..x, (t - ⌊t⌋₊ - 1 / 2) / t := by
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  have : 1 = ⌊(1 : ℝ)⌋₊ := by simp
  nth_rw 1 [this]
  rw [sum_eq_integral_add_integral_deriv (by norm_num) hx (fun _ _ ↦ (by fun_prop (disch := grind)))]
  · simp only [log_one, B1, Nat.floor_one, Nat.cast_one, sub_self, zero_sub,
    RCLike.ofReal_real_eq_id, id_eq, mul_neg, zero_mul, neg_zero, integral_log, mul_zero, sub_zero,
    deriv_log']
    ring_nf
    congr
    ext
    ring
  · simp only [deriv_log', Set.uIcc_of_le hx]
    fun_prop (disch := grind)

/-- For any `x ≥ 1`, `∑ n ≤ x, log n ≤ x log x`. -/
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)


lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

/-- For any `x ≥ 1`, `∑ n ≤ x, log n ≥ x log x - 2x`. -/
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

/-- For any `x`, `∑ n ≤ x, log n = log ⌊x⌋!`. -/
theorem sum_log_eq_log_factorial (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n = log (Nat.floor x).factorial := by
    rw [←prod_Ico_id_eq_factorial, ←log_prod, prod_natCast]
    · congr
    intro x hx
    simp at hx ⊢; grind


/-- For any `x`, `∑ n ≤ x, log n = ∑ d ≤ x, Λ(d) ⌊x/d⌋`. -/
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

/-- The remainder term in Mertens' first theorem (von Mangoldt form): `E₁Λ x = ∑ d ≤ x, Λ(d)/d - log x`. -/
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

/-- For any `x ≥ 1`, `E₁Λ x ≥ -2`. -/
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by positivity)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring


/-- For any `x ≥ 1`, `E₁Λ x ≤ log 4 + 4`. -/
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

/-- Mertens' first theorem (von Mangoldt form): for `x ≥ 1`, `|∑ d ≤ x, Λ(d)/d - log x| ≤ log 4 + 4`. -/
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩

end Mertens
end

-- Zeta23.Defs
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs.lean — fixed data of the paper.

Reference text: the paper "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line". Bracketed labels [eq:foo] below are the paper's own labels.

Design (ζ-free abstract layer): nothing in this file mentions
riemannZeta. The zeros enter only through the abstract structure ZeroConfig
("every locally finite multiset of points in the strip 0<β<1 that is invariant under ρ ↦ 1−ρ̄",
paper end of §4). Only Zeta23/Statement.lean instantiates ZeroConfig from Mathlib's ζ.
-/

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## 0. Fourier convention dictionary  [Notation], [subsec:weil]

Paper: "Fourier transforms are f̂(τ) := ∫_ℝ f(u) e^{iτu} du, so that ∫ f ḡ = (1/2π) ∫ f̂ conj(ĝ)
and (f∗g)^ = f̂ ĝ."  and  "For f ∈ C_c²(ℝ) put h_f(z) := f̂(z) = ∫ f(u) e^{izu} du, an entire
function".  Mathlib's Real.fourierIntegral 𝓕 is ∫ f(v) e^{−2πi v ξ} dv, so for real τ:
    paperFT f τ = 𝓕 f (−τ / (2π)).
All paper-side statements use paperFT; conversion to 𝓕 happens only inside proofs. -/

/-- Paper Fourier transform / h_f :  paperFT f z = ∫ u, f u * exp (I * z * u)  for complex z
([Notation]; [subsec:weil] "h_f(z) := f̂(z) = ∫ f(u)e^{izu} du"). -/
def paperFT (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, f u * Complex.exp (Complex.I * z * (u : ℂ))

/- ## 1. Scalars depending on T only  [Notation], [eq:RvM], [eq:Fdef] -/

/-- l := log(T/2π)  [Notation]. -/
def l (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))

/-- ℓ₁ := l + 2 log 2 − 1, "so that N(T,2T) = Tℓ₁/2π + O(l)"  [Notation]. -/
def ell1 (T : ℝ) : ℝ := l T + 2 * Real.log 2 - 1

/-- D₀ := T^{1/2}  [eq:D0]. -/
def D0 (T : ℝ) : ℝ := Real.sqrt T

/- ## 2. The densities μ, Π_X, P_X, ν_X  [eq:mudef]–[eq:nudef]

Paper, verbatim: "Define, for τ ∈ ℝ and X = e^L > 1, s := 1/2 + iτ,
  μ(τ)   := (1/2π) Re Γ'/Γ(1/4 + iτ/2) − (log π)/(2π),                      [eq:mudef]
  Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π) Re (X^s − 1)/s,                           [eq:Pidef]
  P_X(τ) := −(1/π) Σ_{n≤X} Λ(n)/√n · cos(τ log n),                           [eq:Pdef]
  ν_X    := μ + Π_X + P_X."                                                   [eq:nudef]
-/

/-- μ(τ) := (1/2π)·Re (Γ'/Γ)(1/4 + iτ/2) − log π /(2π)   [eq:mudef].
Complex.digamma = logDeriv Gamma = Γ'/Γ (Mathlib Gamma/Digamma.lean). -/
def mu (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re
    - Real.log Real.pi / (2 * Real.pi)

/-- Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π)·Re((X^s − 1)/s),  s = 1/2 + iτ  [eq:Pidef]
("the terms h_k(±i/2) coming from the pole of ζ … rewritten as the density Π_X"). -/
def PiX (X : ℝ) (τ : ℝ) : ℝ :=
  let s : ℂ := 1 / 2 + Complex.I * τ
  1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re

/-- P_X(τ) := −(1/π) Σ_{n ≤ X} Λ(n) n^{−1/2} cos(τ log n)  [eq:Pdef]. Sum over n ∈ Finset.Ioc 0 ⌊X⌋₊
(same indexing as Mathlib's Chebyshev.psi; Λ vanishes off prime powers; the n = 1 term is 0). -/
def PX (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n) / Real.sqrt n * Real.cos (τ * Real.log n)

/-- ν_X := μ + Π_X + P_X  [eq:nudef]. -/
def nuX (X : ℝ) (τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ

/- ## 3. Abstract zero configurations  [Results], [subsec:weil], §4 closing paragraph -/

/-- γ_ρ := (ρ − 1/2)/i = γ − i(β − 1/2), "so that ρ = 1/2 + iγ_ρ, |Im γ_ρ| < 1/2, and γ_ρ ∈ ℝ iff
β = 1/2"  [Notation]. -/
def gammaOf (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I

/-- The reflection ρ ↦ 1 − ρ̄ (same ordinate γ, mirrored β)  [subsec:weil]. -/
def reflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

/-- An abstract zero configuration: a set (carrier) of DISTINCT points ρ = β+iγ in the closed
strip 0 ≤ β ≤ 1 (the instances built from the zeros of ζ and of L(s,χ) lie in the open strip) with
multiplicities mult ρ ≥ 1, locally finite in the ordinate, and
invariant under ρ ↦ 1−ρ̄ with equal multiplicity. Paper §4 (after prop:zeroside), verbatim:
"Inequalities (eq:zeroside) hold for every locally finite multiset of points in the strip 0<β<1
that is invariant under ρ ↦ 1−ρ̄ and satisfies N(t+1)−N(t) ≪ log(t+3); they contain no
arithmetic."  [subsec:weil]: "The multiset {(γ_ρ,m_ρ)} is invariant under γ ↦ γ̄ (i.e. ρ ↦ 1−ρ̄;
multiplicities agree …)".  The quantitative local count N(t+1)−N(t) ≤ A₀ log(t+3) is not part of
this structure; it is a field of PaperInputs (H-RvM) in Zeta23/Hypotheses.lean.
Distinct points (the set) and multiplicities (the function) are deliberately separate objects. -/
structure ZeroConfig where
  /-- the set 𝒵 of distinct zeros -/
  carrier : Set ℂ
  /-- multiplicity m_ρ (value irrelevant off carrier) -/
  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (reflect ρ) = mult ρ
  /-- local finiteness in the ordinate: finitely many zeros with T₁ < γ ≤ T₂ -/
  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

namespace ZeroConfig

variable (Z : ZeroConfig)

/-- {ρ ∈ 𝒵 : T₁ < γ ≤ T₂}, γ = Im ρ (positive-ordinate window convention of [Results]; NOT |γ|). -/
def window (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}

/-- N(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂} counted WITH multiplicity  [Results]. -/
def N (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂, Z.mult ρ

/-- Summand of Weil's form: m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ))  [eq:Wdef]. -/
def Wsummand (f g : ℝ → ℂ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * paperFT f (gammaOf ρ) * (starRingEnd ℂ) (paperFT g ((starRingEnd ℂ) (gammaOf ρ)))

/-- W(f,g) := Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ)), "Σ_ρ runs over the DISTINCT nontrivial zeros (of
either sign of γ) and the multiplicity is written explicitly"  [eq:Wdef]. As a tsum over the
subtype of carrier; absolute convergence is part of hypothesis H-EF. -/
def W (f g : ℝ → ℂ) : ℂ := ∑' ρ : Z.carrier, Z.Wsummand f g ρ

end ZeroConfig

/- ## 4. The test family  [subsec:family] -/

/-- "Fix once and for all a nondecreasing function ϱ ∈ C³(ℝ) with ϱ = 0 on (−∞,0] and ϱ = 1 on
[1,∞)"  [subsec:family]. -/
structure TaperProfile (ϱ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ϱ
  monotone : Monotone ϱ
  eq_zero : ∀ x ≤ 0, ϱ x = 0
  eq_one : ∀ x ≥ 1, ϱ x = 1

/-- Fixed (T-independent) parameters: the profile ϱ, the exponent λ (lam; X = (T/2π)^λ), and the
ramp width w ([eq:wrange]: 1 ≤ w ≤ L/8; §6 takes w := 1). T is always a separate argument. -/
structure Params where
  ϱ : ℝ → ℝ
  lam : ℝ
  w : ℝ

/-- Standing assumptions on the fixed parameters: ϱ a taper profile, 0 < λ ≤ 1, w ≥ 1.
(The upper bound w ≤ L/8 of [eq:wrange] depends on T and is stated where used.) -/
structure Params.Valid (P : Params) : Prop where
  taper : TaperProfile P.ϱ
  lam_pos : 0 < P.lam
  lam_le_one : P.lam ≤ 1
  one_le_w : 1 ≤ P.w

namespace Params

variable (P : Params) (T : ℝ)

/-- L := λ·l  [Notation]. -/
def L : ℝ := P.lam * l T

/-- X := e^L = (T/2π)^λ  [Notation]. -/
def X : ℝ := Real.exp (P.L T)

/-- d := ⌊T/h⌋ = ⌊LT/2π⌋  [eq:fk]. -/
def d : ℕ := ⌊P.L T * T / (2 * Real.pi)⌋₊

/-- the taper φ(u) := ϱ((L/2 − |u|)/w)  [eq:phidef]; supp φ = [−L/2, L/2] exactly. -/
def phi (u : ℝ) : ℝ := P.ϱ ((P.L T / 2 - |u|) / P.w)

/-- a := L⁻¹ ∫ φ²  [eq:abdef]. -/
def a : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 2

/-- b := L⁻¹ ∫ φ⁴  [eq:abdef]. -/
def b : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 4

/-- (v ⋆ v)(y) := ∫ v(u) v(u+y) du  [eq:PhigA]. -/
def autocorr (v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u : ℝ, v u * v (u + y)

/-- g := φ² ⋆ φ²  [eq:PhigA]; Φ² = ĝ on ℝ, g(0) = bL. -/
def g (y : ℝ) : ℝ := autocorr (fun u => (P.phi T u) ^ 2) y

/-- c_ϱ := 4‖ϱ'‖_∞ + 4‖ϱ''‖₁ (≥ 4)  [eq:phinorms]. -/
def crho : ℝ :=
  4 * (⨆ x : ℝ, |deriv P.ϱ x|) + 4 * ∫ x : ℝ, |deriv (deriv P.ϱ) x|

/-- ψ(r) := min(L, 2/|r|, c_ϱ/(w r²))  [eq:psidef]; at r = 0 the paper's value is L (2/0 = ∞), which
Lean's 2/0 = 0 would get wrong, hence the explicit case. -/
def psi (r : ℝ) : ℝ := if r = 0 then P.L T else min (P.L T) (min (2 / |r|) (P.crho / (P.w * r ^ 2)))

/- ### The prime-side matrix (second expression in [eq:Gdef]) -/

end Params

/- ### The zero-side matrices  [eq:Gdef] first expression, [eq:AE], §4 Block structure -/

namespace ZeroConfig

/-- 𝒵(I') := distinct zeros with ordinate γ ∈ I' = (T−D₀, 2T+D₀]  [§4 Block structure]. -/
def ZIprime (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.window (T - D0 T) (2 * T + D0 T)

/-- off-line points of 𝒵(I') (β ≠ 1/2); 𝒫 = unordered pairs {ρ, 1−ρ̄} of these, #offLine = 2p. -/
def offLine (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ {ρ | ρ.re ≠ 1 / 2}

/-- p := number of unordered off-line pairs {ρ,1−ρ̄} in 𝒵(I'); #offLine = 2p. -/
def p (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.offLine T).ncard / 2

end ZeroConfig

end Zeta23
end
end

-- Zeta23.Hypotheses
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Hypotheses.lean — the hypothesis ("axiom") boundary.

Canonical text: the paper.

PRINCIPLE: the fields of PaperInputs are PUBLISHED, CLASSICAL inputs,
stated in the paper's own form with the paper's equation labels. Everything the paper itself derives
(lem:poisson, prop:block, prop:tail, [eq:PiPfacts], [eq:Bdef], prop:trace, thm:traces, §6, taper facts
[eq:phinorms]–[eq:psiints], …) is a proof obligation and must NOT be added here. There are NO Lean
axiom declarations anywhere in this project: hypotheses are fields of the Prop-valued structure
PaperInputs, which every headline theorem takes as an explicit argument, so #print axioms stays at
{propext, Classical.choice, Quot.sound} and the trust boundary is exactly this file.

Every field below: docstring = paper label + verbatim paper statement + literature source + any
deviation in shape (∃-constant form unless the constant is load-bearing).
-/

open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## H-EF — Weil's explicit formula in the paper's spectral form  [prop:EF], [eq:EF], [eq:Wdef] -/

/-- **H-EF** [prop:EF]/[eq:EF], verbatim: "Let f,g ∈ C_c²(ℝ) with supp f, supp g ⊂ [−L/2, L/2]. Then
    W(f,g) = ∫_ℝ h_f(τ) conj(h_g(τ)) ν_X(τ) dτ,   X = e^L."
where [eq:Wdef] "W(f,g) := Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ)) … converges absolutely; here and below
Σ_ρ runs over the distinct nontrivial zeros (of either sign of γ) and the multiplicity is written
explicitly", h_f = paperFT f, and ν_X = μ + Π_X + P_X is Zeta23.nuX [eq:mudef]–[eq:nudef].
Source: Weil 1952 via [IK04, Theorem 5.12]; the paper's Appendix A [app:EF] derives this exact
normalisation from the literature form [eq:EFstd]. Zeta23/ExplicitFormula.lean proves
(literature form) → ExplicitFormulaPaper.
Shape notes: (i) quantified over every L > 0 (so X = e^L > 1 as the paper requires); (ii) the support
hypothesis is carried explicitly (without it the statement is false); (iii) the
absolute convergence of W and of the right-hand integral ("all integrals absolutely convergent",
App. A) are asserted as part of the package, since Lean's tsum/integral of a non-convergent
expression is 0; (iv) C_c² is rendered as ContDiff ℝ 2 + tsupport ⊆ [−L/2, L/2] (compact). -/
def ExplicitFormulaPaper (Z : ZeroConfig) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (f g : ℝ → ℂ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    tsupport f ⊆ Icc (-(L / 2)) (L / 2) → tsupport g ⊆ Icc (-(L / 2)) (L / 2) →
    Summable (fun ρ : Z.carrier => Z.Wsummand f g ρ) ∧
    Integrable (fun τ : ℝ => paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)) ∧
    Z.W f g = ∫ τ : ℝ, paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)

/- ## H-RvM — Riemann–von Mangoldt + local zero count  [eq:RvM], [prop:tail] first line -/

/-- **H-RvM**.
* main [eq:RvM], verbatim: "By the Riemann–von Mangoldt formula, with l := log(T/2π),
  N(T,2T) = (T/2π)(l + 2 log 2 − 1) + O(log T)."  (ell1 T = l T + 2 log 2 − 1.) Source: [Tit86, Thm 9.4].
* local_count [prop:tail]: "Let A₀ ≥ 1 be an absolute constant such that N(t+1) − N(t) ≤ A₀ log(t+3)
  for all t ≥ 0" — "classical [Tit86, Theorem 9.2]".
  Deviation (deliberate): stated two-sided, for all real t with
  log(|t|+3), i.e. also for windows of negative ordinate. The paper's proof of prop:tail bounds the
  zeros with γ ≤ 0 using the γ ↦ −γ symmetry of the zero set, which it states in [subsec:weil] but
  which is not a field of ZeroConfig; the two-sided local count is an equally classical consequence
  of [Tit86, 9.2] + that symmetry and removes the extra seam obligation. -/
structure RiemannVonMangoldt (Z : ZeroConfig) : Prop where
  main : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(Z.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1 T| ≤ C * Real.log T
  local_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)

/- ## H-cheb — Chebyshev–Mertens  [lem:cheb], [eq:cheb1], [eq:cheb2] -/

/-- **H-cheb** [lem:cheb], verbatim: "For x ≥ 2,
  Σ_{n≤x} Λ(n) ≪ x,  Σ_{n≤x} Λ(n)/√n ≤ 3√x (x ≥ x₀),  Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x,
  Σ_{n≤x} Λ(n)² ≪ x log x,                                                          [eq:cheb1]
  Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x),  Σ_{n≤x} Λ(n)²/n (log x − log n) = (log x)³/6 + O((log x)²).
                                                                                    [eq:cheb2]"
Source: [MV07, §2.2] (Chebyshev, Mertens; partial summation). Sums are over n ∈ Finset.Ioc 0 ⌊x⌋₊
(Mathlib's Chebyshev.psi indexing); Λ = ArithmeticFunction.vonMangoldt; the n = 1 terms vanish
(Λ 1 = 0; in cheb1c Lean reads 0/0 as 0). Each ≪ / O(·) is an ∃ C; cheb1b keeps the paper's
literal constant 3 with threshold x₀. Zeta23/Chebyshev.lean proves these fields. -/
structure ChebyshevMertens : Prop where
  cheb1a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ≤ C * x
  cheb1b : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x
  cheb1c : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) ≤ C * Real.sqrt x / Real.log x
  cheb1d : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ C * x * Real.log x
  cheb2a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n - Real.log x ^ 2 / 2| ≤ C * Real.log x
  cheb2b : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n) - Real.log x ^ 3 / 6|
      ≤ C * Real.log x ^ 2

/- ## H-MV — Montgomery–Vaughan weighted Hilbert inequality  [lem:MV] -/

/-- The weighted ("generalised") Hilbert inequality with constant C [lem:MV], verbatim:
"Let λ_1,…,λ_R be distinct real numbers, δ_r := min_{s≠r} |λ_r − λ_s|, and x_r, z_r ∈ ℂ. Then
  |Σ_{r≠s} x_r conj(z_s)/(λ_r − λ_s)| ≤ (3π/2) (Σ_r |x_r|²/δ_r)^{1/2} (Σ_r |z_r|²/δ_r)^{1/2}."
Source: [MV74, Theorem 2] for z = x (the paper citation); the bilinear form is derived in the paper by a
3-line operator-norm argument. "Any absolute constant in place of 3π/2 would suffice below."
Shape notes: index set = any Fintype ι with DecidableEq; distinctness = injectivity of freq; instead
of δ_r := min_{s≠r}|λ_r−λ_s| (undefined for R = 1) we allow ANY admissible weights 0 < δ_r ≤
|λ_r − λ_s| (s ≠ r) — equivalent to the paper's statement since the right side is antitone in δ.
The bilinear (x,z) form is assumed directly (it is what prop:PP/prop:cross consume). -/
def MVHilbert (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ) (x z : ι → ℂ),
    Function.Injective freq → (∀ r, 0 < δ r) → (∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) →
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (z s) / ((freq r - freq s : ℝ) : ℂ)‖
      ≤ C * Real.sqrt (∑ r, ‖x r‖ ^ 2 / δ r) * Real.sqrt (∑ r, ‖z r‖ ^ 2 / δ r)

/- ## H-Γ — Stirling-type facts for μ  [eq:mufacts], [eq:muints] -/

/-- **H-Γ** [eq:mufacts], verbatim: "μ is even, smooth, increasing in |τ|, μ ≥ μ(0) > −1,
  μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²),  μ'(τ) ≪ |τ|⁻¹  (|τ| ≥ 1)"
("(eq:mufacts) is Stirling's formula and Re Γ'/Γ(σ+it) = −γ_E + Σ_{n≥0}(1/(n+1) − (n+σ)/((n+σ)²+t²))"),
and the pure-Γ halves of [eq:muints]:
  "∫_T^{2T} μ(τ) dτ = Tℓ₁/(2π) + O(1/T)",   "∫_T^{2T} μ(τ)² dτ = (Tℓ₁²/4π²)(1 + O(l⁻²))".
(The remaining clause of [eq:muints], "= N(T,2T) + O(l)", is [eq:RvM] and is NOT restated here.)
Source: Stirling for Γ'/Γ (e.g. [MV07, App. C]). This structure only STATES the facts; they are
proved in Zeta23/GammaFacts/Complete.lean (`gammaFacts : GammaFacts`, via the digamma series and a
vertical-line Stirling estimate in Zeta23/GammaFacts/*). "increasing" is rendered as MonotoneOn on [0,∞)
(nondecreasing), which is all prop:trace's Riemann-sum comparison uses. -/
structure GammaFacts : Prop where
  even : ∀ τ : ℝ, mu (-τ) = mu τ
  smooth : ContDiff ℝ ∞ mu
  monotoneOn : MonotoneOn mu (Ici 0)
  mu_zero_le : ∀ τ : ℝ, mu 0 ≤ mu τ
  neg_one_lt_mu_zero : -1 < mu 0
  stirling : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2
  deriv_bound : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv mu τ| ≤ C / |τ|
  int_mu : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T
  int_mu_sq : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2

/- ## The bundle -/

/-- The published analytic inputs of the paper ([thm:A]: "besides these it uses only Weil's explicit
formula, Stirling's formula for Γ'/Γ, the Riemann–von Mangoldt formula (eq:RvM) and the bound
N(t+1)−N(t) ≪ log(t+3)" + "Chebyshev–Mertens estimates … and the Montgomery–Vaughan generalised
Hilbert inequality"), stated for an abstract zero configuration Z. Every headline theorem takes
(H : PaperInputs Z) explicitly. -/
structure PaperInputs (Z : ZeroConfig) : Prop where
  /-- H-EF  [prop:EF]/[eq:EF] -/
  EF : ExplicitFormulaPaper Z
  /-- H-RvM [eq:RvM] + local count [prop:tail] -/
  RvM : RiemannVonMangoldt Z
  /-- H-cheb [lem:cheb] -/
  cheb : ChebyshevMertens
  /-- H-MV [lem:MV], ∃ absolute constant -/
  MV : ∃ C : ℝ, 0 < C ∧ MVHilbert C
  /-- H-Γ [eq:mufacts] + Γ-halves of [eq:muints] -/
  Gamma : GammaFacts

end Zeta23
end
end

-- Zeta23.Chebyshev
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Chebyshev.lean — discharge of the Chebyshev-type hypothesis H-cheb.

Paper: "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line", Lemma [lem:cheb], displays [eq:cheb1]–[eq:cheb2]:

  "For x ≥ 2,
     Σ_{n≤x} Λ(n) ≪ x,   Σ_{n≤x} Λ(n)/√n ≤ 3√x  (x ≥ x₀),
     Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x,   Σ_{n≤x} Λ(n)² ≪ x log x,    [eq:cheb1]
     Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x),
     Σ_{n≤x} Λ(n)²/n (log x − log n) = (log x)³/6 + O((log x)²).       [eq:cheb2]"

H-cheb is classical [MV07 §2.2].  All sums here run over n ∈ Finset.Ioc 0 ⌊x⌋₊,
matching Mathlib's `Chebyshev.psi`.  The ≪-bounds are stated with explicit
existential constants; the paper's "≤ 3√x eventually" is provided in the robust
∃-constant form (the constant is not load-bearing downstream — [eq:Bdef] only
needs *some* B = l + C√X).

The two [eq:cheb2] asymptotics need Mertens' first theorem
Σ_{n≤x} Λ(n)/n = log x + O(1), which is not in Mathlib; it is supplied by
`mertensFirst` below, via Zeta23/FromPNTPlus/Mertens.lean.

Everything else comes from Mathlib (NumberTheory.Chebyshev ψ-bounds +
elementary induction/splitting arguments).
-/

namespace Zeta23
namespace Cheb

open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

/- ## [eq:cheb1], first bound: Σ_{n≤x} Λ(n) ≪ x -/

/- ## [eq:cheb1], second bound: Σ_{n≤x} Λ(n)/√n ≪ √x -/


section Cheb1b

open MeasureTheory intervalIntegral

end Cheb1b

/- ## [eq:cheb1], third bound: Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x -/

/- ## [eq:cheb1], fourth bound: Σ_{n≤x} Λ(n)² ≪ x log x -/

/- ## [eq:cheb2]: the two Mertens-type asymptotics

Mertens' first theorem Σ_{n≤x} Λ(n)/n = log x + O(1) is supplied by
`Mertens.sum_mangoldt_div_eq_log` (see
Zeta23/FromPNTPlus/Mertens.lean), so both [eq:cheb2] bounds are unconditional. -/

section Cheb2

open MeasureTheory

/-- Mertens' first theorem (von Mangoldt form): |Σ_{n≤x} Λ(n)/n − log x| ≤ log 4 + 4
for x ≥ 1.  Paper [lem:cheb] cites it as "Mertens' formula"; classical [MV07 §2.2]. -/
theorem mertensFirst {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x| ≤ Real.log 4 + 4 :=
  Mertens.sum_mangoldt_div_eq_log hx

/- ### The proper-prime-power defect

[lem:cheb] proof: "Σ_{n≤x} Λ(n)²/n = Σ_{n≤x} Λ(n) log n/n + O(1) (the two differ
only at proper prime powers)".  The defect Σ_{n≤x} Λ(n)(log n − Λ(n))/n is
supported on prime powers pᵏ with k ≥ 2, where its value is (k−1)log²p/pᵏ;
summing over all p, k bounds it by an absolute constant. -/

end Cheb2

end Cheb
end Zeta23
end

-- LeanClassics.MertensSecond
section
/-
Mertens' first and second theorems over primes:
  ∑_{p ≤ x} log p / p = log x + O(1),
  ∑_{p ≤ x} 1/p = log log x + B + O(1/log x) for a constant B.

Proof. zeta23 has the first theorem in von Mangoldt form, |∑_{n ≤ x} Λ(n)/n − log x| ≤ log 4 + 4
(`Zeta23.Cheb.mertensFirst`). Abel summation of e(n) = Λ(n) − 1_prime(n) log n against 1/t, whose partial sums
are ψ − θ = O(√t) (Mathlib's `Chebyshev.psi_sub_theta_le_mul_sqrt`), shows the prime powers p^k with
k ≥ 2 contribute O(1). Abel summation of c(p) = log p/p against 1/log t then gives
  ∑_{p ≤ x} 1/p = S(x)/log x + ∫₂ˣ S(t)/(t log²t) dt,  S(t) = ∑_{p ≤ t} log p/p = log t + R(t), |R| ≤ K,
and ∫₂ˣ dt/(t log t) = log log x − log log 2, while ∫ R(t)/(t log²t) converges on (2, ∞) with tail
≤ K/log x since ∫ₓ^∞ dt/(t log²t) = 1/log x.
-/

open Real Finset Filter Asymptotics MeasureTheory Set
open ArithmeticFunction hiding log

noncomputable section

namespace LeanClassics.MertensSecond

/-- `c(n) = log n / n` on primes, `0` otherwise. -/
def c (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

/-- `e(n) = Λ(n) − 1_prime(n) log n`. -/
def e (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - if n.Prime then Real.log n else 0

/-- `S(t) = ∑_{p ≤ t} log p / p`. -/
def S (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

lemma e_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, e k = Chebyshev.psi t - Chebyshev.theta t := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rfl

lemma S_eq (t : ℝ) : S t = ∑ p ∈ Finset.Icc 0 ⌊t⌋₊ with p.Prime, Real.log p / p := by
  rw [S, Finset.sum_filter]; rfl

/-- `0 ≤ ψ − θ ≤ C √t` with `C ≥ 0`. -/
lemma psi_sub_theta_bound : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
    0 ≤ Chebyshev.psi t - Chebyshev.theta t ∧ Chebyshev.psi t - Chebyshev.theta t ≤ C * √t := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun t ht => ⟨by linarith [Chebyshev.theta_le_psi t], ?_⟩⟩
  exact (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- Prime powers `p^k`, `k ≥ 2`, contribute `O(1)` to `∑ Λ(n)/n`. -/
lemma lambda_sub_S_bound : ∃ D, ∀ x : ℝ, 2 ≤ x →
    |(∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k) - S x| ≤ D := by
  obtain ⟨C, hC0, hC⟩ := psi_sub_theta_bound
  refine ⟨3 * C, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have habel := sum_mul_eq_sub_integral_mul₁ e (f := fun t : ℝ => t⁻¹)
    (by simp [e]) (by simp [e]) x
    (fun t ht => differentiableAt_inv (by linarith [ht.1]))
    (by
      refine ContinuousOn.integrableOn_Icc fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      refine ContinuousAt.continuousWithinAt ?_
      have : deriv (fun t : ℝ => t⁻¹) = fun t => -(t ^ 2)⁻¹ := funext fun _ => deriv_inv
      rw [this]
      exact (((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).continuousAt).inv₀
        (pow_ne_zero 2 ht0)).neg)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ((k : ℝ)⁻¹) * e k
      = (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k) - S x := by
    rw [S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, c]
    split_ifs <;> ring
  rw [hlhs] at habel
  simp only [e_sum] at habel
  rw [habel]
  -- the boundary term
  have hb := hC x hx0.le
  have h1 : |x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x)| ≤ C := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx0.le) hb.1), inv_mul_le_iff₀ hx0]
    have hs : √x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith [hb.2, mul_le_mul_of_nonneg_left hs hC0]
  -- the integral term
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(3 : ℝ) / 2)) (Set.Ioc 2 x) := by
    have := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := -(3 : ℝ) / 2) (a := 2) (b := x)
      (Or.inr (by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]))).const_mul C
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp this
  have h2 : ‖∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t
      * (Chebyshev.psi t - Chebyshev.theta t)‖ ≤ ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) := by
    refine norm_integral_le_of_norm_le hint ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by linarith [ht.1]
    have hbt := hC t ht0.le
    rw [deriv_inv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_nonneg hbt.1]
    calc (t ^ 2)⁻¹ * (Chebyshev.psi t - Chebyshev.theta t) ≤ (t ^ 2)⁻¹ * (C * √t) :=
          mul_le_mul_of_nonneg_left hbt.2 (by positivity)
      _ = C * t ^ (-(3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, show -(3 : ℝ) / 2 = 1 / 2 - 2 by norm_num,
            Real.rpow_sub ht0, Real.rpow_two]
          field_simp
  have h3 : ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) ≤ 2 * C := by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]⟩)]
    have hx' : 0 ≤ x ^ (-(3 : ℝ) / 2 + 1) := Real.rpow_nonneg hx0.le _
    have h2' : (2 : ℝ) ^ (-(3 : ℝ) / 2 + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have e : (x ^ (-(3 : ℝ) / 2 + 1) - 2 ^ (-(3 : ℝ) / 2 + 1)) / (-(3 : ℝ) / 2 + 1)
        = 2 * (2 ^ (-(3 : ℝ) / 2 + 1) - x ^ (-(3 : ℝ) / 2 + 1)) := by ring
    rw [e]
    nlinarith
  rw [Real.norm_eq_abs] at h2
  have := abs_sub (x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x))
    (∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t * (Chebyshev.psi t - Chebyshev.theta t))
  linarith

/-- **Mertens' first theorem over primes**: `∑_{p ≤ x} log p / p = log x + O(1)`. -/
theorem S_sub_log_bound : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x → |S x - Real.log x| ≤ K := by
  obtain ⟨D, hD⟩ := lambda_sub_S_bound
  refine ⟨Real.log 4 + 4 + |D|, by positivity, fun x hx => ?_⟩
  have h1 := Zeta23.Cheb.mertensFirst (x := x) (by linarith)
  have hIcc : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]; simp
  have h2 := hD x hx
  rw [hIcc] at h2
  have := abs_sub_le (S x) (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n)
    (Real.log x)
  rw [abs_sub_comm] at h2
  linarith [le_abs_self D]

/- ### Mertens' second theorem -/

lemma S_measurable : Measurable S := by
  have : S = (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, c k) ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => -(Real.log t)⁻¹) (t⁻¹ / Real.log t ^ 2) t := by
  have hl := (Real.log_pos ht).ne'
  have := ((Real.hasDerivAt_log (by linarith)).inv hl).neg
  exact this.congr_deriv (by ring)

lemma tendsto_neg_inv_log : Tendsto (fun t => -(Real.log t)⁻¹) atTop (nhds 0) := by
  simpa using (tendsto_log_atTop.inv_tendsto_atTop).neg

lemma integrableOn_tail {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t => t⁻¹ / Real.log t ^ 2) (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log

lemma integral_tail {x : ℝ} (hx : 1 < x) :
    ∫ t in Ioi x, t⁻¹ / Real.log t ^ 2 = (Real.log x)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log]
  ring

/-- `h(t) = R(t)/(t log²t)` with `R = S − log`. -/
def h (t : ℝ) : ℝ := t⁻¹ * (S t - Real.log t) / Real.log t ^ 2

lemma h_measurable : Measurable h :=
  (measurable_inv.mul (S_measurable.sub Real.measurable_log)).div (Real.measurable_log.pow_const 2)

lemma integrableOn_h {K : ℝ} (hK : ∀ x : ℝ, 2 ≤ x → |S x - Real.log x| ≤ K) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn h (Ioi x) := by
  refine Integrable.mono' ((integrableOn_tail (by linarith)).const_mul K)
    h_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := by linarith [show x < t from ht]
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  rw [h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
    abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc', mul_comm K]
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hK t ht2) (by positivity)) (inv_nonneg.mpr (by linarith))

/-- Mertens' second theorem with an explicit error: `|∑_{p ≤ x} 1/p − log log x − B| ≤ K/log x`
for `x ≥ 2`. -/
theorem sum_inv_prime_explicit : ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
      ≤ K / Real.log x := by
  obtain ⟨K, hK0, hK⟩ := S_sub_log_bound
  set I := ∫ t in Ioi 2, h t with hI
  refine ⟨1 - Real.log (Real.log 2) + I, 2 * K, by positivity, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  -- Abel summation against 1/log t
  have habel := sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ => (Real.log t)⁻¹)
    (by simp [c]) (by simp [c]) x
    (fun z hz => by
      have hz1 : 1 < z := by linarith [hz.1]
      exact ((Real.hasDerivAt_log (by linarith)).inv (Real.log_pos hz1).ne').differentiableAt)
    (by
      refine ContinuousOn.integrableOn_Icc fun z ⟨hz, _⟩ ↦ ContinuousWithinAt.congr ?_
        (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
      have : z ≠ 0 := by linarith
      have : Real.log z ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 <| Real.log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
      exact ContinuousAt.continuousWithinAt <| by fun_prop)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k
      = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c]
    split_ifs with hk
    · have : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hk.pos)
        (by exact_mod_cast hk.ne_one)
      field_simp
    · simp
  rw [hlhs] at habel
  simp only [deriv_inv_log_apply,
    show ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = S t from fun _ => rfl] at habel
  rw [habel]
  -- split the integral
  have hsplitfun : ∀ t ∈ Ioc (2 : ℝ) x, -t⁻¹ / Real.log t ^ 2 * S t = -(t⁻¹ / Real.log t + h t) := by
    intro t ht
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    simp only [h]; field_simp; ring
  have hA : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t) (Ioc 2 x) := by
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Ioc_subset_Icc_self
    have : t ≠ 0 := by linarith [ht.1]
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hH2 := integrableOn_h hK (le_refl 2)
  have hHx := integrableOn_h hK hx
  have hJ : ∫ t in Ioc 2 x, -t⁻¹ / Real.log t ^ 2 * S t
      = -((∫ t in Ioc 2 x, t⁻¹ / Real.log t) + ∫ t in Ioc 2 x, h t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hsplitfun, integral_neg,
      integral_add hA (hH2.mono_set Ioc_subset_Ioi_self)]
  have hLL : ∫ t in Ioc 2 x, t⁻¹ / Real.log t = Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (Real.log t))
      (fun t ht => ?_) ?_
    · have ht1 : 1 < t := by
        rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
      have hl := (Real.log_pos ht1).ne'
      exact ((Real.hasDerivAt_log (by linarith)).log hl).congr_deriv (by field_simp)
    · refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      have : t ≠ 0 := by linarith [ht.1]
      have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hU : ∫ t in Ioi 2, h t = (∫ t in Ioc 2 x, h t) + ∫ t in Ioi x, h t := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hH2.mono_set Ioc_subset_Ioi_self) hHx]
  have hT : |∫ t in Ioi x, h t| ≤ K * (Real.log x)⁻¹ := by
    have hb : ‖∫ t in Ioi x, h t‖ ≤ ∫ t in Ioi x, K * (t⁻¹ / Real.log t ^ 2) := by
      refine norm_integral_le_of_norm_le ((integrableOn_tail hx1).const_mul K) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht2 : 2 ≤ t := by linarith [show x < t from ht]
      have hl : 0 < Real.log t := Real.log_pos (by linarith)
      rw [h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
        abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc]
      calc t⁻¹ * (|S t - Real.log t| / Real.log t ^ 2) ≤ t⁻¹ * (K / Real.log t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK t ht2) (by positivity))
              (inv_nonneg.mpr (by linarith))
        _ = K * (t⁻¹ / Real.log t ^ 2) := by ring
    rw [integral_const_mul, integral_tail hx1, Real.norm_eq_abs] at hb
    exact hb
  have hR : |(Real.log x)⁻¹ * (S x - Real.log x)| ≤ K * (Real.log x)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlx), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK x hx) (inv_nonneg.mpr hlx.le)
  have hSx : (Real.log x)⁻¹ * S x = 1 + (Real.log x)⁻¹ * (S x - Real.log x) := by
    field_simp; ring
  rw [hJ, hLL, hSx, div_eq_mul_inv]
  have key : 1 + (Real.log x)⁻¹ * (S x - Real.log x)
      - -((Real.log (Real.log x) - Real.log (Real.log 2)) + ∫ t in Ioc 2 x, h t)
      - Real.log (Real.log x) - (1 - Real.log (Real.log 2) + I)
      = (Real.log x)⁻¹ * (S x - Real.log x) - ∫ t in Ioi x, h t := by
    rw [hI, hU]; ring
  rw [key]
  have := abs_sub ((Real.log x)⁻¹ * (S x - Real.log x)) (∫ t in Ioi x, h t)
  linarith

end LeanClassics.MertensSecond
end
end
end

section

open Filter

-- The level-8p argument is from @sturdy4days's merged PR #20140.
-- Its Siegel lower-bound development and source notices are retained below.

/- From merged OMA #8180 (0675effa26d78cdd4eb11a9fd04c6c4ec6f10809), retaining the primitive
Siegel lower-bound dependency closure and original source notices. The two omitted Euler
factors for modulus 8p yield a lower bound of one quarter for the correction. -/
/- Adapted and modified from Whidden (7a1748306e026825ed6a5555516cc2f28989b2ac), PrimeNumberTheoremAnd, Robin1984 and openai/math (3344da59991ed94f9ba711217b29c1d760badfa6, BombieriVinogradov character blocks). Modified for the frozen H1 checker. Sources: kimihiro64/bombieri-vinogradov, kimihiro64/PrimeNumberTheoremAnd@0f15a38c619298b5cd786d39a84dd4bb8997324c, kimihiro64/Robin1984@bfa72aec0c25c8ee29cefe4449d778ff30412bee; openai/math. All four distribute the following Apache-2.0 license.
Authors: James Sundstrom
Authors: Matteo Cipollina
Authors: Michael Stoll
Authors: Robby Sneiderman
Authors: Stefan Kebekus, Matteo Cipollina
Copyright (c) 2024 James Sundstrom. All rights reserved.
Copyright (c) 2024 Michael Stoll. All rights reserved.
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Copyright (c) 2026. All rights reserved.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
 -/

section

section

open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]


end Rectangle










































end

section

open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)





noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im















def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module



































def HasSimplePolesOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, (-1 : ℤ) ≤ meromorphicOrderAt f z

lemma HasSimplePolesOn.mono {f : ℂ → ℂ} {s t : Set ℂ}
    (h : HasSimplePolesOn f t) (hst : s ⊆ t) : HasSimplePolesOn f s := by
  intro z hz
  exact h z (hst hz)

noncomputable def residue (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin z₀ {z₀}ᶜ) (fun z ↦ (z - z₀) * f z)

























end

section

open Filter Set Complex Real



end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz





end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz




end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz




end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz




end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Set

namespace BombieriVinogradov.SiegelWalfisz




end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz




end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz






end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz




end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz







end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set Topology

namespace BombieriVinogradov.SiegelWalfisz






end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz





end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz




end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz








end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz




end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz





end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz





end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz





end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz




end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set Topology

namespace BombieriVinogradov.SiegelWalfisz







end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz





end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

namespace Real


end Real

end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz





end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz




end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Set

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz






end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset

namespace BombieriVinogradov.SiegelWalfisz







end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz






end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz



end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz


end BombieriVinogradov.SiegelWalfisz

end
end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def quadraticCharacterFour : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem quadraticCharacterFour_sq : quadraticCharacterFour ^ 2 = 1 :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one

theorem quadraticCharacterFour_ne_one : quadraticCharacterFour ≠ 1 := by
  rw [quadraticCharacterFour, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  intro hone
  have hvalue := congrArg (fun chi : MulChar (ZMod 4) ℤ ↦ chi (3 : ℕ)) hone
  have hthree : ZMod.χ₄ (3 : ℕ) = -1 :=
    ZMod.χ₄_nat_three_mod_four (by norm_num)
  rw [hthree] at hvalue
  have hunit : IsUnit (3 : ZMod 4) := by decide
  have honeValue : (1 : MulChar (ZMod 4) ℤ) ((3 : ℕ) : ZMod 4) = 1 :=
    MulChar.one_apply hunit
  rw [honeValue] at hvalue
  norm_num at hvalue

theorem three_le_level_of_ne_one {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) : 3 ≤ N := by
  by_contra hN
  have hNle : N ≤ 2 := by omega
  interval_cases N
  · exact (NeZero.ne 0) rfl
  · exact hchi (Subsingleton.elim _ _)
  · apply hchi
    ext x
    have hx : x = 1 := Subsingleton.elim _ _
    subst x
    simp


theorem primitiveCharacter_ne_one {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp

theorem primitiveCharacter_sq_eq_one {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ^ 2 = 1) :
    chi.primitiveCharacter ^ 2 = 1 := by
  apply DirichletCharacter.changeLevel_injective chi.conductor_dvd_level
  rw [map_pow, chi.changeLevel_primitiveCharacter, hchi, map_one]

theorem three_le_conductor_of_ne_one {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    3 ≤ chi.conductor := by
  let _ : NeZero chi.conductor := ⟨chi.conductor_ne_zero⟩
  exact three_le_level_of_ne_one chi.primitiveCharacter
    (primitiveCharacter_ne_one chi hchi)

theorem quadraticCharacterFour_isPrimitive :
    DirichletCharacter.IsPrimitive quadraticCharacterFour := by
  rw [DirichletCharacter.IsPrimitive]
  have hlower := three_le_conductor_of_ne_one quadraticCharacterFour
    quadraticCharacterFour_ne_one
  have hdvd := quadraticCharacterFour.conductor_dvd_level
  have hupper : quadraticCharacterFour.conductor ≤ 4 :=
    Nat.le_of_dvd (by norm_num) hdvd
  interval_cases quadraticCharacterFour.conductor
  · norm_num at hdvd
  · rfl

theorem crossLevelMul_sq_eq_one {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchiSquare : chi ^ 2 = 1) (hpsiSquare : psi ^ 2 = 1) :
    DirichletCharacter.mul chi psi ^ 2 = 1 := by
  change (DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) chi *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) psi) ^ 2 = 1
  rw [mul_pow, ← map_pow, hchiSquare, map_one, ← map_pow, hpsiSquare, map_one, one_mul]

theorem crossLevelMul_ne_one_of_primitive_of_ne {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchi : DirichletCharacter.IsPrimitive chi)
    (hpsi : DirichletCharacter.IsPrimitive psi) (hNM : N ≠ M) :
    DirichletCharacter.mul chi psi ≠ 1 := by
  intro hmul
  change DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) chi *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) psi = 1 at hmul
  have hinv : DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) chi =
      (DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) psi)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  have hconductor := congrArg DirichletCharacter.conductor hinv
  rw [DirichletCharacter.conductor_changeLevel,
    DirichletCharacter.conductor_inv,
    DirichletCharacter.conductor_changeLevel,
    hchi, hpsi] at hconductor
  exact hNM hconductor

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem quadraticValue_cases {N : ℕ} (χ : DirichletCharacter ℂ N)
    (hχ : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr hχ n

end BombieriVinogradov.SiegelWalfisz

end

section

open scoped ComplexOrder

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def characterLevelCorrection {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (s : ℝ) : ℂ :=
  ∏ p ∈ N.primeFactors,
    (1 - chi.primitiveCharacter p * (p : ℂ) ^ (-(s : ℂ)))

theorem characterLevelCorrection_pos {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchiSquare : chi ^ 2 = 1)
    {s : ℝ} (hs : 0 < s) : 0 < characterLevelCorrection chi s := by
  rw [characterLevelCorrection]
  apply Finset.prod_pos
  intro p hp
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpgt : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
  have hpnonneg : (0 : ℝ) ≤ p := by positivity
  have hrpowPos : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by positivity) _
  have hrpowLt : (p : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hpgt (neg_neg_of_pos hs)
  rcases quadraticValue_cases chi.primitiveCharacter
      (primitiveCharacter_sq_eq_one chi hchiSquare) p with hzero | hone | hneg
  · simp [hzero]
  · rw [hone, one_mul, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_natCast p, ← Complex.ofReal_cpow hpnonneg (-s),
      ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.zero_lt_real.mpr (sub_pos.mpr hrpowLt)
  · rw [hneg, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_natCast p, ← Complex.ofReal_cpow hpnonneg (-s)]
    convert Complex.zero_lt_real.mpr (show 0 < 1 + (p : ℝ) ^ (-s) by positivity) using 1
    norm_num [Complex.ofReal_add]

theorem LFunction_eq_primitive_mul_correction {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) [NeZero chi.conductor]
    (hchi : chi ≠ 1) {s : ℝ} :
    chi.LFunction s =
      chi.primitiveCharacter.LFunction s * characterLevelCorrection chi s := by
  have hprimitive := primitiveCharacter_ne_one chi hchi
  have hchange := DirichletCharacter.LFunction_changeLevel chi.conductor_dvd_level
    chi.primitiveCharacter (s := (s : ℂ)) (.inl hprimitive)
  rw [chi.changeLevel_primitiveCharacter] at hchange
  exact hchange

end BombieriVinogradov.SiegelWalfisz

end

section

open Filter LSeries Set

namespace BombieriVinogradov.SiegelWalfisz

private theorem quadraticLFunction_im_eq_zero_of_one_lt_bv616 {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ^ 2 = 1)
    {x : ℝ} (hx : 1 < x) : (chi.LFunction x).im = 0 := by
  rw [DirichletCharacter.LFunction_eq_LSeries chi (by simpa using hx)]
  rw [LSeries, Complex.im_tsum (chi.LSeriesSummable_of_one_lt_re (by simpa using hx))]
  convert tsum_zero with n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    rcases quadraticValue_cases chi hchi n with hzero | hone | hneg
    · simp [hzero]
    · rw [hone, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
    · rw [hneg, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp

private theorem quadraticLFunction_im_eq_zero_at_one_bv616 {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ^ 2 = 1) (hchi_ne : chi ≠ 1) :
    (chi.LFunction 1).im = 0 := by
  let f : ℝ → ℝ := fun x ↦ (chi.LFunction x).im
  have hLcont : ContinuousAt chi.LFunction (1 : ℂ) :=
    (chi.differentiableAt_LFunction 1 (.inr hchi_ne)).continuousAt
  have hLreal : ContinuousAt (fun x : ℝ ↦ chi.LFunction x) 1 :=
    hLcont.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  have hfcont : ContinuousAt f 1 :=
    Complex.continuous_im.continuousAt.comp' hLreal
  have hlimit : Tendsto f (nhdsWithin 1 (Ioi 1)) (nhds (f 1)) :=
    hfcont.mono_left inf_le_left
  have hzero : Tendsto f (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadraticLFunction_im_eq_zero_of_one_lt_bv616 chi hchi hx).symm
  exact tendsto_nhds_unique hlimit hzero

theorem quadraticLFunction_one_re_pos {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ^ 2 = 1) (hchi_ne : chi ≠ 1) :
    0 < (chi.LFunction 1).re := by
  have habs : LSeries.abscissaOfAbsConv (chi ·) < ⊤ := by
    rw [DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne N) chi]
    exact EReal.coe_lt_top 1
  have hseries : Tendsto (fun x : ℝ ↦ LSeries (chi ·) x) atTop (nhds 1) := by
    simpa using LSeries.tendsto_atTop habs
  have hL : Tendsto (fun x : ℝ ↦ chi.LFunction x) atTop (nhds 1) := by
    apply hseries.congr'
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (DirichletCharacter.LFunction_eq_LSeries chi (by simpa using hx)).symm
  have hre : Tendsto (fun x : ℝ ↦ (chi.LFunction x).re) atTop (nhds 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp hL using 1 <;>
      simp [Function.comp_def]
  have heventuallyPos : ∀ᶠ x : ℝ in atTop, 0 < (chi.LFunction x).re :=
    hre (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨X, hXpos, hXone⟩ :=
    (heventuallyPos.and (eventually_gt_atTop (a := (1 : ℝ)))).exists
  by_contra hnot
  have himOne := quadraticLFunction_im_eq_zero_at_one_bv616 chi hchi hchi_ne
  have hreOne_ne : (chi.LFunction 1).re ≠ 0 := by
    intro hreOne
    apply chi.LFunction_apply_one_ne_zero hchi_ne
    apply Complex.ext
    · simpa using hreOne
    · simpa using himOne
  have hreOne_neg : (chi.LFunction 1).re < 0 :=
    lt_of_le_of_ne (le_of_not_gt hnot) hreOne_ne
  let f : ℝ → ℝ := fun x ↦ (chi.LFunction x).re
  have hfcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hLcont : ContinuousAt chi.LFunction (x : ℂ) :=
      (chi.differentiable_LFunction hchi_ne).continuous.continuousAt
    have hLreal : ContinuousAt (fun y : ℝ ↦ chi.LFunction y) x :=
      hLcont.comp_of_eq Complex.continuous_ofReal.continuousAt rfl
    exact Complex.continuous_re.continuousAt.comp' hLreal
  have hzeroMem : 0 ∈ Icc (f 1) (f X) := ⟨hreOne_neg.le, hXpos.le⟩
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hXone.le hfcont.continuousOn hzeroMem
  have himY : (chi.LFunction y).im = 0 := by
    rcases hy.1.eq_or_lt with rfl | hylt
    · exact himOne
    · exact quadraticLFunction_im_eq_zero_of_one_lt_bv616 chi hchi hylt
  have hLy : chi.LFunction y = 0 := by
    apply Complex.ext
    · simpa [f] using hfy
    · simpa using himY
  exact chi.LFunction_ne_zero_of_one_le_re (.inl hchi_ne) (by simpa using hy.1) hLy

theorem norm_quadraticLFunction_one_eq_re {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ^ 2 = 1) (hchi_ne : chi ≠ 1) :
    ‖chi.LFunction 1‖ = (chi.LFunction 1).re := by
  have him := quadraticLFunction_im_eq_zero_at_one_bv616 chi hchi hchi_ne
  have hre := quadraticLFunction_one_re_pos chi hchi hchi_ne
  rw [Complex.norm_def, Complex.normSq_apply, him]
  norm_num [← pow_two, Real.sqrt_sq_eq_abs, abs_of_pos hre]

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

abbrev BoundedDirichletCharacter (N : ℕ) :=
  Σ M : Fin (N + 1), DirichletCharacter ℂ M.val

noncomputable def finiteLevelValue (epsilon : ℝ) {N : ℕ}
    (entry : BoundedDirichletCharacter N) : ℝ := by
  classical
  exact if hlevel : 0 < entry.1.val then
      let _ : NeZero entry.1.val := ⟨hlevel.ne'⟩
      if hquadratic : entry.2 ^ 2 = 1 ∧ Ne entry.2 1 then
        (entry.2.LFunction 1).re * (entry.1.val : ℝ) ^ epsilon
      else
        1
    else
      1

theorem finiteLevelValue_pos (epsilon : ℝ) {N : ℕ}
    (entry : BoundedDirichletCharacter N) :
    0 < finiteLevelValue epsilon entry := by
  classical
  rw [finiteLevelValue]
  split
  · next hlevel =>
      let _ : NeZero entry.1.val := ⟨hlevel.ne'⟩
      split
      · next hquadratic =>
          have hlevelReal : (0 : ℝ) < (entry.1.val : ℕ) := by
            exact_mod_cast hlevel
          exact mul_pos
            (quadraticLFunction_one_re_pos entry.2 hquadratic.1 hquadratic.2)
            (Real.rpow_pos_of_pos hlevelReal epsilon)
      · norm_num
  · norm_num

noncomputable def finiteLevelValues (epsilon : ℝ) (N : ℕ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (BoundedDirichletCharacter N)).image
    (finiteLevelValue epsilon)

theorem finiteLevelValues_nonempty (epsilon : ℝ) (N : ℕ) :
    (finiteLevelValues epsilon N).Nonempty := by
  classical
  unfold finiteLevelValues
  exact Finset.image_nonempty.mpr Finset.univ_nonempty

noncomputable def finiteLevelConstant (epsilon : ℝ) (N : ℕ) : ℝ :=
  (finiteLevelValues epsilon N).min' (finiteLevelValues_nonempty epsilon N)

theorem finiteLevelConstant_pos (epsilon : ℝ) (N : ℕ) :
    0 < finiteLevelConstant epsilon N := by
  classical
  have hmem := Finset.min'_mem (finiteLevelValues epsilon N)
    (finiteLevelValues_nonempty epsilon N)
  unfold finiteLevelValues at hmem
  obtain ⟨entry, _, hentry⟩ := Finset.mem_image.mp hmem
  unfold finiteLevelConstant
  unfold finiteLevelValues
  rw [← hentry]
  exact finiteLevelValue_pos epsilon entry

theorem finiteLevelConstant_le_value {epsilon : ℝ} {N M : ℕ}
    [NeZero M] (hMN : M ≤ N) (hM : 3 ≤ M)
    (psi : DirichletCharacter ℂ M) (hpsiSquare : psi ^ 2 = 1)
    (hpsi : Ne psi 1) :
    finiteLevelConstant epsilon N * (M : ℝ) ^ (-epsilon) ≤
      (psi.LFunction 1).re := by
  classical
  let level : Fin (N + 1) := ⟨M, Nat.lt_succ_of_le hMN⟩
  let entry : BoundedDirichletCharacter N := ⟨level, psi⟩
  have hlevel : 0 < level.val := by
    dsimp [level]
    omega
  have hentryValue : finiteLevelValue epsilon entry =
      (psi.LFunction 1).re * (M : ℝ) ^ epsilon := by
    rw [finiteLevelValue]
    simp [entry, level, hlevel, hpsiSquare, hpsi]
  have hentryMem : finiteLevelValue epsilon entry ∈ finiteLevelValues epsilon N := by
    rw [finiteLevelValues]
    exact Finset.mem_image.mpr ⟨entry, Finset.mem_univ _, rfl⟩
  have hminimum : finiteLevelConstant epsilon N ≤ finiteLevelValue epsilon entry := by
    exact Finset.min'_le _ _ hentryMem
  rw [hentryValue] at hminimum
  have hMnonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hMpos : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hscaled := mul_le_mul_of_nonneg_right hminimum
    (Real.rpow_nonneg hMnonneg (-epsilon))
  calc
    finiteLevelConstant epsilon N * (M : ℝ) ^ (-epsilon) ≤
        ((psi.LFunction 1).re * (M : ℝ) ^ epsilon) *
          (M : ℝ) ^ (-epsilon) := hscaled
    _ = (psi.LFunction 1).re := by
      rw [mul_assoc, ← Real.rpow_add hMpos]
      norm_num

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def siegelLowerEndpoint (epsilon : ℝ) (D : ℕ) : ℝ :=
  max (7 / 8) (1 - epsilon / (2 * ((D : ℝ) + 1)))

theorem seven_eighths_le_siegelLowerEndpoint (epsilon : ℝ) (D : ℕ) :
    7 / 8 ≤ siegelLowerEndpoint epsilon D :=
  le_max_left _ _

theorem siegelLowerEndpoint_lt_one {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (D : ℕ) : siegelLowerEndpoint epsilon D < 1 := by
  apply max_lt
  · norm_num
  · have hdenominator : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have : 0 < epsilon / (2 * ((D : ℝ) + 1)) := div_pos hepsilon hdenominator
    linarith

theorem siegel_exponent_control {epsilon s : ℝ} (hepsilon : 0 < epsilon)
    (D : ℕ) (hs : siegelLowerEndpoint epsilon D ≤ s) :
    (D : ℝ) * (1 - s) + epsilon / 2 ≤ epsilon := by
  have hDnonneg : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hDplus : 0 < (D : ℝ) + 1 := by positivity
  have hrange : 1 - epsilon / (2 * ((D : ℝ) + 1)) ≤ s :=
    (le_max_right (7 / 8) (1 - epsilon / (2 * ((D : ℝ) + 1)))).trans hs
  have hgap : 1 - s ≤ epsilon / (2 * ((D : ℝ) + 1)) := by linarith
  have hscaled : (D : ℝ) * (1 - s) ≤
      (D : ℝ) * (epsilon / (2 * ((D : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hgap hDnonneg
  have hratio : (D : ℝ) / ((D : ℝ) + 1) ≤ 1 :=
    (div_le_one hDplus).2 (by linarith)
  have habsorb : (D : ℝ) * (epsilon / (2 * ((D : ℝ) + 1))) ≤ epsilon / 2 := by
    calc
      (D : ℝ) * (epsilon / (2 * ((D : ℝ) + 1))) =
          (epsilon / 2) * ((D : ℝ) / ((D : ℝ) + 1)) := by
        field_simp
      _ ≤ epsilon / 2 :=
        mul_le_of_le_one_right (div_nonneg hepsilon.le zero_le_two) hratio
  linarith

end BombieriVinogradov.SiegelWalfisz

end

section

open Metric Set

namespace BombieriVinogradov.SiegelWalfisz

def siegelCauchyCircle : Set ℂ := sphere 2 (3 / 2 : ℝ)


theorem siegelCauchyCircle_norm_sub_one_lower {s : ℂ}
    (hs : s ∈ siegelCauchyCircle) : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
  have hdist : dist s (2 : ℂ) = (3 / 2 : ℝ) := by
    simpa only [siegelCauchyCircle, mem_sphere] using hs
  have htriangle : dist s (2 : ℂ) ≤ dist s (1 : ℂ) + dist (1 : ℂ) (2 : ℂ) :=
    dist_triangle _ _ _
  rw [hdist] at htriangle
  simp only [Complex.dist_eq] at htriangle
  norm_num at htriangle
  have hone : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  try rw [hone] at htriangle
  linarith

theorem siegelCauchyCircle_ne_one {s : ℂ} (hs : s ∈ siegelCauchyCircle) : s ≠ 1 := by
  intro h
  subst s
  have hbound := siegelCauchyCircle_norm_sub_one_lower hs
  norm_num at hbound


end BombieriVinogradov.SiegelWalfisz

end

section

open Metric Set

namespace BombieriVinogradov.SiegelWalfisz

def siegelAnalyticDomain : Set ℂ := ball 2 (7 / 4 : ℝ)

theorem siegelCauchyCircle_subset_analyticDomain :
    siegelCauchyCircle ⊆ siegelAnalyticDomain := by
  intro s hs
  rw [siegelCauchyCircle, mem_sphere] at hs
  rw [siegelAnalyticDomain, mem_ball]
  linarith

theorem siegelAnalyticDomain_re_lower {s : ℂ} (hs : s ∈ siegelAnalyticDomain) :
    (1 / 4 : ℝ) < s.re := by
  have hnorm : ‖s - 2‖ < (7 / 4 : ℝ) := by
    simpa [siegelAnalyticDomain, mem_ball, Complex.dist_eq] using hs
  have hre : |s.re - 2| < (7 / 4 : ℝ) :=
    (Complex.abs_re_le_norm (s - 2)).trans_lt (by simpa using hnorm)
  linarith [neg_abs_le (s.re - 2)]

theorem siegelAnalyticDomain_norm_upper {s : ℂ} (hs : s ∈ siegelAnalyticDomain) :
    ‖s‖ < (15 / 4 : ℝ) := by
  have hdist : dist s (2 : ℂ) < (7 / 4 : ℝ) := by
    simpa only [siegelAnalyticDomain, mem_ball] using hs
  have htriangle : dist s (0 : ℂ) ≤ dist s (2 : ℂ) + dist (2 : ℂ) (0 : ℂ) :=
    dist_triangle _ _ _
  rw [Complex.dist_eq] at hdist
  simp only [Complex.dist_eq] at htriangle
  norm_num at htriangle
  linarith

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def characterLBlock {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)

theorem characterLBlock_recenter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    characterLBlock χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [characterLBlock]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]

theorem characterLBlock_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (characterLBlock χ k) siegelAnalyticDomain := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [show characterLBlock χ k = fun s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact characterLBlock_recenter χ hχ k s]
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [χ.map_zero' hN]
    simp
  · have hx : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        omega)
    have hy : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl hx)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl hy))).const_mul (χ j)

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

private theorem sum_zmod_val_inv_le_harmonic_bv622 (N : ℕ) [NeZero N] :
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) ≤ 2 * (harmonic N : ℝ) := by
  calc
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) = ∑ i : Fin N, ((i.val : ℝ)⁻¹) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
      intro i
      change ((i.val : ℝ)⁻¹) = ((((ZMod.finEquiv N) i).val : ℝ)⁻¹)
      congr 2
      obtain _ | n := N
      · exact (NeZero.ne 0 rfl).elim
      · rfl
    _ ≤ ∑ i : Fin N, 2 * ((((i.val + 1 : ℕ) : ℝ))⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · have hipos : (0 : ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero hi0
        have hisucc : (0 : ℝ) < i.val + 1 := by positivity
        rw [← one_div, ← div_eq_mul_inv]
        norm_num only [Nat.cast_add, Nat.cast_one]
        rw [div_le_div_iff₀ hipos hisucc]
        norm_num
        have hiNat : i.val + 1 ≤ 2 * i.val := by omega
        exact_mod_cast hiNat
    _ = 2 * (harmonic N : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_fin_eq_sum_range, harmonic, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp [Finset.mem_range.mp hx]

theorem norm_characterLBlock_zero_one_le {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    ‖characterLBlock chi 0 1‖ ≤ 2 * (1 + Real.log N) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hchi (Subsingleton.elim _ _)
  rw [characterLBlock]
  calc
    ‖∑ j : ZMod N, chi j * (((0 * N + j.val : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ ≤
        ∑ j : ZMod N, ‖chi j * (((0 * N + j.val : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : ZMod N, ((j.val : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [chi.map_zero' hN]
        simp
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        rw [norm_mul]
        calc
          ‖chi j‖ * ‖((0 * N + j.val : ℕ) : ℂ) ^ (-(1 : ℂ))‖ ≤
              1 * ‖((j.val : ℕ) : ℂ) ^ (-(1 : ℂ))‖ := by
            norm_num only [Nat.zero_mul, Nat.zero_add]
            exact mul_le_mul_of_nonneg_right (chi.norm_le_one j) (norm_nonneg _)
          _ = ((j.val : ℝ)⁻¹) := by
            rw [one_mul, show (-(1 : ℂ)) = ((-1 : ℝ) : ℂ) by norm_num,
              ← Complex.ofReal_natCast j.val,
              ← Complex.ofReal_cpow (Nat.cast_nonneg j.val) (-1), Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j.val) _),
              Real.rpow_neg_one]
    _ ≤ 2 * (harmonic N : ℝ) := sum_zmod_val_inv_le_harmonic_bv622 N
    _ ≤ 2 * (1 + Real.log N) := by
      gcongr
      exact harmonic_le_one_add_log N

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_cpow_neg_one_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ‖(x : ℂ) ^ ((-1 : ℝ) : ℂ) - (y : ℂ) ^ ((-1 : ℝ) : ℂ)‖ ≤
      (y - x) / x ^ 2 := by
  have hy : 0 < y := hx.trans_le hxy
  rw [← Complex.ofReal_cpow hx.le (-1), ← Complex.ofReal_cpow hy.le (-1),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.rpow_neg_one, Real.rpow_neg_one]
  have hinv : y⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hy hx).mpr hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hinv)]
  have hid : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by
    field_simp
  rw [hid, pow_two]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (mul_pos hx hx)
    (mul_le_mul_of_nonneg_left hxy hx.le)

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_characterLBlock_one_le {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖characterLBlock chi k 1‖ ≤ ((k : ℝ) ^ 2)⁻¹ := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hchi (Subsingleton.elim _ _)
  rw [characterLBlock_recenter chi hchi]
  calc
    ‖∑ j : ZMod N, chi j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-(1 : ℂ)) -
          (((k + 1) * N : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ ≤
        ∑ j : ZMod N, ‖chi j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-(1 : ℂ)) -
            (((k + 1) * N : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N, (((k : ℝ) ^ 2) * (N : ℝ))⁻¹ := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [chi.map_zero' hN]
        simp
        positivity
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        have hxNat : 0 < k * N + j.val := by omega
        have hxyNat : k * N + j.val ≤ (k + 1) * N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hlenNat : (k + 1) * N - (k * N + j.val) ≤ N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hkN : k * N ≤ k * N + j.val := Nat.le_add_right _ _
        have hx : (0 : ℝ) < (k * N + j.val : ℕ) := by exact_mod_cast hxNat
        have hxy : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast hxyNat
        have hlen : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub hxyNat]
          exact_mod_cast hlenNat
        have hkNreal : ((k * N : ℕ) : ℝ) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast hkN
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
        have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
        have hvar := norm_cpow_neg_one_sub_le hx hxy
        rw [norm_mul]
        calc
          ‖chi j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-(1 : ℂ)) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-(1 : ℂ))‖ ≤
              1 * (((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) /
                ((k * N + j.val : ℕ) : ℝ) ^ 2) := by
            have hvar' :
                ‖((k * N + j.val : ℕ) : ℂ) ^ (-(1 : ℂ)) -
                  (((k + 1) * N : ℕ) : ℂ) ^ (-(1 : ℂ))‖ ≤
                    ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) /
                      ((k * N + j.val : ℕ) : ℝ) ^ 2 := by
              rw [show (-(1 : ℂ)) = ((-1 : ℝ) : ℂ) by norm_num]
              simpa only [Complex.ofReal_natCast] using hvar
            exact mul_le_mul (chi.norm_le_one j) hvar'
              (by positivity) (by positivity)
          _ ≤ (N : ℝ) / ((k * N + j.val : ℕ) : ℝ) ^ 2 := by
            simpa using div_le_div_of_nonneg_right hlen (sq_nonneg _)
          _ ≤ (N : ℝ) / ((k * N : ℕ) : ℝ) ^ 2 := by
            have hkNposNat : 0 < k * N := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hk) (NeZero.pos N)
            have hdenpos : 0 < (((k * N : ℕ) : ℝ) ^ 2) := by
              exact pow_pos (by exact_mod_cast hkNposNat) 2
            have hsq : (((k * N : ℕ) : ℝ) ^ 2) ≤
                (((k * N + j.val : ℕ) : ℝ) ^ 2) := by
              nlinarith [show (0 : ℝ) ≤ (k * N : ℕ) by positivity]
            exact div_le_div_of_nonneg_left hNpos.le hdenpos hsq
          _ = (((k : ℝ) ^ 2) * (N : ℝ))⁻¹ := by
            norm_num [Nat.cast_mul]
            field_simp
    _ = ((k : ℝ) ^ 2)⁻¹ := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk))
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      field_simp

end BombieriVinogradov.SiegelWalfisz

end

section

open Set

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_cpow_neg_sub_le {s : ℂ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hre : (1 / 4 : ℝ) ≤ s.re) (hs : ‖s‖ ≤ (15 / 4 : ℝ)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (15 / 4 : ℝ) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at hre
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)))
      hs0).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc x y) :
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ (15 / 4 : ℝ) * x ^ (-5 / 4 : ℝ) := by
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
    have hpow_exp : t ^ (-s.re - 1) ≤ t ^ (-5 / 4 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact hx.trans ht.1
      · linarith
    have hpow_base : t ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) ht.1 (by norm_num)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    exact mul_le_mul hs (hpow_exp.trans hpow_base) (Real.rpow_nonneg htpos.le _) (by norm_num)
  have hmv := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmv
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((15 / 4 : ℝ) * x ^ (-5 / 4 : ℝ)) * (y - x) := hmv
    _ = (15 / 4 : ℝ) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def characterLBlockMajorant (N k : ℕ) : ℝ :=
  (15 / 4 : ℝ) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

theorem norm_characterLBlock_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (hs : s ∈ siegelAnalyticDomain) :
    ‖characterLBlock χ k s‖ ≤ characterLBlockMajorant N k := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [characterLBlock_recenter χ hχ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (15 / 4 : ℝ) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [χ.map_zero' hN]
        simp only [zero_mul, norm_zero]
        positivity
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        have hxoneNat : 1 ≤ k * N + j.val := by omega
        have hxyNat : k * N + j.val ≤ (k + 1) * N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hlenNat : (k + 1) * N - (k * N + j.val) ≤ N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hxkNat : k + 1 ≤ k * N + j.val := by
          have hNp := NeZero.pos N
          have hk : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k hNp
          omega
        have hxone : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast hxoneNat
        have hxy : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast hxyNat
        have hlen : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub hxyNat]
          exact_mod_cast hlenNat
        have hxk : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast hxkNat
        have hpow : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hxk (by norm_num)
        have hvar := norm_cpow_neg_sub_le hxone hxy
          (le_of_lt (siegelAnalyticDomain_re_lower hs))
          (le_of_lt (siegelAnalyticDomain_norm_upper hs))
        rw [norm_mul]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((15 / 4 : ℝ) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar (norm_nonneg _)
          _ ≤ 1 * ((15 / 4 : ℝ) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (15 / 4 : ℝ) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (15 / 4 : ℝ) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlen (by norm_num)) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (15 / 4 : ℝ) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = characterLBlockMajorant N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [characterLBlockMajorant]
      ring

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, characterLBlock χ k s

theorem characterLBlockMajorant_summable (N : ℕ) :
    Summable (characterLBlockMajorant N) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hp
  change Summable (fun k : ℕ ↦
    (15 / 4 : ℝ) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact hshift.mul_left ((15 / 4 : ℝ) * (N : ℝ) ^ 2)

theorem characterLBlockSeries_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (characterLBlockSeries χ) siegelAnalyticDomain := by
  change DifferentiableOn ℂ (fun s ↦ ∑' k : ℕ, characterLBlock χ k s)
    siegelAnalyticDomain
  exact Complex.differentiableOn_tsum_of_summable_norm
    (characterLBlockMajorant_summable N)
    (fun k ↦ characterLBlock_differentiableOn χ hχ k)
    (by exact Metric.isOpen_ball)
    (fun k s hs ↦ norm_characterLBlock_le χ hχ k hs)

theorem norm_characterLBlockSeries_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ siegelAnalyticDomain) :
    ‖characterLBlockSeries χ s‖ ≤ ∑' k : ℕ, characterLBlockMajorant N k := by
  rw [characterLBlockSeries]
  exact tsum_of_norm_bounded (characterLBlockMajorant_summable N).hasSum
    (fun k ↦ norm_characterLBlock_le χ hχ k hs)

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def characterLTailConstant : ℝ :=
  ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)

theorem characterLTail_summable :
    Summable (fun k : ℕ ↦ ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
  have hp : Summable (fun k : ℕ ↦ (((k : ℝ) ^ 2)⁻¹)) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  exact (summable_nat_add_iff 1).mpr hp

theorem characterLTailConstant_nonneg : 0 ≤ characterLTailConstant := by
  rw [characterLTailConstant]
  exact tsum_nonneg fun k ↦ by positivity

theorem characterLBlock_one_norm_summable {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    Summable (fun k : ℕ ↦ ‖characterLBlock chi k 1‖) := by
  have hs : (1 : ℂ) ∈ siegelAnalyticDomain := by
    rw [siegelAnalyticDomain, Metric.mem_ball]
    norm_num [Complex.dist_eq]
  exact (characterLBlockMajorant_summable N).of_nonneg_of_le
    (fun k ↦ norm_nonneg _) fun k ↦ norm_characterLBlock_le chi hchi k hs

set_option maxHeartbeats 4000000 in
theorem characterLBlock_tail_norm_le {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    ∑' k : ℕ, ‖characterLBlock chi (k + 1) 1‖ ≤ characterLTailConstant := by
  have hnorm := characterLBlock_one_norm_summable chi hchi
  have htailNorm : Summable (fun k : ℕ ↦ ‖characterLBlock chi (k + 1) 1‖) :=
    (summable_nat_add_iff 1).mpr hnorm
  rw [characterLTailConstant]
  exact htailNorm.tsum_le_tsum
    (fun k ↦ norm_characterLBlock_one_le chi hchi (Nat.le_add_left 1 k))
    characterLTail_summable

theorem norm_characterLBlockSeries_one_le {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    ‖characterLBlockSeries chi 1‖ ≤
      2 * (1 + Real.log N) + characterLTailConstant := by
  have hnorm := characterLBlock_one_norm_summable chi hchi
  rw [characterLBlockSeries]
  calc
    ‖∑' k : ℕ, characterLBlock chi k 1‖ ≤
        ∑' k : ℕ, ‖characterLBlock chi k 1‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ = ‖characterLBlock chi 0 1‖ +
        ∑' k : ℕ, ‖characterLBlock chi (k + 1) 1‖ := hnorm.tsum_eq_zero_add
    _ ≤ 2 * (1 + Real.log N) + characterLTailConstant :=
      add_le_add (norm_characterLBlock_zero_one_le chi hchi)
        (characterLBlock_tail_norm_le chi hchi)

end BombieriVinogradov.SiegelWalfisz

end

section

open Complex Filter LSeries Metric Set Topology

namespace BombieriVinogradov.SiegelWalfisz

theorem LFunction_eq_characterLBlockSeries_of_one_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = characterLBlockSeries χ s := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  have hzero : (fun n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' hN
  have hsum : Summable (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ hzero s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hterm (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have hcast : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have hsub (j : ZMod N) :
      Summable (fun k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ j.val + N * k) := by
      intro a b hab
      exact Nat.mul_left_cancel (NeZero.pos N) (Nat.add_left_cancel hab)
    have h := hsum.comp_injective hinj
    exact h.congr (hterm j)
  have hswap := Summable.tsum_finsetSum (s := Finset.univ)
    (fun j _hj ↦ hsub j)
  calc
    χ.LFunction s = LSeries (χ ·) s := DirichletCharacter.LFunction_eq_LSeries χ hs
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ hzero]
      congr 1
      funext n
      rw [Complex.cpow_neg, div_eq_mul_inv]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses hsum N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_congr (hterm j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using hswap.symm
    _ = characterLBlockSeries χ s := rfl

theorem LFunction_eq_characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ siegelAnalyticDomain) : χ.LFunction s = characterLBlockSeries χ s := by
  have hL : AnalyticOnNhd ℂ (χ.LFunction) siegelAnalyticDomain :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have hB : AnalyticOnNhd ℂ (characterLBlockSeries χ) siegelAnalyticDomain :=
    (characterLBlockSeries_differentiableOn χ hχ).analyticOnNhd Metric.isOpen_ball
  have h2 : (2 : ℂ) ∈ siegelAnalyticDomain := by
    rw [siegelAnalyticDomain, mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] characterLBlockSeries χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
    filter_upwards [hV] with z hz
    exact LFunction_eq_characterLBlockSeries_of_one_lt_re χ hχ hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hB
    (convex_ball (2 : ℂ) (7 / 4 : ℝ)).isPreconnected h2 heq hs

end BombieriVinogradov.SiegelWalfisz

end

section

open Metric Set

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def characterLLogBoundConstant : ℝ :=
  2 + characterLTailConstant

theorem characterLLogBoundConstant_pos : 0 < characterLLogBoundConstant := by
  rw [characterLLogBoundConstant]
  linarith [characterLTailConstant_nonneg]

theorem norm_LFunction_one_le_log {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    ‖chi.LFunction 1‖ ≤ characterLLogBoundConstant * (1 + Real.log N) := by
  have hs : (1 : ℂ) ∈ siegelAnalyticDomain := by
    rw [siegelAnalyticDomain, mem_ball]
    norm_num [Complex.dist_eq]
  have hlog : 1 ≤ 1 + Real.log N := by
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    linarith [Real.log_nonneg hN]
  rw [LFunction_eq_characterLBlockSeries chi hchi hs]
  calc
    ‖characterLBlockSeries chi 1‖ ≤
        2 * (1 + Real.log N) + characterLTailConstant :=
      norm_characterLBlockSeries_one_le chi hchi
    _ ≤ characterLLogBoundConstant * (1 + Real.log N) := by
      rw [characterLLogBoundConstant]
      nlinarith [characterLTailConstant_nonneg]

end BombieriVinogradov.SiegelWalfisz

end

section

open Metric Set

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def characterLAbsoluteMajorant (k : ℕ) : ℝ :=
  (15 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

noncomputable def characterLBoundConstant : ℝ :=
  1 + ∑' k : ℕ, characterLAbsoluteMajorant k

theorem characterLBoundConstant_pos : 0 < characterLBoundConstant := by
  have hnon : 0 ≤ ∑' k : ℕ, characterLAbsoluteMajorant k := by
    apply tsum_nonneg
    intro k
    rw [characterLAbsoluteMajorant]
    positivity
  rw [characterLBoundConstant]
  linarith

theorem norm_LFunction_le_square_on_analyticDomain {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ siegelAnalyticDomain) :
    ‖χ.LFunction s‖ ≤ characterLBoundConstant * (N : ℝ) ^ 2 := by
  rw [LFunction_eq_characterLBlockSeries χ hχ hs]
  apply (norm_characterLBlockSeries_le χ hχ hs).trans
  calc
    ∑' k : ℕ, characterLBlockMajorant N k =
        (N : ℝ) ^ 2 * ∑' k : ℕ, characterLAbsoluteMajorant k := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [characterLAbsoluteMajorant, characterLBlockMajorant]
      ring
    _ ≤ characterLBoundConstant * (N : ℝ) ^ 2 := by
      rw [mul_comm characterLBoundConstant]
      apply mul_le_mul_of_nonneg_left
      · rw [characterLBoundConstant]
        linarith
      · positivity


theorem norm_LFunction_one_le_square {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ characterLBoundConstant * (N : ℝ) ^ 2 := by
  apply norm_LFunction_le_square_on_analyticDomain χ hχ
  rw [siegelAnalyticDomain, mem_ball]
  norm_num [Complex.dist_eq]

end BombieriVinogradov.SiegelWalfisz

end

section

open ArithmeticFunction

namespace BombieriVinogradov.SiegelWalfisz

theorem arithmeticFunction_mul_apply_primePower (f g : ArithmeticFunction ℂ)
    {p r : ℕ} (hp : p.Prime) :
    (f * g) (p ^ r) = ∑ i ∈ Finset.range (r + 1), f (p ^ i) * g (p ^ (r - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ f x * g y),
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos]

noncomputable def characterPairArithmetic {N M : ℕ} (χ : DirichletCharacter ℂ N)
    (ψ : DirichletCharacter ℂ M) : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n ↦ χ n * ψ n

theorem toArithmeticFunction_apply_of_ne_zero (f : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    toArithmeticFunction f n = f n := by
  simp [toArithmeticFunction, hn]

theorem characterPairArithmetic_isMultiplicative {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    (characterPairArithmetic χ ψ).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m n} hm hn _ ↦ ?_⟩
  · simp [characterPairArithmetic, toArithmeticFunction]
  · simp [characterPairArithmetic, toArithmeticFunction, hm, hn, map_mul]
    ring

theorem arithmeticZeta_primePower {p i : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p ^ i) = 1 := by
  simp [hp.ne_zero]

theorem characterArithmetic_primePower {N : ℕ} (χ : DirichletCharacter ℂ N)
    {p i : ℕ} (hp : p.Prime) :
    toArithmeticFunction (χ ·) (p ^ i) = (χ p) ^ i := by
  rw [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero i hp.ne_zero), Nat.cast_pow,
    map_pow]

theorem characterPairArithmetic_primePower {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    {p i : ℕ} (hp : p.Prime) :
    characterPairArithmetic χ ψ (p ^ i) = (χ p * ψ p) ^ i := by
  have hpPow : p ^ i ≠ 0 := pow_ne_zero i hp.ne_zero
  rw [characterPairArithmetic, toArithmeticFunction_apply_of_ne_zero _ hpPow]
  simp only [Nat.cast_pow, map_pow, mul_pow]

noncomputable def siegelProductCoefficients {N M : ℕ} (χ : DirichletCharacter ℂ N)
    (ψ : DirichletCharacter ℂ M) : ArithmeticFunction ℂ :=
  ArithmeticFunction.zeta * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    characterPairArithmetic χ ψ

theorem siegelProductCoefficients_isMultiplicative {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    (siegelProductCoefficients χ ψ).IsMultiplicative := by
  exact (((isMultiplicative_zeta.natCast.mul χ.isMultiplicative_toArithmeticFunction).mul
    ψ.isMultiplicative_toArithmeticFunction).mul (characterPairArithmetic_isMultiplicative χ ψ))

theorem siegelProductCoefficients_grouped {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    siegelProductCoefficients χ ψ =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * toArithmeticFunction (χ ·)) *
        (toArithmeticFunction (ψ ·) * characterPairArithmetic χ ψ) := by
  rw [siegelProductCoefficients, mul_assoc]

theorem siegelProductCoefficients_grouped_swap {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    siegelProductCoefficients χ ψ =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * toArithmeticFunction (ψ ·)) *
        (toArithmeticFunction (χ ·) * characterPairArithmetic χ ψ) := by
  rw [siegelProductCoefficients]
  ring


end BombieriVinogradov.SiegelWalfisz

end

section

open ArithmeticFunction
open scoped ComplexOrder

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def localPairCoefficient (a b : ℂ) (r : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (r + 1), a ^ i * b ^ (r - i)

theorem arithmeticFunction_mul_apply_primePower_eq_localPair
    (f g : ArithmeticFunction ℂ) (a b : ℂ) {p r : ℕ} (hp : p.Prime)
    (hf : ∀ i : ℕ, f (p ^ i) = a ^ i) (hg : ∀ i : ℕ, g (p ^ i) = b ^ i) :
    (f * g) (p ^ r) = localPairCoefficient a b r := by
  rw [arithmeticFunction_mul_apply_primePower f g hp, localPairCoefficient]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf, hg]

theorem localPairCoefficient_comm (a b : ℂ) (r : ℕ) :
    localPairCoefficient a b r = localPairCoefficient b a r := by
  simpa [localPairCoefficient] using (Commute.all a b).geom_sum₂_comm (r + 1)

theorem localPairCoefficient_one_left_eq_geom (b : ℂ) (r : ℕ) :
    localPairCoefficient 1 b r = ∑ i ∈ Finset.range (r + 1), b ^ i := by
  calc
    localPairCoefficient 1 b r = localPairCoefficient b 1 r :=
      localPairCoefficient_comm 1 b r
    _ = ∑ i ∈ Finset.range (r + 1), b ^ i := by
      simp [localPairCoefficient]

theorem localPairCoefficient_one_left_nonneg (b : ℂ)
    (hb : b = 0 ∨ b = 1 ∨ b = -1) (r : ℕ) :
    0 ≤ localPairCoefficient 1 b r := by
  rw [localPairCoefficient_one_left_eq_geom]
  rcases hb with rfl | rfl | rfl
  · simp [zero_geom_sum]
  · simp only [one_geom_sum]
    exact_mod_cast Nat.zero_le (r + 1)
  · rw [neg_one_geom_sum]
    split_ifs <;> simp

theorem localPairCoefficient_one_right_nonneg (a : ℂ)
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (r : ℕ) :
    0 ≤ localPairCoefficient a 1 r := by
  rw [localPairCoefficient_comm]
  exact localPairCoefficient_one_left_nonneg a ha r

theorem localPairCoefficient_zero_zero_nonneg (r : ℕ) :
    0 ≤ localPairCoefficient 0 0 r := by
  cases r with
  | zero => simp [localPairCoefficient]
  | succ r =>
      rw [localPairCoefficient]
      apply Finset.sum_nonneg
      intro i hi
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · simp [zero_pow hi0]

theorem zeta_mul_character_primePower {N : ℕ} (χ : DirichletCharacter ℂ N)
    {p r : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * toArithmeticFunction (χ ·))
        (p ^ r) = localPairCoefficient 1 (χ p) r :=
  arithmeticFunction_mul_apply_primePower_eq_localPair _ _ _ _ hp
    (fun _ ↦ by simpa using arithmeticZeta_primePower hp)
    (fun _ ↦ characterArithmetic_primePower χ hp)

theorem character_mul_pair_primePower {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    {p r : ℕ} (hp : p.Prime) :
    (toArithmeticFunction (χ ·) * characterPairArithmetic χ ψ) (p ^ r) =
      localPairCoefficient (χ p) (χ p * ψ p) r :=
  arithmeticFunction_mul_apply_primePower_eq_localPair _ _ _ _ hp
    (fun _ ↦ characterArithmetic_primePower χ hp)
    (fun _ ↦ characterPairArithmetic_primePower χ ψ hp)

theorem character_right_mul_pair_primePower {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    {p r : ℕ} (hp : p.Prime) :
    (toArithmeticFunction (ψ ·) * characterPairArithmetic χ ψ) (p ^ r) =
      localPairCoefficient (ψ p) (χ p * ψ p) r :=
  arithmeticFunction_mul_apply_primePower_eq_localPair _ _ _ _ hp
    (fun _ ↦ characterArithmetic_primePower ψ hp)
    (fun _ ↦ characterPairArithmetic_primePower χ ψ hp)

end BombieriVinogradov.SiegelWalfisz

end

section

open ArithmeticFunction
open scoped ComplexOrder

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProductCoefficients_primePower_nonneg {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) {p r : ℕ} (hp : p.Prime) :
    0 ≤ siegelProductCoefficients χ ψ (p ^ r) := by
  rcases quadraticValue_cases χ hχ p with hχp | hχp | hχp
  · rw [siegelProductCoefficients_grouped_swap,
      arithmeticFunction_mul_apply_primePower _ _ hp]
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · rw [zeta_mul_character_primePower ψ hp]
      exact localPairCoefficient_one_left_nonneg _ (quadraticValue_cases ψ hψ p) i
    · rw [character_mul_pair_primePower χ ψ hp, hχp, zero_mul]
      exact localPairCoefficient_zero_zero_nonneg (r - i)
  · rw [siegelProductCoefficients_grouped_swap,
      arithmeticFunction_mul_apply_primePower _ _ hp]
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · rw [zeta_mul_character_primePower ψ hp]
      exact localPairCoefficient_one_left_nonneg _ (quadraticValue_cases ψ hψ p) i
    · rw [character_mul_pair_primePower χ ψ hp, hχp, one_mul]
      exact localPairCoefficient_one_left_nonneg _ (quadraticValue_cases ψ hψ p) (r - i)
  · rw [siegelProductCoefficients_grouped,
      arithmeticFunction_mul_apply_primePower _ _ hp]
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · rw [zeta_mul_character_primePower χ hp, hχp]
      exact localPairCoefficient_one_left_nonneg (-1) (Or.inr (Or.inr rfl)) i
    · rw [character_right_mul_pair_primePower χ ψ hp, hχp]
      rcases quadraticValue_cases ψ hψ p with hψp | hψp | hψp
      · rw [hψp]
        norm_num
        exact localPairCoefficient_zero_zero_nonneg (r - i)
      · rw [hψp]
        norm_num
        exact localPairCoefficient_one_left_nonneg (-1) (Or.inr (Or.inr rfl)) (r - i)
      · rw [hψp]
        norm_num
        exact localPairCoefficient_one_right_nonneg (-1) (Or.inr (Or.inr rfl)) (r - i)

end BombieriVinogradov.SiegelWalfisz

end

section

open scoped ComplexOrder

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProductCoefficients_nonneg {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (n : ℕ) :
    0 ≤ siegelProductCoefficients χ ψ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [ArithmeticFunction.map_zero, le_refl]
  · simpa only [(siegelProductCoefficients_isMultiplicative χ ψ).multiplicative_factorization
      _ hn] using!
      Finset.prod_nonneg fun p hp ↦
        siegelProductCoefficients_primePower_nonneg χ ψ hχ hψ
          (Nat.prime_of_mem_primeFactors hp)

theorem siegelProductCoefficients_one {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    siegelProductCoefficients χ ψ 1 = 1 :=
  (siegelProductCoefficients_isMultiplicative χ ψ).map_one

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem crossLevelMul_apply_nat {N M : ℕ} (χ : DirichletCharacter ℂ N)
    (ψ : DirichletCharacter ℂ M) (n : ℕ) :
    DirichletCharacter.mul χ ψ n = χ n * ψ n := by
  rw [DirichletCharacter.mul, MulChar.mul_apply]
  by_cases hN : n.Coprime N
  · by_cases hM : n.Coprime M
    · have hLcm : n.Coprime (N.lcm M) :=
        Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul N M) (hN.mul_right hM)
      have hLcmInt : IsCoprime (n : ℤ) (N.lcm M) :=
        Nat.isCoprime_iff_coprime.mpr hLcm
      have hχEval :
          DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) χ n = χ n := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ _ hLcmInt
      have hψEval :
          DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) ψ n = ψ n := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ _ hLcmInt
      rw [hχEval, hψEval]
    · have hLcm : ¬n.Coprime (N.lcm M) := fun h ↦
        hM (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_right N M) h)
      have hLcmInt : ¬IsCoprime (n : ℤ) (N.lcm M) := fun h ↦
        hLcm (Nat.isCoprime_iff_coprime.mp h)
      have hMInt : ¬IsCoprime (n : ℤ) M := fun h ↦
        hM (Nat.isCoprime_iff_coprime.mp h)
      have hLiftZero :
          DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) ψ n = 0 := by
        simpa using (DirichletCharacter.apply_eq_zero_iff _ _).mpr hLcmInt
      have hZero : ψ n = 0 := by
        simpa using (DirichletCharacter.apply_eq_zero_iff _ _).mpr hMInt
      rw [hLiftZero, hZero, mul_zero, mul_zero]
  · have hLcm : ¬n.Coprime (N.lcm M) := fun h ↦
      hN (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_left N M) h)
    have hLcmInt : ¬IsCoprime (n : ℤ) (N.lcm M) := fun h ↦
      hLcm (Nat.isCoprime_iff_coprime.mp h)
    have hNInt : ¬IsCoprime (n : ℤ) N := fun h ↦
      hN (Nat.isCoprime_iff_coprime.mp h)
    have hLiftZero :
        DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) χ n = 0 := by
      simpa using (DirichletCharacter.apply_eq_zero_iff _ _).mpr hLcmInt
    have hZero : χ n = 0 := by
      simpa using (DirichletCharacter.apply_eq_zero_iff _ _).mpr hNInt
    rw [hLiftZero, hZero, zero_mul, zero_mul]

end BombieriVinogradov.SiegelWalfisz

end

section

open ArithmeticFunction
open LSeries

namespace BombieriVinogradov.SiegelWalfisz

theorem characterPairArithmetic_eq_crossLevel {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    characterPairArithmetic χ ψ =
      toArithmeticFunction (DirichletCharacter.mul χ ψ ·) := by
  rw [characterPairArithmetic]
  apply toArithmeticFunction_congr
  intro n _
  exact (crossLevelMul_apply_nat χ ψ n).symm

theorem characterArithmetic_LSeriesSummable {N : ℕ}
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (toArithmeticFunction (χ ·)) s := by
  exact (LSeriesSummable_congr s fun hn ↦
    (χ.apply_eq_toArithmeticFunction_apply hn).symm).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs)

theorem characterPairArithmetic_LSeriesSummable {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (characterPairArithmetic χ ψ) s := by
  rw [characterPairArithmetic_eq_crossLevel]
  exact characterArithmetic_LSeriesSummable (DirichletCharacter.mul χ ψ) hs

theorem siegelProductCoefficients_LSeriesSummable {N M : ℕ}
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (siegelProductCoefficients χ ψ) s := by
  rw [siegelProductCoefficients]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs)
        (characterArithmetic_LSeriesSummable χ hs))
      (characterArithmetic_LSeriesSummable ψ hs))
    (characterPairArithmetic_LSeriesSummable χ ψ hs)

end BombieriVinogradov.SiegelWalfisz

end

section

open ArithmeticFunction
open LSeries

namespace BombieriVinogradov.SiegelWalfisz

theorem characterArithmetic_LSeries_eq_LFunction {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (toArithmeticFunction (χ ·)) s = χ.LFunction s := by
  rw [LSeries_congr (fun hn ↦ (χ.apply_eq_toArithmeticFunction_apply hn).symm) s]
  exact (DirichletCharacter.LFunction_eq_LSeries χ hs).symm

theorem characterPairArithmetic_LSeries_eq_LFunction {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (characterPairArithmetic χ ψ) s =
      (DirichletCharacter.mul χ ψ).LFunction s := by
  rw [characterPairArithmetic_eq_crossLevel]
  exact characterArithmetic_LSeries_eq_LFunction (DirichletCharacter.mul χ ψ) hs

theorem siegelProduct_LSeries_eq {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (siegelProductCoefficients χ ψ) s =
      riemannZeta s * χ.LFunction s * ψ.LFunction s *
        (DirichletCharacter.mul χ ψ).LFunction s := by
  have hzeta : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have hχ := characterArithmetic_LSeriesSummable χ hs
  have hψ := characterArithmetic_LSeriesSummable ψ hs
  have hpair := characterPairArithmetic_LSeriesSummable χ ψ hs
  rw [siegelProductCoefficients,
    ArithmeticFunction.LSeries_mul'
      (ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul hzeta hχ) hψ) hpair,
    ArithmeticFunction.LSeries_mul'
      (ArithmeticFunction.LSeriesSummable_mul hzeta hχ) hψ,
    ArithmeticFunction.LSeries_mul' hzeta hχ,
    characterArithmetic_LSeries_eq_LFunction χ hs,
    characterArithmetic_LSeries_eq_LFunction ψ hs,
    characterPairArithmetic_LSeries_eq_LFunction χ ψ hs]
  simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
    ← ArithmeticFunction.natCoe_apply]

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def siegelLProduct {N M : ℕ} [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  χ.LFunction s * ψ.LFunction s * (DirichletCharacter.mul χ ψ).LFunction s

noncomputable def siegelProductResidue {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)] (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) : ℂ :=
  χ.LFunction 1 * ψ.LFunction 1 * (DirichletCharacter.mul χ ψ).LFunction 1

theorem siegelLProduct_differentiable {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)] (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hmul : DirichletCharacter.mul χ ψ ≠ 1) :
    Differentiable ℂ (siegelLProduct χ ψ) := by
  exact ((DirichletCharacter.differentiable_LFunction hχ).mul
    (DirichletCharacter.differentiable_LFunction hψ)).mul
      (DirichletCharacter.differentiable_LFunction hmul)

theorem siegelLProduct_one {N M : ℕ} [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    siegelLProduct χ ψ 1 = siegelProductResidue χ ψ :=
  rfl

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def siegelResidueBoundConstant : ℝ := characterLBoundConstant ^ 3

theorem siegelResidueBoundConstant_pos : 0 < siegelResidueBoundConstant := by
  rw [siegelResidueBoundConstant]
  exact pow_pos characterLBoundConstant_pos 3

theorem norm_siegelProductResidue_le {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)] (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hmul : DirichletCharacter.mul χ ψ ≠ 1) :
    ‖siegelProductResidue χ ψ‖ ≤
      siegelResidueBoundConstant * ((N : ℝ) * (M : ℝ)) ^ 4 := by
  have hχb := norm_LFunction_one_le_square χ hχ
  have hψb := norm_LFunction_one_le_square ψ hψ
  have hmulb := norm_LFunction_one_le_square (DirichletCharacter.mul χ ψ) hmul
  have hC : 0 ≤ characterLBoundConstant := characterLBoundConstant_pos.le
  have hNMpos : 0 < N * M := Nat.mul_pos (NeZero.pos N) (NeZero.pos M)
  have hlcmNat : N.lcm M ≤ N * M := Nat.le_of_dvd hNMpos (Nat.lcm_dvd_mul N M)
  have hlcm : ((N.lcm M : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    exact_mod_cast hlcmNat
  have hlcmSq : ((N.lcm M : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) * (M : ℝ)) ^ 2 := by
    gcongr
  rw [siegelProductResidue, norm_mul, norm_mul]
  calc
    ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ * ‖(DirichletCharacter.mul χ ψ).LFunction 1‖
        ≤ (characterLBoundConstant * (N : ℝ) ^ 2) *
            (characterLBoundConstant * (M : ℝ) ^ 2) *
              (characterLBoundConstant * ((N.lcm M : ℕ) : ℝ) ^ 2) := by
      have hχψ : ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ ≤
          (characterLBoundConstant * (N : ℝ) ^ 2) *
            (characterLBoundConstant * (M : ℝ) ^ 2) := by
        exact mul_le_mul hχb hψb (norm_nonneg _) (mul_nonneg hC (sq_nonneg _))
      exact mul_le_mul hχψ hmulb (norm_nonneg _) (mul_nonneg
        (mul_nonneg hC (sq_nonneg _)) (mul_nonneg hC (sq_nonneg _)))
    _ = characterLBoundConstant ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N.lcm M : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ characterLBoundConstant ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N : ℝ) * (M : ℝ)) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hlcmSq
        (mul_nonneg (pow_nonneg hC _) (sq_nonneg _))
    _ = siegelResidueBoundConstant * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      rw [siegelResidueBoundConstant]
      ring

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_siegelLProduct_le {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)] (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hmul : DirichletCharacter.mul χ ψ ≠ 1)
    {s : ℂ} (hs : s ∈ siegelCauchyCircle) :
    ‖siegelLProduct χ ψ s‖ ≤
      siegelResidueBoundConstant * ((N : ℝ) * (M : ℝ)) ^ 4 := by
  have hsDomain := siegelCauchyCircle_subset_analyticDomain hs
  have hχb := norm_LFunction_le_square_on_analyticDomain χ hχ hsDomain
  have hψb := norm_LFunction_le_square_on_analyticDomain ψ hψ hsDomain
  have hmulb := norm_LFunction_le_square_on_analyticDomain
    (DirichletCharacter.mul χ ψ) hmul hsDomain
  have hC : 0 ≤ characterLBoundConstant := characterLBoundConstant_pos.le
  have hNMpos : 0 < N * M := Nat.mul_pos (NeZero.pos N) (NeZero.pos M)
  have hlcmNat : N.lcm M ≤ N * M := Nat.le_of_dvd hNMpos (Nat.lcm_dvd_mul N M)
  have hlcm : ((N.lcm M : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    exact_mod_cast hlcmNat
  have hlcmSq : ((N.lcm M : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) * (M : ℝ)) ^ 2 := by
    gcongr
  rw [siegelLProduct, norm_mul, norm_mul]
  calc
    ‖χ.LFunction s‖ * ‖ψ.LFunction s‖ * ‖(DirichletCharacter.mul χ ψ).LFunction s‖
        ≤ (characterLBoundConstant * (N : ℝ) ^ 2) *
            (characterLBoundConstant * (M : ℝ) ^ 2) *
              (characterLBoundConstant * ((N.lcm M : ℕ) : ℝ) ^ 2) := by
      have hχψ : ‖χ.LFunction s‖ * ‖ψ.LFunction s‖ ≤
          (characterLBoundConstant * (N : ℝ) ^ 2) *
            (characterLBoundConstant * (M : ℝ) ^ 2) := by
        exact mul_le_mul hχb hψb (norm_nonneg _) (mul_nonneg hC (sq_nonneg _))
      exact mul_le_mul hχψ hmulb (norm_nonneg _) (mul_nonneg
        (mul_nonneg hC (sq_nonneg _)) (mul_nonneg hC (sq_nonneg _)))
    _ = characterLBoundConstant ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N.lcm M : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ characterLBoundConstant ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N : ℝ) * (M : ℝ)) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hlcmSq
        (mul_nonneg (pow_nonneg hC _) (sq_nonneg _))
    _ = siegelResidueBoundConstant * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      rw [siegelResidueBoundConstant]
      ring

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem zetaRegularized_differentiable : Differentiable ℂ riemannZeta₀ :=
  differentiable_riemannZeta₀

theorem riemannZeta_eq_pole_add_regularized {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ + riemannZeta₀ s :=
  riemannZeta_eq_inv_sub_add hs

end BombieriVinogradov.SiegelWalfisz

end

section

open Metric Set

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_zetaRegularized_circle_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ siegelCauchyCircle, ‖riemannZeta₀ s‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (2 : ℂ) (3 / 2 : ℝ)).bddAbove_image
    zetaRegularized_differentiable.continuous.norm.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro s hs
  exact (hM (mem_image_of_mem _ hs)).trans (le_max_right _ _)

theorem exists_riemannZeta_circle_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ siegelCauchyCircle, ‖riemannZeta s‖ ≤ C := by
  obtain ⟨C, hC, hregular⟩ := exists_zetaRegularized_circle_bound
  refine ⟨2 + C, by linarith, ?_⟩
  intro s hs
  have hdist := siegelCauchyCircle_norm_sub_one_lower hs
  have hnormpos : 0 < ‖s - 1‖ := lt_of_lt_of_le (by norm_num) hdist
  have hinv : ‖(s - 1)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have : 1 * ‖s - 1‖⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ hnormpos]
      linarith
    simpa using this
  rw [riemannZeta_eq_pole_add_regularized (siegelCauchyCircle_ne_one hs)]
  exact (norm_add_le _ _).trans ((add_le_add hinv (hregular s hs)).trans_eq (by ring))

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def entireDividedDifference (f : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  Function.update (fun z ↦ (f z - f c) / (z - c)) c (deriv f c)

theorem entireDividedDifference_apply_of_ne (f : ℂ → ℂ) {c z : ℂ} (hz : z ≠ c) :
    entireDividedDifference f c z = (f z - f c) / (z - c) := by
  rw [entireDividedDifference, Function.update_of_ne hz]

theorem entireDividedDifference_differentiableAt_of_ne (f : ℂ → ℂ) {c z : ℂ}
    (hf : Differentiable ℂ f) (hz : z ≠ c) :
    DifferentiableAt ℂ (entireDividedDifference f c) z := by
  apply DifferentiableAt.congr_of_eventuallyEq
  · have hconst : DifferentiableAt ℂ (fun _ : ℂ ↦ f c) z := by fun_prop
    have hden : DifferentiableAt ℂ (fun w : ℂ ↦ w - c) z := by fun_prop
    exact ((hf z).sub hconst).div hden (sub_ne_zero.mpr hz)
  · filter_upwards [eventually_ne_nhds hz] with w hw
    exact entireDividedDifference_apply_of_ne f hw

theorem entireDividedDifference_differentiable (f : ℂ → ℂ) (c : ℂ)
    (hf : Differentiable ℂ f) :
    Differentiable ℂ (entireDividedDifference f c) := by
  intro z
  rcases eq_or_ne z c with rfl | hz
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact entireDividedDifference_differentiableAt_of_ne f hf (by simpa using hw)
    · simpa [entireDividedDifference] using (hf z).hasDerivAt.continuousAt_div
  · exact entireDividedDifference_differentiableAt_of_ne f hf hz

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def siegelPoleSubtracted {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)] (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    ℂ → ℂ := fun s ↦
  riemannZeta₀ s * siegelLProduct χ ψ s +
    entireDividedDifference (siegelLProduct χ ψ) 1 s

theorem siegelProduct_sub_pole_entire {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)] (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hmul : DirichletCharacter.mul χ ψ ≠ 1) :
    Differentiable ℂ (siegelPoleSubtracted χ ψ) := by
  exact zetaRegularized_differentiable.mul (siegelLProduct_differentiable χ ψ hχ hψ hmul) |>.add
    (entireDividedDifference_differentiable _ _
      (siegelLProduct_differentiable χ ψ hχ hψ hmul))

theorem siegelPoleSubtracted_apply_of_ne {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)] (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : s ≠ 1) :
    siegelPoleSubtracted χ ψ s =
      riemannZeta s * siegelLProduct χ ψ s - siegelProductResidue χ ψ / (s - 1) := by
  rw [siegelPoleSubtracted, entireDividedDifference_apply_of_ne _ hs,
    siegelLProduct_one, riemannZeta_eq_pole_add_regularized hs]
  field_simp [sub_ne_zero.mpr hs]
  ring

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelPoleSubtracted_circle_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ {N M : ℕ} [NeZero N] [NeZero M] [NeZero (N.lcm M)]
        (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M),
        χ ≠ 1 → ψ ≠ 1 → DirichletCharacter.mul χ ψ ≠ 1 →
          ∀ {s : ℂ}, s ∈ siegelCauchyCircle →
            ‖siegelPoleSubtracted χ ψ s‖ ≤ C * ((N : ℝ) * (M : ℝ)) ^ K := by
  obtain ⟨CriemannZeta, hCriemannZeta, hzeta⟩ := exists_riemannZeta_circle_bound
  refine ⟨(CriemannZeta + 2) * siegelResidueBoundConstant,
    mul_pos (by linarith) siegelResidueBoundConstant_pos, 4, ?_⟩
  intro N M instN instM instLcm χ ψ hχ hψ hmul s hs
  have hL := norm_siegelLProduct_le χ ψ hχ hψ hmul hs
  have hres := norm_siegelProductResidue_le χ ψ hχ hψ hmul
  have hdist := siegelCauchyCircle_norm_sub_one_lower hs
  have hnormpos : 0 < ‖s - 1‖ := lt_of_lt_of_le (by norm_num) hdist
  have hinv : ‖s - 1‖⁻¹ ≤ 2 := by
    have : 1 * ‖s - 1‖⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ hnormpos]
      linarith
    simpa using this
  rw [siegelPoleSubtracted_apply_of_ne χ ψ (siegelCauchyCircle_ne_one hs)]
  calc
    ‖riemannZeta s * siegelLProduct χ ψ s - siegelProductResidue χ ψ / (s - 1)‖
        ≤ ‖riemannZeta s * siegelLProduct χ ψ s‖ +
          ‖siegelProductResidue χ ψ / (s - 1)‖ := norm_sub_le _ _
    _ = ‖riemannZeta s‖ * ‖siegelLProduct χ ψ s‖ +
          ‖siegelProductResidue χ ψ‖ * ‖s - 1‖⁻¹ := by
      rw [norm_mul, norm_div, div_eq_mul_inv]
    _ ≤ CriemannZeta * (siegelResidueBoundConstant * ((N : ℝ) * (M : ℝ)) ^ 4) +
          (siegelResidueBoundConstant * ((N : ℝ) * (M : ℝ)) ^ 4) * 2 := by
      apply add_le_add
      · exact mul_le_mul (hzeta s hs) hL (norm_nonneg _) hCriemannZeta.le
      · exact mul_le_mul hres hinv (inv_nonneg.mpr (norm_nonneg _))
          (mul_nonneg siegelResidueBoundConstant_pos.le (pow_nonneg (by positivity) _))
    _ = ((CriemannZeta + 2) * siegelResidueBoundConstant) * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      ring

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.ComplexAnalysis

noncomputable def taylorCoefficient (f : ℂ → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f c / (n.factorial : ℂ)

theorem norm_taylorCoefficient_le {f : ℂ → ℂ} {c : ℂ} {R C : ℝ}
    (n : ℕ) (hR : 0 < R) (hf : Differentiable ℂ f)
    (hC : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ C) :
    ‖taylorCoefficient f c n‖ ≤ C / R ^ n := by
  have hderiv := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n hR hf.diffContOnCl hC
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  rw [taylorCoefficient, norm_div]
  simp only [norm_natCast]
  calc
    ‖iteratedDeriv n f c‖ / n.factorial ≤
        (n.factorial * C / R ^ n) / n.factorial :=
      (div_le_div_iff_of_pos_right hfac).2 hderiv
    _ = C / R ^ n := by
      field_simp [Nat.factorial_ne_zero]

end BombieriVinogradov.ComplexAnalysis

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def siegelRegularCoefficient {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)] (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * BombieriVinogradov.ComplexAnalysis.taylorCoefficient
    (siegelPoleSubtracted χ ψ) 2 m

theorem norm_siegelRegularCoefficient {N M : ℕ} [NeZero N] [NeZero M]
    [NeZero (N.lcm M)] (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (m : ℕ) :
    ‖siegelRegularCoefficient χ ψ m‖ =
      ‖BombieriVinogradov.ComplexAnalysis.taylorCoefficient
        (siegelPoleSubtracted χ ψ) 2 m‖ := by
  rw [siegelRegularCoefficient, norm_mul, norm_pow, norm_neg]
  have hone : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  rw [hone, one_pow, one_mul]

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_siegelRegularCoefficient_le_of_circle_bound
    {N M : ℕ} [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hmul : DirichletCharacter.mul χ ψ ≠ 1)
    {C : ℝ} {K : ℕ}
    (hcircle : ∀ {s : ℂ}, s ∈ siegelCauchyCircle →
      ‖siegelPoleSubtracted χ ψ s‖ ≤ C * ((N : ℝ) * (M : ℝ)) ^ K)
    (m : ℕ) :
    ‖siegelRegularCoefficient χ ψ m‖ ≤
      C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
  rw [norm_siegelRegularCoefficient]
  have hcauchy := BombieriVinogradov.ComplexAnalysis.norm_taylorCoefficient_le
    m (by norm_num : (0 : ℝ) < 3 / 2)
    (siegelProduct_sub_pole_entire χ ψ hχ hψ hmul)
    (fun z hz ↦ hcircle hz)
  calc
    ‖BombieriVinogradov.ComplexAnalysis.taylorCoefficient
        (siegelPoleSubtracted χ ψ) 2 m‖
        ≤ (C * ((N : ℝ) * (M : ℝ)) ^ K) / (3 / 2 : ℝ) ^ m := hcauchy
    _ = C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
      rw [div_eq_mul_inv, ← inv_pow]
      norm_num

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProduct_coefficient_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ {N M : ℕ} [NeZero N] [NeZero M] [NeZero (N.lcm M)]
        (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M),
        χ ≠ 1 → ψ ≠ 1 → DirichletCharacter.mul χ ψ ≠ 1 →
          ∀ m : ℕ, ‖siegelRegularCoefficient χ ψ m‖ ≤
            C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
  obtain ⟨C, hC, K, hcircle⟩ := siegelPoleSubtracted_circle_bound
  refine ⟨C, hC, K, ?_⟩
  intro N M instN instM instLcm χ ψ hχ hψ hmul m
  exact norm_siegelRegularCoefficient_le_of_circle_bound χ ψ hχ hψ hmul
    (hcircle χ ψ hχ hψ hmul) m

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem hasSum_siegelRegularCoefficient {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchi : chi ≠ 1) (hpsi : psi ≠ 1)
    (hmul : DirichletCharacter.mul chi psi ≠ 1) (s : ℂ) :
    HasSum (fun m : ℕ => siegelRegularCoefficient chi psi m * (2 - s) ^ m)
      (siegelPoleSubtracted chi psi s) := by
  have h := Complex.hasSum_taylorSeries_of_entire
    (siegelProduct_sub_pole_entire chi psi hchi hpsi hmul) 2 s
  refine HasSum.congr_fun h (fun m => ?_)
  unfold siegelRegularCoefficient BombieriVinogradov.ComplexAnalysis.taylorCoefficient
  simp only [smul_eq_mul]
  have hpow : (s - 2) ^ m = (-1 : ℂ) ^ m * (2 - s) ^ m := by
    rw [show s - 2 = -(2 - s) by ring, neg_pow]
  rw [hpow]
  field_simp [Nat.factorial_ne_zero]

end BombieriVinogradov.SiegelWalfisz

end

section

open scoped ComplexOrder

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def siegelSourceCoefficient {N M : ℕ}
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * BombieriVinogradov.ComplexAnalysis.taylorCoefficient
    (LSeries (siegelProductCoefficients chi psi)) 2 m

theorem siegelSourceCoefficient_nonneg {N M : ℕ}
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchi : chi ^ 2 = 1) (hpsi : psi ^ 2 = 1) (m : ℕ) :
    0 ≤ siegelSourceCoefficient chi psi m := by
  have hsumm : LSeriesSummable (siegelProductCoefficients chi psi) (3 / 2 : ℂ) :=
    siegelProductCoefficients_LSeriesSummable chi psi (by norm_num)
  have habs : LSeries.abscissaOfAbsConv (siegelProductCoefficients chi psi) < (2 : ℝ) :=
    hsumm.abscissaOfAbsConv_le.trans_lt (by norm_num)
  have hderiv := LSeries.iteratedDeriv_alternating
    (siegelProductCoefficients_nonneg chi psi hchi hpsi) habs m
  have hfactorial : (0 : ℂ) ≤ m.factorial := by positivity
  simpa [siegelSourceCoefficient,
    BombieriVinogradov.ComplexAnalysis.taylorCoefficient, mul_div_assoc] using
      div_nonneg hderiv hfactorial

theorem one_le_siegelSourceCoefficient_zero {N M : ℕ}
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchi : chi ^ 2 = 1) (hpsi : psi ^ 2 = 1) :
    (1 : ℂ) ≤ siegelSourceCoefficient chi psi 0 := by
  rw [siegelSourceCoefficient,
    BombieriVinogradov.ComplexAnalysis.taylorCoefficient]
  simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [LSeries]
  have hsumm : Summable (LSeries.term (siegelProductCoefficients chi psi) 2) :=
    siegelProductCoefficients_LSeriesSummable chi psi (by norm_num)
  calc
    (1 : ℂ) = ∑ n ∈ {1}, LSeries.term (siegelProductCoefficients chi psi) 2 n := by
      simp [LSeries.term_def, siegelProductCoefficients_one]
    _ ≤ ∑' n, LSeries.term (siegelProductCoefficients chi psi) 2 n :=
      hsumm.sum_le_tsum {1} fun n _ =>
        LSeries.term_nonneg (siegelProductCoefficients_nonneg chi psi hchi hpsi n) 2

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem pole_source_coefficient (residue : ℂ) (m : ℕ) :
    (-1 : ℂ) ^ m * BombieriVinogradov.ComplexAnalysis.taylorCoefficient
      (fun s : ℂ => residue / (s - 1)) 2 m = residue := by
  rw [BombieriVinogradov.ComplexAnalysis.taylorCoefficient,
    show (fun s : ℂ => residue / (s - 1)) = fun s : ℂ => residue * (s - 1)⁻¹ by
      funext s
      rw [div_eq_mul_inv],
    iteratedDeriv_const_mul_field]
  simp only [iteratedDeriv_eq_iterate]
  have hinv : deriv^[m] (fun s : ℂ => (s - 1)⁻¹) 2 =
      (-1 : ℂ) ^ m * m.factorial := by
    have h := congrFun (iter_deriv_inv_linear_sub m (1 : ℂ) 1) 2
    norm_num at h
    simpa using h
  rw [hinv]
  field_simp [Nat.factorial_ne_zero]
  have hsign : (((-1 : ℂ) ^ m) ^ 2) = 1 := by
    rw [← pow_mul]
    simp
  rw [hsign, one_mul]

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelSourceCoefficient_eq_regular_add_residue {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchi : chi ≠ 1) (hpsi : psi ≠ 1)
    (hmul : DirichletCharacter.mul chi psi ≠ 1) (m : ℕ) :
    siegelSourceCoefficient chi psi m =
      siegelRegularCoefficient chi psi m + siegelProductResidue chi psi := by
  let halfPlane : Set ℂ := {s | 1 < s.re}
  have hopen : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_re
  have htwo : (2 : ℂ) ∈ halfPlane := by norm_num [halfPlane]
  have heq : halfPlane.EqOn (LSeries (siegelProductCoefficients chi psi))
      (fun s => siegelPoleSubtracted chi psi s + siegelProductResidue chi psi / (s - 1)) := by
    intro s hs
    have hsone : s ≠ 1 := by
      intro h
      subst s
      norm_num [halfPlane] at hs
    rw [siegelProduct_LSeries_eq chi psi hs]
    change _ = siegelPoleSubtracted chi psi s + siegelProductResidue chi psi / (s - 1)
    rw [siegelPoleSubtracted_apply_of_ne chi psi hsone]
    rw [siegelLProduct]
    ring
  have hderiv := heq.iteratedDeriv_of_isOpen hopen m htwo
  have hregular : ContDiffAt ℂ m (siegelPoleSubtracted chi psi) 2 :=
    (siegelProduct_sub_pole_entire chi psi hchi hpsi hmul).contDiff.contDiffAt
  have hpole : ContDiffAt ℂ m
      (fun s : ℂ => siegelProductResidue chi psi / (s - 1)) 2 := by
    fun_prop (disch := norm_num)
  change iteratedDeriv m (LSeries (siegelProductCoefficients chi psi)) 2 =
    iteratedDeriv m
      (siegelPoleSubtracted chi psi +
        fun s : ℂ => siegelProductResidue chi psi / (s - 1)) 2 at hderiv
  rw [iteratedDeriv_add hregular hpole] at hderiv
  rw [siegelSourceCoefficient, siegelRegularCoefficient,
    BombieriVinogradov.ComplexAnalysis.taylorCoefficient,
    BombieriVinogradov.ComplexAnalysis.taylorCoefficient, hderiv]
  calc
    (-1 : ℂ) ^ m *
          ((iteratedDeriv m (siegelPoleSubtracted chi psi) 2 +
            iteratedDeriv m (fun s : ℂ => siegelProductResidue chi psi / (s - 1)) 2) /
            (m.factorial : ℂ)) =
        (-1 : ℂ) ^ m *
            (iteratedDeriv m (siegelPoleSubtracted chi psi) 2 / (m.factorial : ℂ)) +
          (-1 : ℂ) ^ m *
            (iteratedDeriv m (fun s : ℂ => siegelProductResidue chi psi / (s - 1)) 2 /
              (m.factorial : ℂ)) := by ring
    _ = (-1 : ℂ) ^ m *
          (iteratedDeriv m (siegelPoleSubtracted chi psi) 2 / (m.factorial : ℂ)) +
        siegelProductResidue chi psi := by
      have hpoleCoefficient := pole_source_coefficient (siegelProductResidue chi psi) m
      rw [BombieriVinogradov.ComplexAnalysis.taylorCoefficient] at hpoleCoefficient
      rw [hpoleCoefficient]

end BombieriVinogradov.SiegelWalfisz

end

section

open scoped ComplexOrder

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def siegelSourcePartialSum {N M : ℕ}
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (cutoff : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range cutoff, siegelSourceCoefficient chi psi m * (t : ℂ) ^ m

theorem one_le_siegelSourcePartialSum {N M : ℕ}
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchiSquare : chi ^ 2 = 1) (hpsiSquare : psi ^ 2 = 1)
    {cutoff : ℕ} (hcutoff : 0 < cutoff) {t : ℝ} (ht : 0 ≤ t) :
    (1 : ℂ) ≤ siegelSourcePartialSum chi psi cutoff t := by
  calc
    (1 : ℂ) ≤ siegelSourceCoefficient chi psi 0 :=
      one_le_siegelSourceCoefficient_zero chi psi hchiSquare hpsiSquare
    _ = siegelSourceCoefficient chi psi 0 * (t : ℂ) ^ 0 := by simp
    _ ≤ ∑ m ∈ Finset.range cutoff,
        siegelSourceCoefficient chi psi m * (t : ℂ) ^ m := by
      exact Finset.single_le_sum
        (fun m _ => mul_nonneg
          (siegelSourceCoefficient_nonneg chi psi hchiSquare hpsiSquare m)
          (pow_nonneg (by exact_mod_cast ht) m))
        (Finset.mem_range.mpr hcutoff)

theorem regularPartialSum_eq_source_sub_residue {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchi : chi ≠ 1) (hpsi : psi ≠ 1)
    (hmul : DirichletCharacter.mul chi psi ≠ 1)
    (cutoff : ℕ) (t : ℝ) :
    (∑ m ∈ Finset.range cutoff,
        siegelRegularCoefficient chi psi m * (t : ℂ) ^ m) =
      siegelSourcePartialSum chi psi cutoff t -
        siegelProductResidue chi psi * ∑ m ∈ Finset.range cutoff, (t : ℂ) ^ m := by
  rw [siegelSourcePartialSum]
  simp_rw [siegelSourceCoefficient_eq_regular_add_residue chi psi hchi hpsi hmul]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  ring

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def regularCoefficientTail
    (a : ℕ → ℂ) (cutoff : ℕ) (t : ℝ) : ℂ :=
  ∑' k : ℕ, a (cutoff + k) * (t : ℂ) ^ (cutoff + k)

theorem norm_regularCoefficientTail_le
    (a : ℕ → ℂ) {A t : ℝ} (cutoff : ℕ)
    (hA : 0 ≤ A) (ht0 : 0 ≤ t) (ht : t ≤ 9 / 8)
    (ha : ∀ m, ‖a m‖ ≤ A * (2 / 3 : ℝ) ^ m) :
    ‖regularCoefficientTail a cutoff t‖ ≤
      4 * A * (3 / 4 : ℝ) ^ cutoff := by
  have hterm (k : ℕ) :
      ‖a (cutoff + k) * (t : ℂ) ^ (cutoff + k)‖ ≤
        A * (3 / 4 : ℝ) ^ (cutoff + k) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc
      ‖a (cutoff + k)‖ * t ^ (cutoff + k) ≤
          (A * (2 / 3 : ℝ) ^ (cutoff + k)) * t ^ (cutoff + k) :=
        mul_le_mul_of_nonneg_right (ha _) (pow_nonneg ht0 _)
      _ = A * ((2 / 3 : ℝ) * t) ^ (cutoff + k) := by
        rw [mul_assoc, mul_pow]
      _ ≤ A * (3 / 4 : ℝ) ^ (cutoff + k) := by
        gcongr
        nlinarith
  have hgeom : HasSum (fun k : ℕ => (3 / 4 : ℝ) ^ k) 4 := by
    have h := hasSum_geometric_of_norm_lt_one (ξ := (3 / 4 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have hmajor : HasSum (fun k : ℕ => A * (3 / 4 : ℝ) ^ (cutoff + k))
      (4 * A * (3 / 4 : ℝ) ^ cutoff) := by
    have h := hgeom.mul_left (A * (3 / 4 : ℝ) ^ cutoff)
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using h
  exact tsum_of_norm_bounded hmajor hterm

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def siegelProductValue {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  riemannZeta s * siegelLProduct chi psi s

theorem siegelProductValue_eq_regular_add_pole {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    {s : ℂ} (hs : s ≠ 1) :
    siegelProductValue chi psi s =
      siegelPoleSubtracted chi psi s + siegelProductResidue chi psi / (s - 1) := by
  rw [siegelPoleSubtracted_apply_of_ne chi psi hs]
  unfold siegelProductValue
  ring

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProductValue_decomposition {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchi : chi ≠ 1) (hpsi : psi ≠ 1)
    (hmul : DirichletCharacter.mul chi psi ≠ 1)
    (cutoff : ℕ) {delta : ℝ} (hdelta : 0 < delta) :
    siegelProductValue chi psi (1 - delta) =
      siegelSourcePartialSum chi psi cutoff (1 + delta) +
        regularCoefficientTail (siegelRegularCoefficient chi psi) cutoff (1 + delta) -
          siegelProductResidue chi psi * ((1 + delta : ℝ) : ℂ) ^ cutoff / delta := by
  let s : ℂ := (1 - delta : ℝ)
  let t : ℝ := 1 + delta
  have hs : s ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    dsimp [s] at hre
    norm_num at hre
    linarith
  have hexpansion := hasSum_siegelRegularCoefficient chi psi hchi hpsi hmul s
  have hsplit : siegelPoleSubtracted chi psi s =
      (∑ m ∈ Finset.range cutoff, siegelRegularCoefficient chi psi m * (t : ℂ) ^ m) +
        regularCoefficientTail (siegelRegularCoefficient chi psi) cutoff t := by
    have hsum := hexpansion.summable.sum_add_tsum_nat_add cutoff
    rw [hexpansion.tsum_eq] at hsum
    have hst : (2 - s : ℂ) = t := by
      dsimp [s, t]
      push_cast
      ring
    rw [hst] at hsum
    simpa only [regularCoefficientTail, Nat.add_comm] using hsum.symm
  have hsdef : (1 : ℂ) - delta = s := by
    dsimp [s]
    push_cast
    rfl
  have htdef : 1 + delta = t := rfl
  rw [hsdef, htdef]
  rw [siegelProductValue_eq_regular_add_pole chi psi hs, hsplit]
  rw [regularPartialSum_eq_source_sub_residue chi psi hchi hpsi hmul]
  have ht : (t : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    dsimp [t] at hre
    norm_num at hre
    linarith
  rw [geom_sum_eq ht]
  dsimp [s, t]
  push_cast
  field_simp
  ring

end BombieriVinogradov.SiegelWalfisz

end

section

open scoped ComplexOrder

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProductValue_re_lower_bound {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchiSquare : chi ^ 2 = 1) (hpsiSquare : psi ^ 2 = 1)
    (hchi : chi ≠ 1) (hpsi : psi ≠ 1)
    (hmul : DirichletCharacter.mul chi psi ≠ 1)
    {A delta : ℝ} (hA : 0 ≤ A) (hdelta : 0 < delta) (hdeltaUpper : delta ≤ 1 / 8)
    {cutoff : ℕ} (hcutoff : 0 < cutoff)
    (hcoeff : ∀ m, ‖siegelRegularCoefficient chi psi m‖ ≤ A * (2 / 3 : ℝ) ^ m) :
    1 - (siegelProductResidue chi psi).re * (1 + delta) ^ cutoff / delta -
        4 * A * (3 / 4 : ℝ) ^ cutoff ≤
      (siegelProductValue chi psi (1 - delta)).re := by
  let partialSum := siegelSourcePartialSum chi psi cutoff (1 + delta)
  let tail := regularCoefficientTail (siegelRegularCoefficient chi psi) cutoff (1 + delta)
  have hpartialComplex : (1 : ℂ) ≤ partialSum :=
    one_le_siegelSourcePartialSum chi psi hchiSquare hpsiSquare hcutoff (by linarith)
  have hpartial : 1 ≤ partialSum.re := (Complex.le_def.mp hpartialComplex).1
  have htailNorm : ‖tail‖ ≤ 4 * A * (3 / 4 : ℝ) ^ cutoff :=
    norm_regularCoefficientTail_le (siegelRegularCoefficient chi psi) cutoff hA
      (by linarith) (by linarith) hcoeff
  have htailRe : -(4 * A * (3 / 4 : ℝ) ^ cutoff) ≤ tail.re := by
    exact (neg_le_neg htailNorm).trans ((abs_le.mp (Complex.abs_re_le_norm tail)).1)
  have hdecomp := congrArg Complex.re
    (siegelProductValue_decomposition chi psi hchi hpsi hmul cutoff hdelta)
  have hpowcast : (((1 + delta : ℝ) : ℂ) ^ cutoff) =
      (((1 + delta) ^ cutoff : ℝ) : ℂ) := by
    norm_cast
  have hbasecast : (1 : ℂ) + delta = ((1 + delta : ℝ) : ℂ) := by
    push_cast
    rfl
  have hpowRe : ((1 + (delta : ℂ)) ^ cutoff).re = (1 + delta) ^ cutoff := by
    rw [hbasecast, hpowcast]
    rfl
  have hpowIm : ((1 + (delta : ℂ)) ^ cutoff).im = 0 := by
    rw [hbasecast, hpowcast]
    rfl
  have hpoleRe :
      (siegelProductResidue chi psi * (((1 + delta : ℝ) : ℂ) ^ cutoff) / delta).re =
        (siegelProductResidue chi psi).re * (1 + delta) ^ cutoff / delta := by
    simp
    rw [hpowRe, hpowIm]
    ring
  rw [Complex.sub_re, Complex.add_re, hpoleRe] at hdecomp
  change (siegelProductValue chi psi (1 - delta)).re =
      partialSum.re + tail.re -
        (siegelProductResidue chi psi).re * (1 + delta) ^ cutoff / delta at hdecomp
  linarith

end BombieriVinogradov.SiegelWalfisz

end

section

open scoped ComplexOrder

open Filter
open Topology

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProductResidue_nonneg {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchiSquare : chi ^ 2 = 1) (hpsiSquare : psi ^ 2 = 1)
    (hchi : chi ≠ 1) (hpsi : psi ≠ 1)
    (hmul : DirichletCharacter.mul chi psi ≠ 1) :
    0 ≤ siegelProductResidue chi psi := by
  obtain ⟨C, _hC, K, hbound⟩ := siegelProduct_coefficient_bound
  let A : ℝ := C * ((N : ℝ) * (M : ℝ)) ^ K
  have hregular : Tendsto (fun m => siegelRegularCoefficient chi psi m)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg (siegelRegularCoefficient chi psi m))
      (fun m => hbound chi psi hchi hpsi hmul m) ?_
    have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(2 / 3 : ℝ)‖ < 1 by norm_num)
    have hconst : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) := tendsto_const_nhds
    have hmulZero := hconst.mul hpow
    simpa [A] using hmulZero
  have hsource : Tendsto (fun m => siegelSourceCoefficient chi psi m)
      atTop (𝓝 (siegelProductResidue chi psi)) := by
    have hseq : (fun m => siegelSourceCoefficient chi psi m) =
        fun m => siegelRegularCoefficient chi psi m + siegelProductResidue chi psi := by
      funext m
      exact siegelSourceCoefficient_eq_regular_add_residue chi psi hchi hpsi hmul m
    rw [hseq]
    simpa using hregular.add_const (siegelProductResidue chi psi)
  exact ge_of_tendsto hsource <| Eventually.of_forall fun m =>
    siegelSourceCoefficient_nonneg chi psi hchiSquare hpsiSquare m

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def siegelTruncationIndex (B Q : ℝ) (K : ℕ) : ℕ :=
  ⌈4 * Real.log (B * Q ^ K)⌉₊ + 1

theorem truncationIndex_lower {B Q : ℝ} {K : ℕ}
    (hB : 1 ≤ B) (hQ : 1 ≤ Q) :
    4 * Real.log (B * Q ^ K) < siegelTruncationIndex B Q K := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hQpow : 1 ≤ Q ^ K := one_le_pow₀ hQ
  have hX : 1 ≤ B * Q ^ K :=
    hB.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hQpow hB0)
  have hlog : 0 ≤ 4 * Real.log (B * Q ^ K) :=
    mul_nonneg (by norm_num) (Real.log_nonneg hX)
  unfold siegelTruncationIndex
  rw [Nat.cast_add, Nat.cast_one]
  have hceil := Nat.le_ceil (4 * Real.log (B * Q ^ K))
  exact hceil.trans_lt (lt_add_one _)

theorem truncationIndex_upper {B Q : ℝ} {K : ℕ}
    (hB : 1 ≤ B) (hQ : 1 ≤ Q) :
    (siegelTruncationIndex B Q K : ℝ) <
      4 * Real.log (B * Q ^ K) + 2 := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hQpow : 1 ≤ Q ^ K := one_le_pow₀ hQ
  have hX : 1 ≤ B * Q ^ K :=
    hB.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hQpow hB0)
  have hlog : 0 ≤ 4 * Real.log (B * Q ^ K) :=
    mul_nonneg (by norm_num) (Real.log_nonneg hX)
  unfold siegelTruncationIndex
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one hlog]

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem truncationPoleGrowth {B Q delta : ℝ} {K : ℕ}
    (hB : 1 ≤ B) (hQ : 1 ≤ Q) (hdelta0 : 0 ≤ delta) (hdelta : delta ≤ 1 / 8) :
    (1 + delta) ^ siegelTruncationIndex B Q K ≤
      Real.exp 2 * B * Q ^ ((4 * K : ℝ) * delta) := by
  let cutoff := siegelTruncationIndex B Q K
  let X := B * Q ^ K
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hXpos : 0 < X := mul_pos (zero_lt_one.trans_le hB) (pow_pos hQpos K)
  have hcutoff := truncationIndex_upper (K := K) hB hQ
  have hmul : (cutoff : ℝ) * delta ≤
      (4 * Real.log X + 2) * delta :=
    mul_le_mul_of_nonneg_right hcutoff.le hdelta0
  have hexponent : (cutoff : ℝ) * delta ≤ 4 * delta * Real.log X + 2 := by
    calc
      (cutoff : ℝ) * delta ≤ (4 * Real.log X + 2) * delta := hmul
      _ ≤ 4 * delta * Real.log X + 2 := by nlinarith
  have hbase : 1 + delta ≤ Real.exp delta := by
    simpa only [add_comm] using Real.add_one_le_exp delta
  have hbase0 : 0 ≤ 1 + delta := by linarith
  have hpow : (1 + delta) ^ cutoff ≤ (Real.exp delta) ^ cutoff := by
    exact pow_le_pow_left₀ hbase0 hbase cutoff
  calc
    (1 + delta) ^ cutoff ≤ (Real.exp delta) ^ cutoff := hpow
    _ = Real.exp ((cutoff : ℝ) * delta) := by
      rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (4 * delta * Real.log X + 2) := Real.exp_le_exp.mpr hexponent
    _ = Real.exp 2 * X ^ (4 * delta) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hXpos]
      have harg : 4 * delta * Real.log X = Real.log X * (4 * delta) := by ring
      rw [harg]
      ring
    _ ≤ Real.exp 2 * B * Q ^ ((4 * K : ℝ) * delta) := by
      have hBrpow : B ^ (4 * delta) ≤ B := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hB (by nlinarith : 4 * delta ≤ 1)
      have hQrpow : (Q ^ K) ^ (4 * delta) = Q ^ ((4 * K : ℝ) * delta) := by
        calc
          (Q ^ K) ^ (4 * delta) = (Q ^ (4 * delta)) ^ K :=
            (Real.rpow_pow_comm hQ0 (4 * delta) K).symm
          _ = Q ^ ((4 * delta) * K) :=
            (Real.rpow_mul_natCast hQ0 (4 * delta) K).symm
          _ = Q ^ ((4 * K : ℝ) * delta) := by
            congr 1
            ring
      dsimp [X]
      rw [Real.mul_rpow hB0 (pow_nonneg hQ0 K), hQrpow]
      have hQnonneg : 0 ≤ Q ^ ((4 * K : ℝ) * delta) := Real.rpow_nonneg hQ0 _
      calc
        Real.exp 2 * (B ^ (4 * delta) * Q ^ ((4 * K : ℝ) * delta)) ≤
            Real.exp 2 * (B * Q ^ ((4 * K : ℝ) * delta)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hBrpow hQnonneg) (Real.exp_nonneg 2)
        _ = Real.exp 2 * B * Q ^ ((4 * K : ℝ) * delta) := by ring

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem truncationTail_lt_half {A B Q : ℝ} {K : ℕ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hAB : 8 * A ≤ B) (hQ : 1 ≤ Q) :
    4 * A * Q ^ K * (3 / 4 : ℝ) ^ siegelTruncationIndex B Q K < 1 / 2 := by
  let cutoff := siegelTruncationIndex B Q K
  let X := B * Q ^ K
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hQpowpos : 0 < Q ^ K := pow_pos hQpos K
  have hXpos : 0 < X := mul_pos hBpos hQpowpos
  have hbase : Real.log (3 / 4 : ℝ) ≤ -1 / 4 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (3 / 4 : ℝ) by norm_num)
    norm_num at h ⊢
    exact h
  have hcutoff : 4 * Real.log X < (cutoff : ℝ) := by
    exact truncationIndex_lower hB hQ
  have hcutoff0 : 0 ≤ (cutoff : ℝ) := by positivity
  have hexponent : Real.log (3 / 4 : ℝ) * (cutoff : ℝ) < -Real.log X := by
    calc
      Real.log (3 / 4 : ℝ) * (cutoff : ℝ) ≤
          (-1 / 4 : ℝ) * (cutoff : ℝ) :=
        mul_le_mul_of_nonneg_right hbase hcutoff0
      _ < -Real.log X := by nlinarith
  have hpow : (3 / 4 : ℝ) ^ cutoff < 1 / X := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    have h := Real.exp_lt_exp.mpr hexponent
    rw [Real.exp_neg, Real.exp_log hXpos] at h
    simpa only [inv_eq_one_div] using h
  rcases hA.eq_or_lt with rfl | hApos
  · norm_num
  · have hpref : 0 < 4 * A * Q ^ K := mul_pos (mul_pos (by norm_num) hApos) hQpowpos
    calc
      4 * A * Q ^ K * (3 / 4 : ℝ) ^ cutoff <
          4 * A * Q ^ K * (1 / X) := mul_lt_mul_of_pos_left hpow hpref
      _ = 4 * A / B := by
        dsimp [X]
        field_simp
      _ ≤ 1 / 2 := by
        rw [div_le_iff₀ hBpos]
        nlinarith

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelTruncation_spec {A B Q delta : ℝ} {K : ℕ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hAB : 8 * A ≤ B) (hQ : 1 ≤ Q)
    (hdelta0 : 0 ≤ delta) (hdelta : delta ≤ 1 / 8) :
    4 * A * Q ^ K * (3 / 4 : ℝ) ^ siegelTruncationIndex B Q K < 1 / 2 ∧
      (1 + delta) ^ siegelTruncationIndex B Q K ≤
        Real.exp 2 * B * Q ^ ((4 * K : ℝ) * delta) :=
  ⟨truncationTail_lt_half hA hB hAB hQ,
    truncationPoleGrowth hB hQ hdelta0 hdelta⟩

end BombieriVinogradov.SiegelWalfisz

end

section

open scoped ComplexOrder

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProduct_pos_of_coefficient_bound {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchiSquare : chi ^ 2 = 1) (hpsiSquare : psi ^ 2 = 1)
    (hchi : chi ≠ 1) (hpsi : psi ≠ 1)
    (hmul : DirichletCharacter.mul chi psi ≠ 1)
    {C B Q delta : ℝ} {K : ℕ}
    (hC : 0 < C) (hB : 1 ≤ B) (hCB : 8 * C ≤ B) (hQ : 1 ≤ Q)
    (hdelta : 0 < delta) (hdeltaUpper : delta ≤ 1 / 8)
    (hcoeff : ∀ m, ‖siegelRegularCoefficient chi psi m‖ ≤
      C * Q ^ K * (2 / 3 : ℝ) ^ m)
    (hsmall : 2 * (Real.exp 2 * B) * (siegelProductResidue chi psi).re *
      Q ^ ((4 * K : ℝ) * delta) < delta) :
    0 < (siegelProductValue chi psi (1 - delta)).re := by
  let cutoff := siegelTruncationIndex B Q K
  have hcutoff : 0 < cutoff := by
    dsimp [cutoff, siegelTruncationIndex]
    omega
  have hresidue := siegelProductResidue_nonneg chi psi hchiSquare hpsiSquare hchi hpsi hmul
  have hresidueRe : 0 ≤ (siegelProductResidue chi psi).re :=
    (Complex.le_def.mp hresidue).1
  have htruncation := siegelTruncation_spec (K := K)
    hC.le hB hCB hQ hdelta.le hdeltaUpper
  have htail : 4 * (C * Q ^ K) * (3 / 4 : ℝ) ^ cutoff < 1 / 2 := by
    simpa only [mul_assoc] using htruncation.1
  have hpoleGrowth : (1 + delta) ^ cutoff ≤
      Real.exp 2 * B * Q ^ ((4 * K : ℝ) * delta) := htruncation.2
  have hpoleNumerator :
      (siegelProductResidue chi psi).re * (1 + delta) ^ cutoff ≤
        (siegelProductResidue chi psi).re *
          (Real.exp 2 * B * Q ^ ((4 * K : ℝ) * delta)) :=
    mul_le_mul_of_nonneg_left hpoleGrowth hresidueRe
  have hpole :
      (siegelProductResidue chi psi).re * (1 + delta) ^ cutoff / delta < 1 / 2 := by
    calc
      (siegelProductResidue chi psi).re * (1 + delta) ^ cutoff / delta ≤
          (siegelProductResidue chi psi).re *
            (Real.exp 2 * B * Q ^ ((4 * K : ℝ) * delta)) / delta :=
        div_le_div_of_nonneg_right hpoleNumerator hdelta.le
      _ < 1 / 2 := by
        rw [div_lt_iff₀ hdelta]
        ring_nf at hsmall ⊢
        linarith
  have hlower := siegelProductValue_re_lower_bound chi psi hchiSquare hpsiSquare
    hchi hpsi hmul (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hQ) K))
    hdelta hdeltaUpper hcutoff hcoeff
  linarith

end BombieriVinogradov.SiegelWalfisz

end

section

open scoped ComplexOrder

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProduct_pos :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ {N M : ℕ} [NeZero N] [NeZero M] [NeZero (N.lcm M)]
        (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M),
        chi ^ 2 = 1 → psi ^ 2 = 1 → chi ≠ 1 → psi ≠ 1 →
          DirichletCharacter.mul chi psi ≠ 1 →
          ∀ s : ℝ, 7 / 8 ≤ s → s < 1 →
            C * ‖siegelProductResidue chi psi‖ <
              (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) →
              0 < (siegelProductValue chi psi s).re := by
  obtain ⟨C0, hC0, K, hcoeff⟩ := siegelProduct_coefficient_bound
  let B : ℝ := max 1 (8 * C0)
  have hB : 1 ≤ B := le_max_left _ _
  have hC0B : 8 * C0 ≤ B := le_max_right _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨2 * (Real.exp 2 * B), mul_pos (by norm_num) (mul_pos (Real.exp_pos 2) hBpos),
    4 * K, ?_⟩
  intro N M instN instM instLcm chi psi hchiSquare hpsiSquare hchi hpsi hmul s hsLower hsUpper hsmall
  let Q : ℝ := (N : ℝ) * (M : ℝ)
  let delta : ℝ := 1 - s
  have hdelta : 0 < delta := sub_pos.mpr hsUpper
  have hdeltaUpper : delta ≤ 1 / 8 := by
    dsimp [delta]
    linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.pos M
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith [mul_le_mul hN hM (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ N)]
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hQ0 : 0 ≤ Q := hQpos.le
  have hresidue := siegelProductResidue_nonneg chi psi hchiSquare hpsiSquare hchi hpsi hmul
  have hresidueParts := Complex.le_def.mp hresidue
  have hnormResidue : ‖siegelProductResidue chi psi‖ =
      (siegelProductResidue chi psi).re := by
    have habs := Complex.abs_re_eq_norm.mpr hresidueParts.2.symm
    rw [abs_of_nonneg hresidueParts.1] at habs
    exact habs.symm
  have hsourceSmall :
      2 * (Real.exp 2 * B) * (siegelProductResidue chi psi).re *
        Q ^ ((4 * K : ℝ) * delta) < delta := by
    have hsmall' : 2 * (Real.exp 2 * B) * (siegelProductResidue chi psi).re <
        delta * Q ^ (-((4 * K : ℝ) * delta)) := by
      simpa [Q, delta, hnormResidue] using hsmall
    have hpowPos : 0 < Q ^ ((4 * K : ℝ) * delta) := Real.rpow_pos_of_pos hQpos _
    calc
      2 * (Real.exp 2 * B) * (siegelProductResidue chi psi).re *
          Q ^ ((4 * K : ℝ) * delta) <
        (delta * Q ^ (-((4 * K : ℝ) * delta))) *
          Q ^ ((4 * K : ℝ) * delta) :=
        mul_lt_mul_of_pos_right hsmall' hpowPos
      _ = delta := by
        rw [Real.rpow_neg hQ0]
        field_simp
  have hpositive := siegelProduct_pos_of_coefficient_bound chi psi hchiSquare hpsiSquare
    hchi hpsi hmul hC0 hB hC0B hQ hdelta hdeltaUpper
    (fun m => by simpa [Q, mul_assoc] using hcoeff chi psi hchi hpsi hmul m) hsourceSmall
  simpa [delta] using hpositive

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

def IsSiegelPositivityPair (C : ℝ) (D : ℕ) : Prop :=
  0 < C ∧
    ∀ {N M : ℕ} [NeZero N] [NeZero M] [NeZero (N.lcm M)]
      (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M),
      chi ^ 2 = 1 → psi ^ 2 = 1 → chi ≠ 1 → psi ≠ 1 →
        DirichletCharacter.mul chi psi ≠ 1 →
        ∀ s : ℝ, 7 / 8 ≤ s → s < 1 →
          C * ‖siegelProductResidue chi psi‖ <
            (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) →
            0 < (siegelProductValue chi psi s).re

theorem exists_siegelPositivityPair :
    ∃ C : ℝ, ∃ D : ℕ, IsSiegelPositivityPair C D := by
  obtain ⟨C, hC, D, hpos⟩ := siegelProduct_pos
  exact ⟨C, D, hC, hpos⟩

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProductResidue_lower_of_nonpos {C : ℝ} {D : ℕ}
    (hpair : IsSiegelPositivityPair C D)
    {N M : ℕ} [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchiSquare : chi ^ 2 = 1) (hpsiSquare : psi ^ 2 = 1)
    (hchi : chi ≠ 1) (hpsi : psi ≠ 1)
    (hmul : DirichletCharacter.mul chi psi ≠ 1)
    {s : ℝ} (hsLower : 7 / 8 ≤ s) (hsUpper : s < 1)
    (hnonpos : (siegelProductValue chi psi s).re ≤ 0) :
    (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) ≤
      C * ‖siegelProductResidue chi psi‖ := by
  apply le_of_not_gt
  intro hsmall
  have hpositive := hpair.2 chi psi hchiSquare hpsiSquare hchi hpsi hmul
    s hsLower hsUpper hsmall
  linarith

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_siegelProductResidue_le_log {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchi : chi ≠ 1) (hmul : DirichletCharacter.mul chi psi ≠ 1) :
    ‖siegelProductResidue chi psi‖ ≤
      characterLLogBoundConstant ^ 2 * (1 + Real.log N) *
        (1 + Real.log (N.lcm M)) * ‖psi.LFunction 1‖ := by
  have hchiBound := norm_LFunction_one_le_log chi hchi
  have hmulBound := norm_LFunction_one_le_log (DirichletCharacter.mul chi psi) hmul
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hlogN : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN]
  have hfirstUpper : 0 ≤
      (characterLLogBoundConstant * (1 + Real.log N)) * ‖psi.LFunction 1‖ :=
    mul_nonneg (mul_nonneg characterLLogBoundConstant_pos.le hlogN) (norm_nonneg _)
  rw [siegelProductResidue, norm_mul, norm_mul]
  calc
    ‖chi.LFunction 1‖ * ‖psi.LFunction 1‖ *
        ‖(DirichletCharacter.mul chi psi).LFunction 1‖ ≤
      (characterLLogBoundConstant * (1 + Real.log N)) *
        ‖psi.LFunction 1‖ *
          (characterLLogBoundConstant * (1 + Real.log (N.lcm M))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hchiBound (norm_nonneg _)) hmulBound
        (norm_nonneg _) hfirstUpper
    _ = characterLLogBoundConstant ^ 2 * (1 + Real.log N) *
        (1 + Real.log (N.lcm M)) * ‖psi.LFunction 1‖ := by ring

theorem targetLValue_transfer {C : ℝ} {D : ℕ}
    (hpair : IsSiegelPositivityPair C D)
    {N M : ℕ} [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchiSquare : chi ^ 2 = 1) (hpsiSquare : psi ^ 2 = 1)
    (hchi : chi ≠ 1) (hpsi : psi ≠ 1)
    (hmul : DirichletCharacter.mul chi psi ≠ 1)
    {s : ℝ} (hsLower : 7 / 8 ≤ s) (hsUpper : s < 1)
    (hnonpos : (siegelProductValue chi psi s).re ≤ 0) :
    (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) ≤
      C * (characterLLogBoundConstant ^ 2 * (1 + Real.log N) *
        (1 + Real.log (N.lcm M)) * ‖psi.LFunction 1‖) := by
  exact (siegelProductResidue_lower_of_nonpos hpair chi psi hchiSquare hpsiSquare
    hchi hpsi hmul hsLower hsUpper hnonpos).trans
      (mul_le_mul_of_nonneg_left (norm_siegelProductResidue_le_log chi psi hchi hmul)
        hpair.1.le)

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

noncomputable def siegelLargeLevelDenominator
    (C : ℝ) (N : ℕ) (delta : ℝ) : ℝ :=
  C * characterLLogBoundConstant ^ 2 * (1 + Real.log N) * (1 + delta⁻¹)

theorem siegelLargeLevelDenominator_pos {C delta : ℝ} {N : ℕ}
    (hC : 0 < C) (hN : 0 < N) (hdelta : 0 < delta) :
    0 < siegelLargeLevelDenominator C N delta := by
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < 1 + Real.log N := by
    linarith [Real.log_nonneg hNreal]
  have hinverse : 0 < 1 + delta⁻¹ := by
    have : 0 < delta⁻¹ := inv_pos.mpr hdelta
    linarith
  unfold siegelLargeLevelDenominator
  exact mul_pos (mul_pos (mul_pos hC (pow_pos characterLLogBoundConstant_pos 2)) hlog)
    hinverse

noncomputable def siegelLargeLevelConstant
    (C epsilon s : ℝ) (N : ℕ) : ℝ :=
  ((1 - s) / siegelLargeLevelDenominator C N (epsilon / 2)) *
    (N : ℝ) ^ (-epsilon)

theorem siegelLargeLevelConstant_pos {C epsilon s : ℝ} {N : ℕ}
    (hC : 0 < C) (hepsilon : 0 < epsilon) (hN : 0 < N) (hs : s < 1) :
    0 < siegelLargeLevelConstant C epsilon s N := by
  have hdenominator := siegelLargeLevelDenominator_pos hC hN
    (div_pos hepsilon zero_lt_two)
  unfold siegelLargeLevelConstant
  exact mul_pos (div_pos (sub_pos.mpr hs) hdenominator)
    (Real.rpow_pos_of_pos (by exact_mod_cast hN) (-epsilon))

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem one_add_log_le_rpow_mul {x delta : ℝ}
    (hx : 1 ≤ x) (hdelta : 0 < delta) :
    1 + Real.log x ≤ (1 + delta⁻¹) * x ^ delta := by
  have hpow : 1 ≤ x ^ delta := by
    simpa using Real.rpow_le_rpow zero_le_one hx hdelta.le
  have hlog := Real.log_le_rpow_div (zero_le_one.trans hx) hdelta
  calc
    1 + Real.log x ≤ x ^ delta + x ^ delta / delta := add_le_add hpow hlog
    _ = (1 + delta⁻¹) * x ^ delta := by
      rw [div_eq_mul_inv]
      ring

theorem one_add_log_lcm_le_rpow_mul {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) {delta : ℝ} (hdelta : 0 < delta) :
    1 + Real.log (N.lcm M) ≤
      (1 + delta⁻¹) * ((N : ℝ) * (M : ℝ)) ^ delta := by
  have hmul : 0 < N * M := Nat.mul_pos hN hM
  have hlcmNat : N.lcm M ≤ N * M :=
    Nat.le_of_dvd hmul (Nat.lcm_dvd_mul N M)
  have hlcm : (0 : ℝ) < N.lcm M := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero hN.ne' hM.ne')
  have hlcmMul : (N.lcm M : ℝ) ≤ (N * M : ℕ) := by
    exact_mod_cast hlcmNat
  have hproduct : (1 : ℝ) ≤ (N * M : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmul.ne'
  calc
    1 + Real.log (N.lcm M) ≤ 1 + Real.log (N * M : ℕ) := by
      simpa [add_comm] using add_le_add_left (Real.log_le_log hlcm hlcmMul) 1
    _ ≤ (1 + delta⁻¹) * (N * M : ℕ) ^ delta :=
      one_add_log_le_rpow_mul hproduct hdelta
    _ = (1 + delta⁻¹) * ((N : ℝ) * (M : ℝ)) ^ delta := by
      norm_num

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem weighted_rpow_transfer {prefactor bound base exponent delta epsilon value : ℝ}
    (hprefactor : 0 < prefactor) (hbound : 0 < bound) (hbase : 1 ≤ base)
    (hsum : exponent + delta ≤ epsilon)
    (hweighted : prefactor * base ^ (-exponent) ≤
      bound * base ^ delta * value) :
    (prefactor / bound) * base ^ (-epsilon) ≤ value := by
  have hbasePos : 0 < base := zero_lt_one.trans_le hbase
  have hpowerDelta : 0 < base ^ delta := Real.rpow_pos_of_pos hbasePos delta
  have hdenominator : 0 < bound * base ^ delta := mul_pos hbound hpowerDelta
  have hdivided :
      (prefactor * base ^ (-exponent)) / (bound * base ^ delta) ≤ value := by
    rw [div_le_iff₀ hdenominator]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hweighted
  have hquotient :
      (prefactor * base ^ (-exponent)) / (bound * base ^ delta) =
        (prefactor / bound) * base ^ (-(exponent + delta)) := by
    rw [show -(exponent + delta) = -exponent + -delta by ring,
      Real.rpow_add hbasePos, Real.rpow_neg hbasePos.le]
    field_simp
    rw [← Real.rpow_add hbasePos]
    norm_num
  have hpower : base ^ (-epsilon) ≤ base ^ (-(exponent + delta)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  calc
    (prefactor / bound) * base ^ (-epsilon) ≤
        (prefactor / bound) * base ^ (-(exponent + delta)) :=
      mul_le_mul_of_nonneg_left hpower (div_nonneg hprefactor.le hbound.le)
    _ = (prefactor * base ^ (-exponent)) / (bound * base ^ delta) :=
      hquotient.symm
    _ ≤ value := hdivided

end BombieriVinogradov.SiegelWalfisz

end

section

open Filter Metric Set

namespace BombieriVinogradov.SiegelWalfisz

theorem riemannZeta_im_real (s : ℝ) : (riemannZeta s).im = 0 := by
  have hsym := riemannZeta_conj (s : ℂ)
  have him := congrArg Complex.im hsym
  simp at him
  linarith

theorem exists_riemannZeta_neg_left :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ s : ℝ, 1 - eta < s → s < 1 → (riemannZeta s).re < 0 := by
  have hofReal : Tendsto (fun s : ℝ ↦ (s : ℂ))
      (nhdsWithin 1 (Iio 1)) (nhdsWithin 1 ({1}ᶜ : Set ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hsne : s ≠ 1 := ne_of_lt (Set.mem_Iio.mp hs)
      change (s : ℂ) ≠ 1
      exact_mod_cast hsne
  have hresidue : Tendsto
      (fun s : ℝ ↦ (((s : ℂ) - 1) * riemannZeta s).re)
      (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_residue_one.comp hofReal) using 1 <;>
        simp [Function.comp_def]
  have heventually : ∀ᶠ s : ℝ in nhdsWithin 1 (Iio 1),
      0 < (((s : ℂ) - 1) * riemannZeta s).re :=
    hresidue (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨eta, heta, hball⟩ := Metric.mem_nhdsWithin_iff.mp heventually
  refine ⟨eta, heta, ?_⟩
  intro s hsLower hsUpper
  have hdist : dist s 1 < eta := by
    rw [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr hsUpper.le)]
    linarith
  have hproduct : 0 < (((s : ℂ) - 1) * riemannZeta s).re :=
    hball ⟨hdist, hsUpper⟩
  have him := riemannZeta_im_real s
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
    Complex.sub_im, Complex.ofReal_im, Complex.one_im, zero_mul,
    sub_zero] at hproduct
  nlinarith

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_siegelComparisonPoint {lower : ℝ}
    (hlower : 7 / 8 ≤ lower) (hupper : lower < 1) :
    ∃ s : ℝ, lower ≤ s ∧ 7 / 8 ≤ s ∧ s < 1 ∧ (riemannZeta s).re < 0 := by
  obtain ⟨eta, heta, hzeta⟩ := exists_riemannZeta_neg_left
  let s := max lower (1 - eta / 2)
  have hlowerS : lower ≤ s := le_max_left _ _
  have hsevenS : 7 / 8 ≤ s := hlower.trans hlowerS
  have hsUpper : s < 1 := by
    apply max_lt hupper
    linarith
  have hetaS : 1 - eta < s := by
    have : 1 - eta < 1 - eta / 2 := by linarith
    exact this.trans_le (le_max_right _ _)
  exact ⟨s, hlowerS, hsevenS, hsUpper, hzeta s hetaS hsUpper⟩

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem real_mem_siegelAnalyticDomain {s : ℝ} (hsLower : 7 / 8 ≤ s)
    (hsUpper : s ≤ 1) : (s : ℂ) ∈ siegelAnalyticDomain := by
  rw [siegelAnalyticDomain, Metric.mem_ball, Complex.dist_eq]
  have hnonpos : s - 2 ≤ 0 := by linarith
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos hnonpos]
  norm_num at hsLower ⊢
  linarith

private theorem characterLBlock_im_eq_zero_bv675 {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchiSquare : chi ^ 2 = 1)
    (k : ℕ) (s : ℝ) : (characterLBlock chi k s).im = 0 := by
  rw [characterLBlock, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hchiSquare j with hzero | hone | hneg
  · simp [hzero]
  · rw [hone, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_natCast (k * N + j.val),
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k * N + j.val)) (-s)]
    simp
  · rw [hneg, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_natCast (k * N + j.val),
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k * N + j.val)) (-s)]
    simp

theorem quadraticLFunction_im_eq_zero {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchiSquare : chi ^ 2 = 1) (hchi : chi ≠ 1)
    {s : ℝ} (hs : (s : ℂ) ∈ siegelAnalyticDomain) :
    (chi.LFunction s).im = 0 := by
  have hsum : Summable (fun k : ℕ ↦ characterLBlock chi k s) := by
    apply Summable.of_norm
    exact (characterLBlockMajorant_summable N).of_nonneg_of_le
      (fun k ↦ norm_nonneg _) fun k ↦ norm_characterLBlock_le chi hchi k hs
  rw [LFunction_eq_characterLBlockSeries chi hchi hs, characterLBlockSeries,
    Complex.im_tsum hsum]
  convert tsum_zero with k
  exact characterLBlock_im_eq_zero_bv675 chi hchiSquare k s

end BombieriVinogradov.SiegelWalfisz

end

section

open Set

namespace BombieriVinogradov.SiegelWalfisz

theorem quadraticLFunction_re_pos_of_no_zero {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchiSquare : chi ^ 2 = 1) (hchi : chi ≠ 1)
    {s : ℝ} (hsLower : 7 / 8 ≤ s) (hsUpper : s < 1)
    (hnozero : ∀ t : ℝ, s ≤ t → t ≤ 1 → chi.LFunction t ≠ 0) :
    0 < (chi.LFunction s).re := by
  let f : ℝ → ℝ := fun t ↦ (chi.LFunction t).re
  have hfcont : Continuous f := by
    exact Complex.continuous_re.comp
      ((chi.differentiable_LFunction hchi).continuous.comp Complex.continuous_ofReal)
  have hone : 0 < f 1 := quadraticLFunction_one_re_pos chi hchiSquare hchi
  by_contra hnot
  have himS := quadraticLFunction_im_eq_zero chi hchiSquare hchi
    (real_mem_siegelAnalyticDomain hsLower hsUpper.le)
  have hfs_ne : f s ≠ 0 := by
    intro hfs
    apply hnozero s le_rfl hsUpper.le
    apply Complex.ext
    · simpa [f] using hfs
    · simpa using himS
  have hfsNeg : f s < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hfs_ne
  have hzeroMem : 0 ∈ Icc (f s) (f 1) := ⟨hfsNeg.le, hone.le⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hsUpper.le hfcont.continuousOn hzeroMem
  have himT := quadraticLFunction_im_eq_zero chi hchiSquare hchi
    (real_mem_siegelAnalyticDomain (hsLower.trans ht.1) ht.2)
  apply hnozero t ht.1 ht.2
  apply Complex.ext
  · simpa [f] using hft
  · simpa using himT

end BombieriVinogradov.SiegelWalfisz

end

section

open scoped ComplexOrder

namespace BombieriVinogradov.SiegelWalfisz

theorem quadraticLFunction_re_pos_of_primitive_no_zero {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) [NeZero chi.conductor]
    (hchiSquare : chi ^ 2 = 1) (hchi : chi ≠ 1)
    {s : ℝ} (hsLower : 7 / 8 ≤ s) (hsUpper : s < 1)
    (hnozero : ∀ t : ℝ, s ≤ t → t ≤ 1 →
      chi.primitiveCharacter.LFunction t ≠ 0) :
    0 < (chi.LFunction s).re := by
  have hprimitiveNe := primitiveCharacter_ne_one chi hchi
  have hprimitiveSquare := primitiveCharacter_sq_eq_one chi hchiSquare
  have hprimitivePos := quadraticLFunction_re_pos_of_no_zero chi.primitiveCharacter
    hprimitiveSquare hprimitiveNe hsLower hsUpper hnozero
  have hcorrection := characterLevelCorrection_pos chi hchiSquare
    (show 0 < s by linarith)
  have hcorrectionParts := Complex.lt_def.mp hcorrection
  have hprimitiveIm := quadraticLFunction_im_eq_zero chi.primitiveCharacter
    hprimitiveSquare hprimitiveNe
    (real_mem_siegelAnalyticDomain hsLower hsUpper.le)
  rw [LFunction_eq_primitive_mul_correction chi hchi, Complex.mul_re]
  rw [hprimitiveIm]
  norm_num
  exact mul_pos hprimitivePos (by simpa using hcorrectionParts.1)

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProductValue_re_eq_product {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    (hchiSquare : chi ^ 2 = 1) (hpsiSquare : psi ^ 2 = 1)
    (hchi : Ne chi 1) (hpsi : Ne psi 1)
    (hmul : Ne (DirichletCharacter.mul chi psi) 1)
    {s : ℝ} (hsLower : 7 / 8 ≤ s) (hsUpper : s < 1) :
    (siegelProductValue chi psi s).re =
      (riemannZeta s).re * (chi.LFunction s).re * (psi.LFunction s).re *
        ((DirichletCharacter.mul chi psi).LFunction s).re := by
  have hmulSquare := crossLevelMul_sq_eq_one chi psi hchiSquare hpsiSquare
  have hzetaIm := riemannZeta_im_real s
  have hchiIm := quadraticLFunction_im_eq_zero chi hchiSquare hchi
    (real_mem_siegelAnalyticDomain hsLower hsUpper.le)
  have hpsiIm := quadraticLFunction_im_eq_zero psi hpsiSquare hpsi
    (real_mem_siegelAnalyticDomain hsLower hsUpper.le)
  have hmulIm := quadraticLFunction_im_eq_zero (DirichletCharacter.mul chi psi)
    hmulSquare hmul (real_mem_siegelAnalyticDomain hsLower hsUpper.le)
  simp only [siegelProductValue, siegelLProduct, Complex.mul_re, Complex.mul_im,
    hzetaIm, hchiIm, hpsiIm, hmulIm, mul_zero, zero_mul, add_zero, sub_zero]
  ring

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

def PrimitiveQuadraticZeroFreeFrom (s : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (chi : DirichletCharacter ℂ N),
    DirichletCharacter.IsPrimitive chi -> chi ^ 2 = 1 -> Ne chi 1 ->
      ∀ t : ℝ, s ≤ t -> t ≤ 1 -> Ne (chi.LFunction t) 0

theorem PrimitiveQuadraticZeroFreeFrom.mono {lower s : ℝ}
    (hzeroFree : PrimitiveQuadraticZeroFreeFrom lower) (h : lower ≤ s) :
    PrimitiveQuadraticZeroFreeFrom s := by
  intro N _ chi hprimitive hsquare hne t hst ht
  exact hzeroFree N chi hprimitive hsquare hne t (h.trans hst) ht

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelProductValue_nonpos_of_left_zero {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (chi : DirichletCharacter ℂ N) (psi : DirichletCharacter ℂ M)
    {s : ℝ} (hzero : chi.LFunction s = 0) :
    (siegelProductValue chi psi s).re ≤ 0 := by
  simp [siegelProductValue, siegelLProduct, hzero]

theorem quadraticCharacterFour_product_nonpos_of_zeroFree {M : ℕ}
    [NeZero M] [NeZero ((4 : ℕ).lcm M)]
    (psi : DirichletCharacter ℂ M)
    (hpsiPrimitive : DirichletCharacter.IsPrimitive psi)
    (hpsiSquare : psi ^ 2 = 1) (hpsi : Ne psi 1)
    (hM : 4 < M) {s : ℝ} (hsLower : 7 / 8 ≤ s) (hsUpper : s < 1)
    (hzeta : (riemannZeta s).re < 0)
    (hzeroFree : PrimitiveQuadraticZeroFreeFrom s) :
    (siegelProductValue quadraticCharacterFour psi s).re ≤ 0 := by
  have hlevels : Ne 4 M := Ne.symm (Nat.ne_of_gt hM)
  have hmul := crossLevelMul_ne_one_of_primitive_of_ne quadraticCharacterFour psi
    quadraticCharacterFour_isPrimitive hpsiPrimitive hlevels
  have hmulSquare := crossLevelMul_sq_eq_one quadraticCharacterFour psi
    quadraticCharacterFour_sq hpsiSquare
  have hfourNoZero := hzeroFree 4 quadraticCharacterFour
    quadraticCharacterFour_isPrimitive quadraticCharacterFour_sq
      quadraticCharacterFour_ne_one
  have hfourPos := quadraticLFunction_re_pos_of_no_zero quadraticCharacterFour
    quadraticCharacterFour_sq quadraticCharacterFour_ne_one hsLower hsUpper hfourNoZero
  have hpsiNoZero := hzeroFree M psi hpsiPrimitive hpsiSquare hpsi
  have hpsiPos := quadraticLFunction_re_pos_of_no_zero psi hpsiSquare hpsi
    hsLower hsUpper hpsiNoZero
  let _ : NeZero (DirichletCharacter.mul quadraticCharacterFour psi).conductor :=
    ⟨(DirichletCharacter.mul quadraticCharacterFour psi).conductor_ne_zero⟩
  have hmulPrimitiveSquare := primitiveCharacter_sq_eq_one
    (DirichletCharacter.mul quadraticCharacterFour psi) hmulSquare
  have hmulPrimitiveNe := primitiveCharacter_ne_one
    (DirichletCharacter.mul quadraticCharacterFour psi) hmul
  have hmulPrimitiveNoZero := hzeroFree
    (DirichletCharacter.mul quadraticCharacterFour psi).conductor
    (DirichletCharacter.mul quadraticCharacterFour psi).primitiveCharacter
    (DirichletCharacter.mul quadraticCharacterFour psi).primitiveCharacter_isPrimitive
    hmulPrimitiveSquare hmulPrimitiveNe
  have hmulPos := quadraticLFunction_re_pos_of_primitive_no_zero
    (DirichletCharacter.mul quadraticCharacterFour psi) hmulSquare hmul
      hsLower hsUpper hmulPrimitiveNoZero
  rw [siegelProductValue_re_eq_product quadraticCharacterFour psi
    quadraticCharacterFour_sq hpsiSquare quadraticCharacterFour_ne_one hpsi hmul
      hsLower hsUpper]
  exact (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hzeta hfourPos) hpsiPos)
      hmulPos).le

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

def IsSiegelSeed (lower : ℝ) (N : ℕ) (chi : DirichletCharacter ℂ N)
    (s : ℝ) : Prop :=
  0 < N ∧ DirichletCharacter.IsPrimitive chi ∧ chi ^ 2 = 1 ∧ Ne chi 1 ∧
    lower ≤ s ∧ 7 / 8 ≤ s ∧ s < 1 ∧
      ∀ (M : ℕ) [NeZero N] [NeZero M] [NeZero (N.lcm M)]
        (psi : DirichletCharacter ℂ M), N < M ->
          DirichletCharacter.IsPrimitive psi -> psi ^ 2 = 1 -> Ne psi 1 ->
            (siegelProductValue chi psi s).re ≤ 0

theorem exists_siegelSeed {lower : ℝ}
    (hlower : 7 / 8 ≤ lower) (hupper : lower < 1) :
    ∃ (N : ℕ) (chi : DirichletCharacter ℂ N) (s : ℝ),
      IsSiegelSeed lower N chi s := by
  by_cases hzeroFree : PrimitiveQuadraticZeroFreeFrom lower
  · obtain ⟨s, hlowerS, hsevenS, hsUpper, hzeta⟩ :=
      exists_siegelComparisonPoint hlower hupper
    have hzeroFreeS := hzeroFree.mono hlowerS
    refine ⟨4, quadraticCharacterFour, s, ?_⟩
    refine ⟨by norm_num, quadraticCharacterFour_isPrimitive,
      quadraticCharacterFour_sq, quadraticCharacterFour_ne_one,
      hlowerS, hsevenS, hsUpper, ?_⟩
    intro M _ _ _ psi hM hpsiPrimitive hpsiSquare hpsi
    exact quadraticCharacterFour_product_nonpos_of_zeroFree psi hpsiPrimitive
      hpsiSquare hpsi hM hsevenS hsUpper hzeta hzeroFreeS
  · rw [PrimitiveQuadraticZeroFreeFrom] at hzeroFree
    push Not at hzeroFree
    obtain ⟨N, hN, chi, hprimitive, hchiSquare, hchi, s,
      hlowerS, hsOne, hzero⟩ := hzeroFree
    let _ : NeZero N := hN
    have hsUpper : s < 1 := by
      apply lt_of_le_of_ne hsOne
      intro hs
      apply chi.LFunction_apply_one_ne_zero hchi
      simpa [hs] using hzero
    refine ⟨N, chi, s, ?_⟩
    refine ⟨NeZero.pos N, hprimitive, hchiSquare, hchi,
      hlowerS, hlower.trans hlowerS, hsUpper, ?_⟩
    intro M _ _ _ psi _ _ _ _
    exact siegelProductValue_nonpos_of_left_zero chi psi hzero

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelLowerBound_largeLevel {C epsilon : ℝ} {D N : ℕ}
    {chi : DirichletCharacter ℂ N} {s : ℝ}
    (hpair : IsSiegelPositivityPair C D) (hepsilon : 0 < epsilon)
    (hseed : IsSiegelSeed (siegelLowerEndpoint epsilon D) N chi s) :
    ∀ (M : ℕ) [NeZero M] [NeZero (N.lcm M)]
      (psi : DirichletCharacter ℂ M), N < M ->
        DirichletCharacter.IsPrimitive psi -> psi ^ 2 = 1 -> Ne psi 1 ->
          siegelLargeLevelConstant C epsilon s N * (M : ℝ) ^ (-epsilon) ≤
            (psi.LFunction 1).re := by
  obtain ⟨hN, hchiPrimitive, hchiSquare, hchi, hlowerS,
    hsevenS, hsUpper, hseedNonpos⟩ := hseed
  let _ : NeZero N := ⟨hN.ne'⟩
  intro M _ _ psi hNM hpsiPrimitive hpsiSquare hpsi
  have hM : 0 < M := NeZero.pos M
  have hmul := crossLevelMul_ne_one_of_primitive_of_ne chi psi
    hchiPrimitive hpsiPrimitive (Ne.symm (Nat.ne_of_gt hNM))
  have hnonpos := hseedNonpos M psi hNM hpsiPrimitive hpsiSquare hpsi
  have hraw := targetLValue_transfer hpair chi psi hchiSquare hpsiSquare
    hchi hpsi hmul hsevenS hsUpper hnonpos
  have hnorm := norm_quadraticLFunction_one_eq_re psi hpsiSquare hpsi
  rw [hnorm] at hraw
  have hvaluePos := quadraticLFunction_one_re_pos psi hpsiSquare hpsi
  let delta : ℝ := epsilon / 2
  let base : ℝ := (N : ℝ) * (M : ℝ)
  let fixed : ℝ := C * characterLLogBoundConstant ^ 2 * (1 + Real.log N)
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  have hbase : 1 ≤ base := by
    dsimp [base]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hN.ne' hM.ne')
  have hfixed : 0 < fixed := by
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog : 0 < 1 + Real.log N := by
      linarith [Real.log_nonneg hNreal]
    dsimp [fixed]
    exact mul_pos (mul_pos hpair.1 (pow_pos characterLLogBoundConstant_pos 2)) hlog
  have hlogBound : 1 + Real.log (N.lcm M) ≤
      (1 + delta⁻¹) * base ^ delta := by
    simpa [delta, base] using one_add_log_lcm_le_rpow_mul hN hM hdelta
  have hscaled : fixed * (1 + Real.log (N.lcm M)) * (psi.LFunction 1).re ≤
      fixed * ((1 + delta⁻¹) * base ^ delta) * (psi.LFunction 1).re :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlogBound hfixed.le) hvaluePos.le
  have hweighted :
      (1 - s) * base ^ (-((D : ℝ) * (1 - s))) ≤
        siegelLargeLevelDenominator C N delta * base ^ delta *
          (psi.LFunction 1).re := by
    calc
      (1 - s) * base ^ (-((D : ℝ) * (1 - s))) ≤
          fixed * (1 + Real.log (N.lcm M)) * (psi.LFunction 1).re := by
        simpa [base, fixed, mul_assoc] using hraw
      _ ≤ fixed * ((1 + delta⁻¹) * base ^ delta) *
          (psi.LFunction 1).re := hscaled
      _ = siegelLargeLevelDenominator C N delta * base ^ delta *
          (psi.LFunction 1).re := by
        dsimp [fixed]
        unfold siegelLargeLevelDenominator
        ring
  have hdirect := weighted_rpow_transfer (sub_pos.mpr hsUpper)
    (siegelLargeLevelDenominator_pos hpair.1 hN hdelta) hbase
      (siegel_exponent_control hepsilon D hlowerS) hweighted
  have hbasePower : base ^ (-epsilon) =
      (N : ℝ) ^ (-epsilon) * (M : ℝ) ^ (-epsilon) := by
    dsimp [base]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [hbasePower] at hdirect
  simpa [siegelLargeLevelConstant, delta, mul_assoc] using hdirect

end BombieriVinogradov.SiegelWalfisz

end

section

namespace BombieriVinogradov.SiegelWalfisz

theorem siegelLowerBound :
    ∀ epsilon > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (M : ℕ) [NeZero M] (psi : DirichletCharacter ℂ M), 3 ≤ M ->
        DirichletCharacter.IsPrimitive psi -> psi ^ 2 = 1 -> Ne psi 1 ->
          c * (M : ℝ) ^ (-epsilon) ≤ (psi.LFunction 1).re := by
  intro epsilon hepsilon
  obtain ⟨C, D, hpair⟩ := exists_siegelPositivityPair
  obtain ⟨N, chi, s, hseed⟩ := exists_siegelSeed
    (seven_eighths_le_siegelLowerEndpoint epsilon D)
    (siegelLowerEndpoint_lt_one hepsilon D)
  have hN : 0 < N := hseed.1
  have hsUpper : s < 1 := hseed.2.2.2.2.2.2.1
  let _ : NeZero N := ⟨hN.ne'⟩
  let c := min (finiteLevelConstant epsilon N)
    (siegelLargeLevelConstant C epsilon s N)
  have hcPositive : 0 < c := by
    apply lt_min
    · exact finiteLevelConstant_pos epsilon N
    · exact siegelLargeLevelConstant_pos hpair.1 hepsilon hN hsUpper
  refine ⟨c, hcPositive, ?_⟩
  intro M _ psi hM hpsiPrimitive hpsiSquare hpsi
  have hpowerNonneg : 0 ≤ (M : ℝ) ^ (-epsilon) :=
    Real.rpow_nonneg (Nat.cast_nonneg M) (-epsilon)
  by_cases hMN : M ≤ N
  · have hcoefficient : c ≤ finiteLevelConstant epsilon N := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right hcoefficient hpowerNonneg).trans
      (finiteLevelConstant_le_value hMN hM psi hpsiSquare hpsi)
  · have hNM : N < M := Nat.lt_of_not_ge hMN
    let _ : NeZero (N.lcm M) :=
      ⟨Nat.lcm_ne_zero hN.ne' (NeZero.ne M)⟩
    have hcoefficient : c ≤ siegelLargeLevelConstant C epsilon s N :=
      min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hcoefficient hpowerNonneg).trans
      (siegelLowerBound_largeLevel hpair hepsilon hseed M psi hNM
        hpsiPrimitive hpsiSquare hpsi)

end BombieriVinogradov.SiegelWalfisz

end

open Filter BombieriVinogradov.SiegelWalfisz
namespace OMA.E1140

theorem half_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (r : ℕ) (hr : r.Prime) :
    ∃ a : ℝ, 1/2 ≤ a ∧ 1 - χ r * (r:ℂ)^(-(1:ℂ)) = (a:ℂ) := by
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
  have iv : (r:ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) rr
  have hp : (r:ℂ)^(-(1:ℂ)) = (((r:ℝ)⁻¹):ℂ) := by rw [Complex.cpow_neg_one]; simp
  rw [hp]
  rcases quadraticValue_cases χ hχ r with z|pos|neg
  · exact ⟨1,by norm_num,by simp [z]⟩
  · exact ⟨1 - (r:ℝ)⁻¹,by linarith,by simp [pos]⟩
  · exact ⟨1 + (r:ℝ)⁻¹, by have := inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) r); linarith,
      by simp [neg]⟩

theorem siegel_eight_prime :
    ∀ᶠ p : ℕ in atTop, ∀ (_hp:p.Prime) [NeZero (8*p)] (χ : DirichletCharacter ℂ (8*p)),
    χ ≠ 1 → χ^2=1 → ((8*p:ℕ):ℝ)^(-(1/1024:ℝ)) ≤ (χ.LFunction 1).re := by
  obtain ⟨c,hc,sw⟩ := siegelLowerBound (1/2048:ℝ) (by norm_num)
  have htop : Tendsto (fun p : ℕ => ((8*p:ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ)<8 by norm_num)
  have little := (tendsto_rpow_neg_atTop (show 0<(1/2048:ℝ) by norm_num)).comp htop
  filter_upwards [little.eventually_lt_const (show 0<c/4 by positivity),eventually_ge_atTop 3]
    with p small p3
  intro hp inst χ ne sq
  let Q : ℝ := ((8*p:ℕ):ℝ)
  let u := Q ^ (-(1/2048:ℝ))
  have posQ : 0 < Q := by dsimp [Q]; positivity
  have posu : 0 < u := Real.rpow_pos_of_pos posQ _
  change u < c/4 at small
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hpr := sw χ.conductor χ.primitiveCharacter (three_le_conductor_of_ne_one χ ne)
    χ.primitiveCharacter_isPrimitive (primitiveCharacter_sq_eq_one χ sq) (primitiveCharacter_ne_one χ ne)
  have cond : χ.conductor ≤ 8*p := Nat.le_of_dvd (by positivity) χ.conductor_dvd_level
  have comp : u ≤ (χ.conductor : ℝ)^(-(1/2048:ℝ)) := by
    apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (by dsimp [Q];exact_mod_cast cond)
    norm_num
  have lower : c*u ≤ (χ.primitiveCharacter.LFunction 1).re :=
    (mul_le_mul_of_nonneg_left comp hc.le).trans hpr
  have pf : (8*p).primeFactors = {2,p} := by
    rw [Nat.primeFactors_mul (by decide) hp.ne_zero, hp.primeFactors,show (8:ℕ).primeFactors={2} by
      rw [show 8 = 2^3 by decide, Nat.primeFactors_pow 2 (by decide : 3≠0), Nat.prime_two.primeFactors]]
    ext n; simp
  obtain ⟨a,ha,hfa⟩ := half_factor χ.primitiveCharacter (primitiveCharacter_sq_eq_one χ sq) 2 Nat.prime_two
  obtain ⟨b,hb,hfb⟩ := half_factor χ.primitiveCharacter (primitiveCharacter_sq_eq_one χ sq) p hp
  have corr : characterLevelCorrection χ 1 = ((a*b:ℝ):ℂ) := by
    rw [characterLevelCorrection,pf,Finset.prod_insert (by simp; omega),Finset.prod_singleton]
    rw [Complex.ofReal_one,hfa,hfb,Complex.ofReal_mul]
  have big : 1/4 ≤ a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have link := LFunction_eq_primitive_mul_correction χ ne (s:=1)
  rw [corr] at link
  have realpart := congrArg Complex.re link
  simp only [Complex.ofReal_one,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at realpart
  rw [realpart]
  have ident : Q^(-(1/1024:ℝ)) = u*u := by
    dsimp [u]
    rw [← Real.rpow_add posQ]
    norm_num
  change Q^(-(1/1024:ℝ)) ≤ _
  rw [ident]
  calc
    u * u ≤ (c/4)*u := mul_le_mul_of_nonneg_right small.le posu.le
    _ = (c*u)*(1/4) := by ring
    _ ≤ _ := mul_le_mul lower big (by norm_num) ((mul_pos hc posu).le.trans lower)

end OMA.E1140



open scoped Classical
open Finset

namespace LOne

open BombieriVinogradov.SiegelWalfisz Filter

/-! ### Part B: partial sums of `χ(n)/n` converge to `L(1,χ)` -/

theorem block_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ) :
    characterLBlock χ k 1 = ∑ j ∈ range N, χ ((k * N + j : ℕ) : ZMod N) * ((k * N + j : ℕ) : ℂ)⁻¹ := by
  rw [characterLBlock]
  symm
  apply Finset.sum_nbij' (fun j : ℕ => (j : ZMod N)) (fun j : ZMod N => j.val)
  · intro a _; simp
  · intro a _; simp [ZMod.val_lt]
  · intro a ha; simp at ha; simp [ZMod.val_cast_of_lt ha]
  · intro a _; simp
  · intro a ha
    simp at ha
    rw [Complex.cpow_neg_one, ZMod.val_cast_of_lt ha]
    congr 2
    simp

theorem sum_blocks {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (K : ℕ) :
    ∑ k ∈ range K, characterLBlock χ k 1 =
      ∑ n ∈ range (K * N), χ (n : ZMod N) * (n : ℂ)⁻¹ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, block_eq, Nat.succ_mul, Finset.sum_range_add]

theorem tendsto_partial {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Tendsto (fun M => ∑ n ∈ range M, χ (n : ZMod N) * (n : ℂ)⁻¹) atTop
      (nhds (χ.LFunction 1)) := by
  set g := fun M => ∑ n ∈ range M, χ (n : ZMod N) * (n : ℂ)⁻¹ with hg
  have hs : (1 : ℂ) ∈ siegelAnalyticDomain := by
    rw [siegelAnalyticDomain, Metric.mem_ball]
    norm_num [Complex.dist_eq]
  have hsum : HasSum (fun k => characterLBlock χ k 1) (χ.LFunction 1) := by
    rw [LFunction_eq_characterLBlockSeries χ hχ hs, characterLBlockSeries]
    exact (Summable.of_norm (characterLBlock_one_norm_summable χ hχ)).hasSum
  have h1 : Tendsto (fun K => g (K * N)) atTop (nhds (χ.LFunction 1)) := by
    have := hsum.tendsto_sum_nat
    simp only [sum_blocks] at this
    exact this
  have hN : N ≠ 0 := NeZero.ne N
  have h2 : Tendsto (fun M => g (M / N * N)) atTop (nhds (χ.LFunction 1)) :=
    h1.comp (Nat.tendsto_div_const_atTop hN)
  have h3 : Tendsto (fun M => g M - g (M / N * N)) atTop (nhds 0) := by
    have hlim : Tendsto (fun M : ℕ => (N : ℝ) / ((M / N : ℕ) : ℝ)) atTop (nhds 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Nat.tendsto_div_const_atTop hN)
      exact (tendsto_const_nhds (x := (N:ℝ))).div_atTop this
    apply squeeze_zero_norm' _ hlim
    filter_upwards [(Nat.tendsto_div_const_atTop hN).eventually_ge_atTop 1] with M hM
    have hMeq : M = M / N * N + M % N := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod M N).symm
    have hdiff : g M - g (M / N * N) = ∑ j ∈ range (M % N),
        χ ((M / N * N + j : ℕ) : ZMod N) * ((M / N * N + j : ℕ) : ℂ)⁻¹ := by
      simp only [hg]
      conv_lhs => rw [hMeq, Finset.sum_range_add]
      rw [← hMeq]
      ring
    rw [hdiff]
    have hK : (1 : ℝ) ≤ ((M / N : ℕ) : ℝ) := by exact_mod_cast hM
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    calc ‖∑ j ∈ range (M % N), χ ((M / N * N + j : ℕ) : ZMod N) * ((M / N * N + j : ℕ) : ℂ)⁻¹‖
        ≤ ∑ j ∈ range (M % N), ‖χ ((M / N * N + j : ℕ) : ZMod N) * ((M / N * N + j : ℕ) : ℂ)⁻¹‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ range (M % N), (1 / ((M / N : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hle : ((M / N : ℕ) : ℝ) ≤ ((M / N * N + j : ℕ) : ℝ) := by
            have : M / N ≤ M / N * N + j := by
              have := Nat.le_mul_of_pos_right (M / N) (Nat.pos_of_ne_zero hN)
              omega
            exact_mod_cast this
          have hpos : (0 : ℝ) < ((M / N : ℕ) : ℝ) := by linarith
          calc ‖χ ((M / N * N + j : ℕ) : ZMod N)‖ * (((M / N * N + j : ℕ) : ℝ))⁻¹
              ≤ 1 * (((M / N * N + j : ℕ) : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (by positivity)
            _ ≤ 1 / ((M / N : ℕ) : ℝ) := by
                rw [one_mul, one_div]; exact inv_anti₀ hpos hle
      _ ≤ (N : ℝ) / ((M / N : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
          apply div_le_div_of_nonneg_right _ (by linarith)
          exact_mod_cast (Nat.mod_lt M (Nat.pos_of_ne_zero hN)).le
  have := h3.add h2
  simp only [sub_add_cancel, zero_add] at this
  exact this


/-! ### Part C: lower bound for `L(1,χ)` -/

theorem factor_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (r : ℕ) (hr : r.Prime) :
    ∃ a : ℝ, 1 - (r : ℝ)⁻¹ ≤ a ∧ 1 - χ r * (r : ℂ) ^ (-(1 : ℂ)) = (a : ℂ) := by
  have rr : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hp : (r : ℂ) ^ (-(1 : ℂ)) = (((r : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_neg_one]; simp
  rw [hp]
  have hinv : 0 ≤ (r : ℝ)⁻¹ := by positivity
  rcases quadraticValue_cases χ hχ r with z | pos | neg
  · exact ⟨1, by linarith, by simp [z]⟩
  · exact ⟨1 - (r : ℝ)⁻¹, le_rfl, by simp [pos]⟩
  · exact ⟨1 + (r : ℝ)⁻¹, by linarith, by simp [neg]⟩

theorem prime_term (p : ℕ) (hp : p.Prime) :
    (if p < 5 then (1 / 8 : ℝ) else 1) ≤ (1 - (p : ℝ)⁻¹) ^ 4 * p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < p := by linarith
  split_ifs with h
  · have hi : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
    have hb : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by linarith
    have h4 : (1 / 2 : ℝ) ^ 4 ≤ (1 - (p : ℝ)⁻¹) ^ 4 := pow_le_pow_left₀ (by norm_num) hb 4
    nlinarith
  · have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (not_lt.mp h)
    have heq : (1 - (p : ℝ)⁻¹) ^ 4 * p = (p - 1) ^ 4 / p ^ 3 := by
      field_simp
    rw [heq, le_div_iff₀ (by positivity), one_mul]
    have hu : (4 : ℝ) ≤ p - 1 := by linarith
    set u := (p : ℝ) - 1 with hu'
    have : (p : ℝ) = u + 1 := by rw [hu']; ring
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u - 4) (by positivity : (0:ℝ) ≤ u ^ 3),
      sq_nonneg u, mul_pos (by linarith : (0:ℝ) < u) (by linarith : (0:ℝ) < u)]

theorem euler_prod_lower (q : ℕ) (hq : 1 ≤ q) :
    (1 / 16 : ℝ) ≤ (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) * (q : ℝ) ^ ((1 : ℝ) / 4) := by
  set P := ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) with hP
  have hfac : ∀ p ∈ q.primeFactors, (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hP0 : 0 ≤ P := Finset.prod_nonneg hfac
  set x := (q : ℝ) ^ ((1 : ℝ) / 4) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hx4 : x ^ 4 = q := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num
  -- product bound
  have hprod : ((1 / 8 : ℝ)) ^ 5 ≤ P ^ 4 * ∏ p ∈ q.primeFactors, (p : ℝ) := by
    rw [hP, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    calc ((1 / 8 : ℝ)) ^ 5 ≤ ∏ p ∈ q.primeFactors, (if p < 5 then (1 / 8 : ℝ) else 1) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
          calc (q.primeFactors.filter (fun p => p < 5)).card ≤ (range 5).card := by
                apply Finset.card_le_card
                intro p hp
                simp only [Finset.mem_filter] at hp
                simpa using hp.2
            _ = 5 := Finset.card_range 5
      _ ≤ _ := by
          apply Finset.prod_le_prod
          · intro p _; split_ifs <;> norm_num
          · intro p hp; exact prime_term p (Nat.prime_of_mem_primeFactors hp)
  have hle : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
    have := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    have h' : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ q := by exact_mod_cast this
    simpa [Nat.cast_prod] using h'
  have hP4 : ((1 / 16 : ℝ)) ^ 4 ≤ (P * x) ^ 4 := by
    rw [mul_pow, hx4]
    have : P ^ 4 * ∏ p ∈ q.primeFactors, (p : ℝ) ≤ P ^ 4 * q :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hP0 hx0) hP4

theorem lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 → χ ≠ 1 →
      c / Real.sqrt q ≤ (χ.LFunction 1).re := by
  obtain ⟨c, hc, sw⟩ := siegelLowerBound (1 / 4 : ℝ) (by norm_num)
  refine ⟨c / 16, by positivity, ?_⟩
  intro q _ χ sq ne
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hpr := sw χ.conductor χ.primitiveCharacter (three_le_conductor_of_ne_one χ ne)
    χ.primitiveCharacter_isPrimitive (primitiveCharacter_sq_eq_one χ sq)
    (primitiveCharacter_ne_one χ ne)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hcond : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd hq1 χ.conductor_dvd_level
  have hcpos : (0 : ℝ) < χ.conductor := by
    exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hcomp : (q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hcpos hcond (by norm_num)
  -- the correction factor
  have hfac := fun p (hp : p ∈ q.primeFactors) =>
    factor_real χ.primitiveCharacter (primitiveCharacter_sq_eq_one χ sq) p
      (Nat.prime_of_mem_primeFactors hp)
  choose a ha using hfac
  have hcorr : characterLevelCorrection χ 1 =
      ((∏ p ∈ q.primeFactors.attach, a p.1 p.2 : ℝ) : ℂ) := by
    rw [characterLevelCorrection, Complex.ofReal_prod, ← Finset.prod_attach]
    apply Finset.prod_congr rfl
    intro p _
    rw [← (ha p.1 p.2).2]
    simp
  have link := LFunction_eq_primitive_mul_correction χ ne (s := 1)
  simp only [Complex.ofReal_one] at link
  rw [hcorr] at link
  rw [link, Complex.re_mul_ofReal]
  set A := ∏ p ∈ q.primeFactors.attach, a p.1 p.2
  set P := ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) with hP
  have hfac0 : ∀ p ∈ q.primeFactors, (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hPA : P ≤ A := by
    rw [hP, ← Finset.prod_attach]
    apply Finset.prod_le_prod
    · intro p _; exact hfac0 p.1 p.2
    · intro p _; exact (ha p.1 p.2).1
  have hP0 : 0 ≤ P := Finset.prod_nonneg hfac0
  have hE := euler_prod_lower q hq1
  rw [← hP] at hE
  set x := (q : ℝ) ^ ((1 : ℝ) / 4) with hx
  have hxpos : 0 < x := Real.rpow_pos_of_pos hqpos _
  have hx4 : x ^ 4 = q := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num
  have hneg : (q : ℝ) ^ (-(1 / 4 : ℝ)) = x⁻¹ := by
    rw [hx, Real.rpow_neg (Nat.cast_nonneg q)]
  have hsqrt : Real.sqrt q = x ^ 2 := by
    rw [← hx4, show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hL : c * x⁻¹ ≤ (χ.primitiveCharacter.LFunction 1).re := by
    rw [← hneg]
    exact (mul_le_mul_of_nonneg_left hcomp hc.le).trans hpr
  have hLpos : 0 ≤ c * x⁻¹ := by positivity
  calc c / 16 / x ^ 2 ≤ c * x⁻¹ * P := by
        rw [div_le_iff₀ (by positivity)]
        have : c * x⁻¹ * P * x ^ 2 = c * (P * x) := by field_simp
        rw [this]
        nlinarith
    _ ≤ (χ.primitiveCharacter.LFunction 1).re * A :=
        mul_le_mul hL hPA hP0 (hLpos.trans hL)


/-! ### Part A: the quadratic character attached to an index-two subgroup -/

noncomputable def signHom {q : ℕ} (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) :
    (ZMod q)ˣ →* ℂˣ where
  toFun u := if u ∈ H then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rw [Subgroup.mul_mem_iff_of_index_two hH]
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp [ha, hb]

noncomputable def charOf {q : ℕ} (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) :
    DirichletCharacter ℂ q :=
  MulChar.ofUnitHom (signHom H hH)

theorem charOf_unit {q : ℕ} (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) (u : (ZMod q)ˣ) :
    charOf H hH (u : ZMod q) = if u ∈ H then 1 else -1 := by
  rw [charOf, MulChar.ofUnitHom_coe]
  simp only [signHom, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs <;> simp

theorem charOf_nat {q : ℕ} (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) (n : ℕ) :
    charOf H hH (n : ZMod q) =
      (((if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
        else if n.Coprime q then -1 else 0) : ℝ) : ℂ) := by
  by_cases hn : n.Coprime q
  · set u := ZMod.unitOfCoprime n hn
    have hu : (u : ZMod q) = n := by simp [u]
    have hiff : (∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n) ↔ u ∈ H := by
      constructor
      · rintro ⟨h, hH', he⟩
        have : h = u := Units.ext (by rw [he, hu])
        rwa [← this]
      · intro h; exact ⟨u, h, hu⟩
    have hc : charOf H hH (n : ZMod q) = if u ∈ H then 1 else -1 := by rw [← hu, charOf_unit]
    rw [hc]
    by_cases hm : u ∈ H
    · rw [if_pos hm, if_pos (hiff.mpr hm)]; simp
    · rw [if_neg hm, if_neg (fun h => hm (hiff.mp h)), if_pos hn]; simp
  · have hnu : ¬ IsUnit (n : ZMod q) := by
      rwa [ZMod.isUnit_iff_coprime]
    have hex : ¬ ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n := by
      rintro ⟨h, -, he⟩
      exact hnu (he ▸ h.isUnit)
    rw [MulChar.map_nonunit _ hnu, if_neg hex, if_neg hn]
    simp

theorem charOf_sq {q : ℕ} (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) :
    charOf H hH ^ 2 = 1 := by
  apply MulChar.ext
  intro u
  rw [pow_two, MulChar.mul_apply, charOf_unit, MulChar.one_apply_coe]
  split_ifs <;> simp

theorem charOf_ne_one {q : ℕ} (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) :
    charOf H hH ≠ 1 := by
  have hne : H ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at hH
    exact absurd hH (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, u ∉ H := by
    by_contra hall
    exact hne (eq_top_iff.mpr fun x _ => by by_contra hx; exact hall ⟨x, hx⟩)
  intro h1
  have := congrArg (fun χ : DirichletCharacter ℂ q => χ (u : ZMod q)) h1
  simp only [charOf_unit, if_neg hu, MulChar.one_apply_coe] at this
  norm_num at this

/-! ### Part D: assembly -/

theorem lone : ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
    ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ) else if n.Coprime q then -1 else 0) / n)
        Filter.atTop (nhds L) ∧ c / Real.sqrt q ≤ L := by
  obtain ⟨c, hc, hlow⟩ := lower_bound
  refine ⟨c, hc, 1, ?_⟩
  intro q hq H hH
  let _ : NeZero q := ⟨by omega⟩
  set χ := charOf H hH
  refine ⟨(χ.LFunction 1).re, ?_, hlow q χ (charOf_sq H hH) (charOf_ne_one H hH)⟩
  set ψ : ℕ → ℝ := fun n => if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
    else if n.Coprime q then -1 else 0 with hψ
  have hT := ((Complex.continuous_re.tendsto _).comp
    (tendsto_partial χ (charOf_ne_one H hH))).comp (tendsto_add_atTop_nat 1)
  apply hT.congr
  intro N
  simp only [Function.comp_apply, Complex.re_sum]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    congr 1
    rw [charOf_nat, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, div_eq_mul_inv]

end LOne
end

section

open scoped Classical
open Finset

namespace LoD

noncomputable section

/-- Abstract hypotheses on a real character-like function. -/
structure Good (ψ : ℕ → ℝ) (q : ℕ) : Prop where
  qpos : 0 < q
  mul : ∀ m n, ψ (m * n) = ψ m * ψ n
  per : ∀ m n, m ≡ n [MOD q] → ψ m = ψ n
  zero : ∀ n, ¬ n.Coprime q → ψ n = 0
  pm : ∀ n, n.Coprime q → ψ n = 1 ∨ ψ n = -1
  abound : ∀ N, |∑ k ∈ Icc 1 N, ψ k| ≤ 2 * q

lemma Good.abs_le {ψ : ℕ → ℝ} {q : ℕ} (G : Good ψ q) (n : ℕ) : |ψ n| ≤ 1 := by
  by_cases h : n.Coprime q
  · rcases G.pm n h with h | h <;> simp [h]
  · simp [G.zero n h]

lemma Good.sq_eq {ψ : ℕ → ℝ} {q : ℕ} (G : Good ψ q) (n : ℕ) (h : n.Coprime q) : ψ n ^ 2 = 1 := by
  rcases G.pm n h with h | h <;> simp [h]

def S (ψ : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, ψ n / n
def A (ψ : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, ψ n

lemma S_succ (ψ : ℕ → ℝ) (N : ℕ) : S ψ (N + 1) = S ψ N + ψ (N + 1) / ((N : ℝ) + 1) := by
  unfold S; rw [Finset.sum_Icc_succ_top (by omega)]; push_cast; ring

lemma A_succ (ψ : ℕ → ℝ) (N : ℕ) : A ψ (N + 1) = A ψ N + ψ (N + 1) := by
  unfold A; rw [Finset.sum_Icc_succ_top (by omega)]

lemma tail_aux (ψ : ℕ → ℝ) (M : ℝ) (hA : ∀ N, |A ψ N| ≤ M) (N : ℕ) : ∀ j : ℕ,
    |S ψ (N + j) - S ψ N - A ψ (N + j) / ((N : ℝ) + j + 1) + A ψ N / ((N : ℝ) + 1)| ≤
      M * (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + j + 1)) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have e1 : N + (j + 1) = (N + j) + 1 := by omega
    rw [e1, S_succ, A_succ]
    set k : ℝ := (N : ℝ) + j + 1 with hk
    have hkpos : 0 < k := by positivity
    have hc : ((N + j : ℕ) : ℝ) + 1 = k := by push_cast; ring
    have hc2 : (N : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 = k + 1 := by push_cast; ring
    rw [hc, hc2]
    have key : S ψ (N + j) + ψ (N + j + 1) / k - S ψ N - (A ψ (N + j) + ψ (N + j + 1)) / (k + 1) +
        A ψ N / ((N : ℝ) + 1) =
        (S ψ (N + j) - S ψ N - A ψ (N + j) / k + A ψ N / ((N : ℝ) + 1)) +
        (A ψ (N + j) + ψ (N + j + 1)) / (k * (k + 1)) := by
      field_simp; ring
    rw [key]
    have hA' : |A ψ (N + j) + ψ (N + j + 1)| ≤ M := by rw [← A_succ]; exact hA _
    have h2 : |(A ψ (N + j) + ψ (N + j + 1)) / (k * (k + 1))| ≤ M * (1 / k - 1 / (k + 1)) := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < k * (k + 1))]
      have : M * (1 / k - 1 / (k + 1)) = M / (k * (k + 1)) := by field_simp; ring
      rw [this]
      exact div_le_div_of_nonneg_right hA' (by positivity)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ M * (1 / ((N : ℝ) + 1) - 1 / k) + M * (1 / k - 1 / (k + 1)) := add_le_add ih h2
      _ = _ := by ring

lemma tail_diff (ψ : ℕ → ℝ) (M : ℝ) (hA : ∀ N, |A ψ N| ≤ M) (N j : ℕ) :
    |S ψ (N + j) - S ψ N| ≤ 2 * M / ((N : ℝ) + 1) := by
  have h := tail_aux ψ M hA N j
  have h1 := hA (N + j)
  have h2 := hA N
  have p1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have p2 : (0 : ℝ) < (N : ℝ) + j + 1 := by positivity
  have e : S ψ (N + j) - S ψ N =
      (S ψ (N + j) - S ψ N - A ψ (N + j) / ((N : ℝ) + j + 1) + A ψ N / ((N : ℝ) + 1)) +
      A ψ (N + j) / ((N : ℝ) + j + 1) - A ψ N / ((N : ℝ) + 1) := by ring
  rw [e]
  have b1 : |A ψ (N + j) / ((N : ℝ) + j + 1)| ≤ M / ((N : ℝ) + j + 1) := by
    rw [abs_div, abs_of_pos p2]; exact div_le_div_of_nonneg_right h1 p2.le
  have b2 : |A ψ N / ((N : ℝ) + 1)| ≤ M / ((N : ℝ) + 1) := by
    rw [abs_div, abs_of_pos p1]; exact div_le_div_of_nonneg_right h2 p1.le
  calc _ ≤ |S ψ (N + j) - S ψ N - A ψ (N + j) / ((N : ℝ) + j + 1) + A ψ N / ((N : ℝ) + 1)| +
        |A ψ (N + j) / ((N : ℝ) + j + 1)| + |A ψ N / ((N : ℝ) + 1)| :=
          (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ M * (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + j + 1)) + M / ((N : ℝ) + j + 1) +
          M / ((N : ℝ) + 1) := by linarith
      _ = _ := by ring

lemma tail (ψ : ℕ → ℝ) (M L : ℝ) (hA : ∀ N, |A ψ N| ≤ M)
    (hL : Filter.Tendsto (S ψ) Filter.atTop (nhds L)) (N : ℕ) :
    |L - S ψ N| ≤ 2 * M / ((N : ℝ) + 1) := by
  have ht : Filter.Tendsto (fun K => |S ψ K - S ψ N|) Filter.atTop (nhds (|L - S ψ N|)) :=
    ((hL.sub_const (S ψ N)).abs)
  apply le_of_tendsto ht
  rw [Filter.eventually_atTop]
  refine ⟨N, fun K hK => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
  exact tail_diff ψ M hA N j


lemma count_le (q c M : ℕ) (hq : 0 < q) :
    |(((Icc 1 M).filter (fun l => l ≡ c [MOD q])).card : ℝ) - (M : ℝ) / q| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card 0 M hq c
  have hI : Icc 1 M = Ioc 0 M := by ext x; simp; omega
  rw [hI]
  have hqq : (0:ℚ) < q := by exact_mod_cast hq
  have h1 := Int.floor_le (((M : ℚ) - c) / q)
  have h2 := Int.lt_floor_add_one (((M : ℚ) - c) / q)
  have h3 := Int.floor_le ((((0 : ℕ) : ℚ) - c) / q)
  have h4 := Int.lt_floor_add_one ((((0 : ℕ) : ℚ) - c) / q)
  have huw : ((M : ℚ) - c) / q - (((0 : ℕ) : ℚ) - c) / q = (M : ℚ) / q := by
    field_simp; push_cast; ring
  have hM : (0:ℚ) ≤ (M:ℚ) / q := by positivity
  have ht0 : 0 ≤ ⌊((M : ℚ) - c) / q⌋ - ⌊(((0 : ℕ) : ℚ) - c) / q⌋ := by
    have : (-1 : ℚ) < ((⌊((M : ℚ) - c) / q⌋ - ⌊(((0 : ℕ) : ℚ) - c) / q⌋ : ℤ) : ℚ) := by
      push_cast; linarith
    have : (-1 : ℤ) < ⌊((M : ℚ) - c) / q⌋ - ⌊(((0 : ℕ) : ℚ) - c) / q⌋ := by exact_mod_cast this
    omega
  rw [max_eq_left ht0] at h
  have hq' : (((Ioc 0 M).filter (fun l => l ≡ c [MOD q])).card : ℚ) =
      ((⌊((M : ℚ) - c) / q⌋ - ⌊(((0 : ℕ) : ℚ) - c) / q⌋ : ℤ) : ℚ) := by exact_mod_cast h
  have key : |(((Ioc 0 M).filter (fun l => l ≡ c [MOD q])).card : ℚ) - (M : ℚ) / q| ≤ 1 := by
    rw [hq', abs_le]; push_cast; constructor <;> linarith
  have : (((Ioc 0 M).filter (fun l => l ≡ c [MOD q])).card : ℝ) - (M : ℝ) / q =
      (((((Ioc 0 M).filter (fun l => l ≡ c [MOD q])).card : ℚ) - (M : ℚ) / q : ℚ) : ℝ) := by
    push_cast; ring
  rw [this]; exact_mod_cast key

lemma count_le' (q c : ℕ) (Y : ℝ) (hq : 0 < q) (hY : 0 ≤ Y) :
    |(((Icc 1 ⌊Y⌋₊).filter (fun l => l ≡ c [MOD q])).card : ℝ) - Y / q| ≤ 2 := by
  have h := count_le q c ⌊Y⌋₊ hq
  have h1 := Nat.floor_le hY
  have h2 := Nat.lt_floor_add_one Y
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have : |(⌊Y⌋₊ : ℝ) / q - Y / q| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hqp, div_le_one hqp, abs_le]
    constructor <;> linarith
  calc _ = |((((Icc 1 ⌊Y⌋₊).filter (fun l => l ≡ c [MOD q])).card : ℝ) - (⌊Y⌋₊ : ℝ) / q) +
        ((⌊Y⌋₊ : ℝ) / q - Y / q)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add h this
    _ = 2 := by norm_num

lemma exists_sol (q u b : ℕ) (hq : 0 < q) (hu : u.Coprime q) : ∃ c, u * c ≡ b [MOD q] := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨((((ZMod.unitOfCoprime u hu)⁻¹ : (ZMod q)ˣ) : ZMod q) * b).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← mul_assoc]
  have : (u : ZMod q) = ((ZMod.unitOfCoprime u hu : (ZMod q)ˣ) : ZMod q) := by simp
  rw [this, Units.mul_inv, one_mul]

lemma iff_sol (q u b c : ℕ) (hu : u.Coprime q) (hc : u * c ≡ b [MOD q]) (k : ℕ) :
    u * k ≡ b [MOD q] ↔ k ≡ c [MOD q] := by
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime hu.symm (h.trans hc.symm)
  · intro h; exact (Nat.ModEq.mul_left u h).trans hc

lemma cop_sol (q u b c : ℕ) (hb : b.Coprime q) (hc : u * c ≡ b [MOD q]) : c.Coprime q := by
  have : (u * c).Coprime q := by
    unfold Nat.Coprime; rw [hc.gcd_eq]; exact hb
  exact Nat.Coprime.coprime_mul_left this

lemma Good.psi_sol {ψ : ℕ → ℝ} {q : ℕ} (G : Good ψ q) (u b c : ℕ) (hu : u.Coprime q)
    (hc : u * c ≡ b [MOD q]) : ψ c = ψ u * ψ b := by
  have h1 : ψ u * ψ c = ψ b := by rw [← G.mul]; exact G.per _ _ hc
  have h2 := G.sq_eq u hu
  calc ψ c = ψ u ^ 2 * ψ c := by rw [h2, one_mul]
    _ = ψ u * (ψ u * ψ c) := by ring
    _ = _ := by rw [h1]

/-- Pair-sum form of `Σ_{n ≤ N, D ∣ n, n ≡ b} (1 * ψ)(n)`. -/
def P (ψ : ℕ → ℝ) (q D N b : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N, if k * l ≤ N ∧ D ∣ k * l ∧ k * l ≡ b [MOD q] then ψ k else 0

lemma box (f : ℕ → ℕ → ℝ) (N R1 R2 : ℕ) (h1 : N ≤ R1) (h2 : N ≤ R2)
    (hf : ∀ k l, 1 ≤ k → 1 ≤ l → N < k * l → f k l = 0) :
    ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N, f k l = ∑ k ∈ Icc 1 R1, ∑ l ∈ Icc 1 R2, f k l := by
  have hin : ∀ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N, f k l = ∑ l ∈ Icc 1 R2, f k l := by
    intro k hk
    apply Finset.sum_subset (Icc_subset_Icc le_rfl h2)
    intro l hl hl'
    simp only [mem_Icc] at hk hl hl'
    apply hf k l hk.1 hl.1
    calc N < l := by omega
      _ ≤ k * l := Nat.le_mul_of_pos_left l (by omega)
  rw [sum_congr rfl hin]
  apply Finset.sum_subset (Icc_subset_Icc le_rfl h1)
  intro k hk hk'
  simp only [mem_Icc] at hk hk'
  apply sum_eq_zero; intro l hl; simp only [mem_Icc] at hl
  apply hf k l hk.1 hl.1
  calc N < k := by omega
    _ ≤ k * l := Nat.le_mul_of_pos_right k (by omega)

lemma sum_dvd (p N : ℕ) (hp : 0 < p) (g : ℕ → ℝ) :
    ∑ k ∈ Icc 1 N, (if p ∣ k then g k else 0) = ∑ k ∈ Icc 1 (N / p), g (p * k) := by
  rw [← sum_filter]
  symm
  apply Finset.sum_nbij (fun k => p * k)
  · intro k hk
    simp only [mem_Icc, mem_filter] at hk ⊢
    have := (Nat.le_div_iff_mul_le hp).1 hk.2
    refine ⟨⟨?_, by linarith⟩, dvd_mul_right p k⟩
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne' (by omega))
  · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp h
  · intro k hk
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hk
    obtain ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩ := hk
    refine ⟨m, ?_, rfl⟩
    simp only [coe_Icc, Set.mem_Icc]
    refine ⟨?_, (Nat.le_div_iff_mul_le hp).2 (by linarith)⟩
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at h1
    · exact h
  · intro k _; rfl

lemma cond_iff (q p D N b b' m : ℕ) (hp : 0 < p) (hpD : p.Coprime D) (hpq : p.Coprime q)
    (h1 : p * b' ≡ b [MOD q]) :
    (p * m ≤ N ∧ D ∣ p * m ∧ p * m ≡ b [MOD q]) ↔ (m ≤ N / p ∧ D ∣ m ∧ m ≡ b' [MOD q]) := by
  rw [Nat.le_div_iff_mul_le hp, mul_comm m p, Nat.Coprime.dvd_mul_left hpD.symm,
    iff_sol q p b b' hpq h1]

lemma P_rec {ψ : ℕ → ℝ} {q : ℕ} (G : Good ψ q) (p D N b b' b'' : ℕ) (hp : p.Prime)
    (hpD : p.Coprime D) (hpq : p.Coprime q) (h1 : p * b' ≡ b [MOD q]) (h2 : p * b'' ≡ b' [MOD q]) :
    P ψ q (p * D) N b = ψ p * P ψ q D (N / p) b' + P ψ q D (N / p) b' -
      ψ p * P ψ q D (N / p / p) b'' := by
  have hp0 := hp.pos
  set F : ℕ → ℕ → ℝ := fun k l =>
    if k * l ≤ N ∧ D ∣ k * l ∧ k * l ≡ b [MOD q] then ψ k else 0 with hF
  have hpt : ∀ k l, (if k * l ≤ N ∧ p * D ∣ k * l ∧ k * l ≡ b [MOD q] then ψ k else 0) =
      (if p ∣ k then F k l else 0) + (if p ∣ l then F k l else 0) -
        (if p ∣ k then (if p ∣ l then F k l else 0) else 0) := by
    intro k l
    have e1 : p * D ∣ k * l ↔ p ∣ k * l ∧ D ∣ k * l :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun ⟨a, c⟩ => Nat.Coprime.mul_dvd_of_dvd_of_dvd hpD a c⟩
    have e2 : p ∣ k * l ↔ p ∣ k ∨ p ∣ l := hp.dvd_mul
    simp only [e1, e2]
    by_cases hk : p ∣ k <;> by_cases hl : p ∣ l <;> simp [hk, hl, hF]
  unfold P
  simp_rw [hpt, sum_sub_distrib, sum_add_distrib]
  -- first piece
  have T1 : ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N, (if p ∣ k then F k l else 0) =
      ψ p * ∑ k ∈ Icc 1 (N / p), ∑ l ∈ Icc 1 (N / p),
        if k * l ≤ N / p ∧ D ∣ k * l ∧ k * l ≡ b' [MOD q] then ψ k else 0 := by
    have : ∀ k, ∑ l ∈ Icc 1 N, (if p ∣ k then F k l else 0) =
        if p ∣ k then ∑ l ∈ Icc 1 N, F k l else 0 := fun k => by
      split_ifs <;> simp
    simp_rw [this]
    have hb := box (fun k l => if k * l ≤ N / p ∧ D ∣ k * l ∧ k * l ≡ b' [MOD q] then ψ k else 0)
      (N / p) (N / p) N le_rfl (Nat.div_le_self _ _) (fun k l _ _ h => by simp; omega)
    rw [sum_dvd p N hp0, hb, mul_sum]
    apply sum_congr rfl; intro k _
    rw [mul_sum]; apply sum_congr rfl; intro l _
    simp only [hF]
    rw [mul_assoc, if_congr (cond_iff q p D N b b' (k * l) hp0 hpD hpq h1) rfl rfl, G.mul]
    split_ifs <;> simp
  have T2 : ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N, (if p ∣ l then F k l else 0) =
      ∑ k ∈ Icc 1 (N / p), ∑ l ∈ Icc 1 (N / p),
        if k * l ≤ N / p ∧ D ∣ k * l ∧ k * l ≡ b' [MOD q] then ψ k else 0 := by
    simp_rw [sum_dvd p N hp0 (fun l => F _ l)]
    have hb := box (fun k l => if k * l ≤ N / p ∧ D ∣ k * l ∧ k * l ≡ b' [MOD q] then ψ k else 0)
      (N / p) N (N / p) (Nat.div_le_self _ _) le_rfl (fun k l _ _ h => by simp; omega)
    rw [hb]
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro l _
    simp only [hF]
    rw [show k * (p * l) = p * (k * l) by ring,
      if_congr (cond_iff q p D N b b' (k * l) hp0 hpD hpq h1) rfl rfl]
  have T3 : ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N,
      (if p ∣ k then (if p ∣ l then F k l else 0) else 0) =
      ψ p * ∑ k ∈ Icc 1 (N / p / p), ∑ l ∈ Icc 1 (N / p / p),
        if k * l ≤ N / p / p ∧ D ∣ k * l ∧ k * l ≡ b'' [MOD q] then ψ k else 0 := by
    have : ∀ k, ∑ l ∈ Icc 1 N, (if p ∣ k then (if p ∣ l then F k l else 0) else 0) =
        if p ∣ k then ∑ l ∈ Icc 1 N, (if p ∣ l then F k l else 0) else 0 := fun k => by
      split_ifs <;> simp
    simp_rw [this]
    rw [sum_dvd p N hp0]
    simp_rw [sum_dvd p N hp0 (fun l => F _ l)]
    have hb := box (fun k l => if k * l ≤ N / p / p ∧ D ∣ k * l ∧ k * l ≡ b'' [MOD q] then ψ k else 0)
      (N / p / p) (N / p) (N / p) (Nat.div_le_self _ _) (Nat.div_le_self _ _)
      (fun k l _ _ h => by simp; omega)
    rw [hb, mul_sum]
    apply sum_congr rfl; intro k _
    rw [mul_sum]; apply sum_congr rfl; intro l _
    simp only [hF]
    rw [show p * k * (p * l) = p * (p * (k * l)) by ring,
      if_congr ((cond_iff q p D N b b' (p * (k * l)) hp0 hpD hpq h1).trans
        (cond_iff q p D (N / p) b' b'' (k * l) hp0 hpD hpq h2)) rfl rfl,
      G.mul]
    split_ifs <;> simp
  rw [T1, T2, T3]

lemma innerA {ψ : ℕ → ℝ} {q : ℕ} (G : Good ψ q) (X : ℝ) (hX : 0 ≤ X) (b k : ℕ) (hk : 1 ≤ k) :
    |∑ l ∈ Icc 1 ⌊X⌋₊, (if k * l ≤ ⌊X⌋₊ ∧ 1 ∣ k * l ∧ k * l ≡ b [MOD q] then ψ k else 0) -
      ψ k * (X / k / q)| ≤ 2 := by
  by_cases hc : k.Coprime q
  · obtain ⟨c, hc'⟩ := exists_sol q k b G.qpos hc
    have hfil : (Icc 1 ⌊X⌋₊).filter (fun l => k * l ≤ ⌊X⌋₊ ∧ 1 ∣ k * l ∧ k * l ≡ b [MOD q]) =
        (Icc 1 ⌊X / k⌋₊).filter (fun l => l ≡ c [MOD q]) := by
      rw [Nat.floor_div_natCast]
      ext l
      simp only [mem_filter, mem_Icc, one_dvd, true_and, iff_sol q k b c hc hc' l,
        Nat.le_div_iff_mul_le hk]
      constructor
      · rintro ⟨⟨h1, _⟩, h3, h4⟩; exact ⟨⟨h1, by rw [mul_comm]; exact h3⟩, h4⟩
      · rintro ⟨⟨h1, h3⟩, h4⟩
        refine ⟨⟨h1, ?_⟩, by rw [mul_comm]; exact h3, h4⟩
        nlinarith
    rw [← sum_filter, hfil, sum_const, nsmul_eq_mul]
    have hcnt := count_le' q c (X / k) G.qpos (by positivity)
    calc _ = |ψ k| * |(((Icc 1 ⌊X / k⌋₊).filter (fun l => l ≡ c [MOD q])).card : ℝ) - X / k / q| := by
          rw [← abs_mul]; ring_nf
      _ ≤ 1 * 2 := mul_le_mul (G.abs_le k) hcnt (abs_nonneg _) zero_le_one
      _ = 2 := by norm_num
  · simp [G.zero k hc]

lemma innerB {ψ : ℕ → ℝ} {q : ℕ} (G : Good ψ q) (X : ℝ) (hX : 0 ≤ X) (b : ℕ) (hb : b.Coprime q)
    (s l : ℕ) (hs : s * s ≤ ⌊X⌋₊) (hl1 : 1 ≤ l) (hls : l ≤ s) :
    |∑ k ∈ Ioc s ⌊X⌋₊, (if k * l ≤ ⌊X⌋₊ ∧ 1 ∣ k * l ∧ k * l ≡ b [MOD q] then ψ k else 0) -
      ψ b * ψ l * (X / l / q - s / q)| ≤ 3 := by
  set N := ⌊X⌋₊ with hN
  have hsN : s ≤ N := le_trans (Nat.le_mul_self s) hs
  by_cases hc : l.Coprime q
  · obtain ⟨c, hc'⟩ := exists_sol q l b G.qpos hc
    have hψc : ψ c = ψ l * ψ b := G.psi_sol l b c hc hc'
    have hpt : ∀ k, (if k * l ≤ N ∧ 1 ∣ k * l ∧ k * l ≡ b [MOD q] then ψ k else 0) =
        if k * l ≤ N ∧ k ≡ c [MOD q] then ψ b * ψ l else 0 := by
      intro k
      have e : k * l ≡ b [MOD q] ↔ k ≡ c [MOD q] := by
        rw [mul_comm]; exact iff_sol q l b c hc hc' k
      by_cases h : k * l ≤ N ∧ k ≡ c [MOD q]
      · rw [if_pos ⟨h.1, one_dvd _, e.2 h.2⟩, if_pos h, G.per k c h.2, hψc]; ring
      · rw [if_neg, if_neg h]; rintro ⟨h1, _, h3⟩; exact h ⟨h1, e.1 h3⟩
    simp_rw [hpt]
    set v := ψ b * ψ l with hv
    have hsplit := Finset.sum_Ioc_consecutive
      (fun k => if k * l ≤ N ∧ k ≡ c [MOD q] then v else 0) (Nat.zero_le s) hsN
    have hall : ∑ k ∈ Ioc 0 N, (if k * l ≤ N ∧ k ≡ c [MOD q] then v else 0) =
        (((Icc 1 ⌊X / l⌋₊).filter (fun k => k ≡ c [MOD q])).card : ℝ) * v := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.floor_div_natCast]
      apply congrArg (fun t : Finset ℕ => (t.card : ℝ) * v)
      ext k
      simp only [mem_filter, mem_Ioc, mem_Icc, Nat.le_div_iff_mul_le hl1]
      constructor
      · rintro ⟨⟨h1, _⟩, h3, h4⟩; exact ⟨⟨h1, h3⟩, h4⟩
      · rintro ⟨⟨h1, h3⟩, h4⟩
        refine ⟨⟨h1, ?_⟩, h3, h4⟩
        nlinarith
    have hlow : ∑ k ∈ Ioc 0 s, (if k * l ≤ N ∧ k ≡ c [MOD q] then v else 0) =
        (((Icc 1 s).filter (fun k => k ≡ c [MOD q])).card : ℝ) * v := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply congrArg (fun t : Finset ℕ => (t.card : ℝ) * v)
      ext k
      simp only [mem_filter, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, _, h4⟩; exact ⟨⟨h1, h2⟩, h4⟩
      · rintro ⟨⟨h1, h2⟩, h4⟩
        refine ⟨⟨h1, h2⟩, ?_, h4⟩
        calc k * l ≤ s * s := Nat.mul_le_mul h2 hls
          _ ≤ N := hs
    have hmid : ∑ k ∈ Ioc s N, (if k * l ≤ N ∧ k ≡ c [MOD q] then v else 0) =
        (((Icc 1 ⌊X / l⌋₊).filter (fun k => k ≡ c [MOD q])).card : ℝ) * v -
        (((Icc 1 s).filter (fun k => k ≡ c [MOD q])).card : ℝ) * v := by
      rw [← hall, ← hlow, ← hsplit]; ring
    rw [hmid]
    have c1 := count_le' q c (X / l) G.qpos (by positivity)
    have c2 := count_le q c s G.qpos
    have hv1 : |v| ≤ 1 := by
      rw [hv, abs_mul]
      calc |ψ b| * |ψ l| ≤ 1 * 1 := mul_le_mul (G.abs_le b) (G.abs_le l) (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    calc _ = |v| * |((((Icc 1 ⌊X / l⌋₊).filter (fun k => k ≡ c [MOD q])).card : ℝ) - X / l / q) -
          ((((Icc 1 s).filter (fun k => k ≡ c [MOD q])).card : ℝ) - s / q)| := by
          rw [← abs_mul]; ring_nf
      _ ≤ 1 * (2 + 1) := by
          apply mul_le_mul hv1 _ (abs_nonneg _) zero_le_one
          exact (abs_sub _ _).trans (add_le_add c1 c2)
      _ = 3 := by norm_num
  · have h0 : ∀ k ∈ Ioc s N, (if k * l ≤ N ∧ 1 ∣ k * l ∧ k * l ≡ b [MOD q] then ψ k else 0) = 0 := by
      intro k _
      rw [if_neg]
      rintro ⟨_, _, h3⟩
      apply hc
      have : (k * l).Coprime q := by unfold Nat.Coprime; rw [h3.gcd_eq]; exact hb
      exact Nat.Coprime.coprime_mul_left this
    rw [sum_eq_zero h0]
    simp [G.zero l hc]

lemma base {ψ : ℕ → ℝ} {q : ℕ} (G : Good ψ q) (L : ℝ)
    (hL : ∀ N : ℕ, |L - S ψ N| ≤ 2 * (2 * q) / ((N : ℝ) + 1))
    (X : ℝ) (hX : 0 ≤ X) (b : ℕ) (hb : b.Coprime q) :
    |P ψ q 1 ⌊X⌋₊ b - (1 + ψ b) * L * X / q| ≤ 16 * Real.sqrt X := by
  set N := ⌊X⌋₊ with hN
  set s := Nat.sqrt N with hsdef
  have hs1 : s * s ≤ N := Nat.sqrt_le N
  have hs2 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have hsN : s ≤ N := Nat.sqrt_le_self N
  have hqp : (0 : ℝ) < q := by exact_mod_cast G.qpos
  set F : ℕ → ℕ → ℝ := fun k l =>
    if k * l ≤ N ∧ 1 ∣ k * l ∧ k * l ≡ b [MOD q] then ψ k else 0 with hF
  have hI : ∀ m, Icc 1 m = Ioc 0 m := fun m => by ext x; simp; omega
  have hsplit : P ψ q 1 N b = ∑ k ∈ Icc 1 s, ∑ l ∈ Icc 1 N, F k l +
      ∑ l ∈ Icc 1 s, ∑ k ∈ Ioc s N, F k l := by
    unfold P
    have e1 : ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N, F k l = ∑ k ∈ Icc 1 s, ∑ l ∈ Icc 1 N, F k l +
        ∑ k ∈ Ioc s N, ∑ l ∈ Icc 1 N, F k l := by
      rw [hI N, hI s, sum_Ioc_consecutive _ (Nat.zero_le s) hsN, ← hI N]
    have e2 : ∀ k ∈ Ioc s N, ∑ l ∈ Icc 1 N, F k l = ∑ l ∈ Icc 1 s, F k l := by
      intro k hk
      symm
      apply sum_subset (Icc_subset_Icc le_rfl hsN)
      intro l hl hl'
      simp only [mem_Icc, mem_Ioc] at hk hl hl'
      simp only [hF]
      rw [if_neg]
      rintro ⟨h1, _⟩
      have : (s + 1) * (s + 1) ≤ k * l := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact e1.trans (by rw [sum_congr rfl e2]; congr 1; exact sum_comm)
  -- real facts
  have hX0 : (N : ℝ) ≤ X := Nat.floor_le hX
  have hX1 : X < N + 1 := Nat.lt_floor_add_one X
  have hsX : (s : ℝ) ≤ Real.sqrt X := by
    have : ((s * s : ℕ) : ℝ) ≤ X := le_trans (by exact_mod_cast hs1) hX0
    calc (s : ℝ) = Real.sqrt ((s : ℝ) * s) := (Real.sqrt_mul_self (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by push_cast at this; exact this)
  have hXs : Real.sqrt X ≤ s + 1 := by
    have h' : ((N + 1 : ℕ) : ℝ) ≤ ((s + 1) * (s + 1) : ℕ) := by exact_mod_cast hs2
    push_cast at h'
    calc Real.sqrt X ≤ Real.sqrt (((s : ℝ) + 1) * ((s : ℝ) + 1)) := Real.sqrt_le_sqrt (by linarith)
      _ = s + 1 := Real.sqrt_mul_self (by positivity)
  have hXdiv : X / ((s : ℝ) + 1) ≤ Real.sqrt X := by
    rw [div_le_iff₀ (by positivity)]
    calc X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX).symm
      _ ≤ Real.sqrt X * (s + 1) := mul_le_mul_of_nonneg_left hXs (Real.sqrt_nonneg _)
  -- EA
  have hEA : |∑ k ∈ Icc 1 s, ∑ l ∈ Icc 1 N, F k l - X / q * S ψ s| ≤ 2 * s := by
    have : X / q * S ψ s = ∑ k ∈ Icc 1 s, ψ k * (X / k / q) := by
      unfold S; rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [this, ← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ Icc 1 s, |∑ l ∈ Icc 1 N, F k l - ψ k * (X / k / q)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc 1 s, (2 : ℝ) := by
          apply sum_le_sum; intro k hk
          exact innerA G X hX b k (mem_Icc.1 hk).1
      _ = 2 * s := by simp; ring
  have hEB : |∑ l ∈ Icc 1 s, ∑ k ∈ Ioc s N, F k l -
      ψ b * (X / q * S ψ s - s / q * A ψ s)| ≤ 3 * s := by
    have : ψ b * (X / q * S ψ s - s / q * A ψ s) =
        ∑ l ∈ Icc 1 s, ψ b * ψ l * (X / l / q - s / q) := by
      unfold S A
      rw [mul_sum (Icc 1 s) _ (X / q), mul_sum (Icc 1 s) _ ((s : ℝ) / q), ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl; intro l _; ring
    rw [this, ← sum_sub_distrib]
    calc _ ≤ ∑ l ∈ Icc 1 s, |∑ k ∈ Ioc s N, F k l - ψ b * ψ l * (X / l / q - s / q)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Icc 1 s, (3 : ℝ) := by
          apply sum_le_sum; intro l hl
          exact innerB G X hX b hb s l hs1 (mem_Icc.1 hl).1 (mem_Icc.1 hl).2
      _ = 3 * s := by simp; ring
  have hZ : |X / q * (S ψ s - L)| ≤ 4 * Real.sqrt X := by
    have h := hL s
    rw [abs_sub_comm] at h
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ X / q)]
    calc X / q * |S ψ s - L| ≤ X / q * (2 * (2 * q) / ((s : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 4 * (X / ((s : ℝ) + 1)) := by field_simp; ring
      _ ≤ 4 * Real.sqrt X := by linarith
  have hY : |s / q * A ψ s| ≤ 2 * s := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ s / q)]
    calc (s : ℝ) / q * |A ψ s| ≤ s / q * (2 * q) := mul_le_mul_of_nonneg_left (G.abound s) (by positivity)
      _ = 2 * s := by field_simp
  have hpsib := G.abs_le b
  have hW : |ψ b * (X / q * (S ψ s - L) - s / q * A ψ s)| ≤ 4 * Real.sqrt X + 2 * s := by
    rw [abs_mul]
    calc |ψ b| * |X / q * (S ψ s - L) - s / q * A ψ s| ≤ 1 * (4 * Real.sqrt X + 2 * s) :=
          mul_le_mul hpsib ((abs_sub _ _).trans (add_le_add hZ hY)) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [hsplit]
  have e : ∑ k ∈ Icc 1 s, ∑ l ∈ Icc 1 N, F k l + ∑ l ∈ Icc 1 s, ∑ k ∈ Ioc s N, F k l -
      (1 + ψ b) * L * X / q =
      (∑ k ∈ Icc 1 s, ∑ l ∈ Icc 1 N, F k l - X / q * S ψ s) + X / q * (S ψ s - L) +
      (∑ l ∈ Icc 1 s, ∑ k ∈ Ioc s N, F k l - ψ b * (X / q * S ψ s - s / q * A ψ s)) +
      ψ b * (X / q * (S ψ s - L) - s / q * A ψ s) := by ring
  rw [e]
  have t1 := abs_add_le (∑ k ∈ Icc 1 s, ∑ l ∈ Icc 1 N, F k l - X / q * S ψ s) (X / q * (S ψ s - L))
  have t2 := abs_add_le ((∑ k ∈ Icc 1 s, ∑ l ∈ Icc 1 N, F k l - X / q * S ψ s) + X / q * (S ψ s - L))
    (∑ l ∈ Icc 1 s, ∑ k ∈ Ioc s N, F k l - ψ b * (X / q * S ψ s - s / q * A ψ s))
  have t3 := abs_add_le ((∑ k ∈ Icc 1 s, ∑ l ∈ Icc 1 N, F k l - X / q * S ψ s) + X / q * (S ψ s - L) +
      (∑ l ∈ Icc 1 s, ∑ k ∈ Ioc s N, F k l - ψ b * (X / q * S ψ s - s / q * A ψ s)))
    (ψ b * (X / q * (S ψ s - L) - s / q * A ψ s))
  have hsq0 := Real.sqrt_nonneg X
  linarith

/-- The local density `h(d) = ∏_{p ∣ d} ((1 + ψ(p))/p - ψ(p)/p²)`. -/
def hD (ψ : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, ((1 + ψ p) / p - ψ p / (p : ℝ) ^ 2)

lemma main_ind {ψ : ℕ → ℝ} {q : ℕ} (G : Good ψ q) (L : ℝ)
    (hL : ∀ N : ℕ, |L - S ψ N| ≤ 2 * (2 * q) / ((N : ℝ) + 1)) :
    ∀ d : ℕ, Squarefree d → d.Coprime q → ∀ X : ℝ, 0 ≤ X → ∀ b : ℕ, b.Coprime q →
      |P ψ q d ⌊X⌋₊ b - (1 + ψ b) * hD ψ d * L * X / q| ≤
        16 * 3 ^ d.primeFactors.card * Real.sqrt (X / d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd hdq X hX b hb
  by_cases hd1 : d = 1
  · subst hd1
    simpa [hD] using base G L hL X hX b hb
  have hd0 : d ≠ 0 := hd.ne_zero
  have hp : (d.minFac).Prime := Nat.minFac_prime hd1
  obtain ⟨d', hd'⟩ := Nat.minFac_dvd d
  set p := d.minFac with hpdef
  have hd'0 : d' ≠ 0 := by rintro rfl; simp at hd'; exact hd0 hd'
  have hsqd : Squarefree (p * d') := hd' ▸ hd
  have hsq' : Squarefree d' := Squarefree.of_mul_right hsqd
  have hpd' : p.Coprime d' := Nat.coprime_of_squarefree_mul hsqd
  have hpq : p.Coprime q := Nat.Coprime.coprime_dvd_left ⟨d', hd'⟩ hdq
  have hd'q : d'.Coprime q := Nat.Coprime.coprime_dvd_left ⟨p, by rw [hd', mul_comm]⟩ hdq
  have hlt : d' < d := by
    rw [hd']
    have := hp.two_le
    have : 0 < d' := Nat.pos_of_ne_zero hd'0
    nlinarith
  obtain ⟨b', hb'⟩ := exists_sol q p b G.qpos hpq
  obtain ⟨b'', hb''⟩ := exists_sol q p b' G.qpos hpq
  have hb'c := cop_sol q p b b' hb hb'
  have hb''c := cop_sol q p b' b'' hb'c hb''
  have ψb' : ψ b' = ψ p * ψ b := G.psi_sol p b b' hpq hb'
  have hsqp := G.sq_eq p hpq
  have ψb'' : ψ b'' = ψ b := by
    rw [G.psi_sol p b' b'' hpq hb'', ψb', ← mul_assoc, ← sq, hsqp, one_mul]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have IH1 := ih d' hlt hsq' hd'q (X / p) (by positivity) b' hb'c
  have IH2 := ih d' hlt hsq' hd'q (X / p / p) (by positivity) b'' hb''c
  have hrec := P_rec G p d' ⌊X⌋₊ b b' b'' hp hpd' hpq hb' hb''
  rw [← Nat.floor_div_natCast, ← Nat.floor_div_natCast] at hrec
  have hnot : p ∉ d'.primeFactors := fun h =>
    (Nat.Prime.coprime_iff_not_dvd hp).1 hpd' (Nat.dvd_of_mem_primeFactors h)
  have hpf : (p * d').primeFactors = insert p d'.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hd'0, hp.primeFactors, insert_eq]
  have hhD : hD ψ (p * d') = ((1 + ψ p) / p - ψ p / (p : ℝ) ^ 2) * hD ψ d' := by
    unfold hD; rw [hpf, prod_insert hnot]
  have hcard : (p * d').primeFactors.card = d'.primeFactors.card + 1 := by
    rw [hpf, card_insert_of_notMem hnot]
  rw [hd', hrec, hhD, hcard, ψb'] at *
  rw [ψb''] at IH2
  set P1 := P ψ q d' ⌊X / p⌋₊ b'
  set P2 := P ψ q d' ⌊X / p / p⌋₊ b''
  set E : ℝ := 16 * 3 ^ d'.primeFactors.card
  have hE : 0 ≤ E := by positivity
  set M1 := (1 + ψ p * ψ b) * hD ψ d' * L * (X / p) / q
  set M2 := (1 + ψ b) * hD ψ d' * L * (X / p / p) / q
  have hzero : ψ p * M1 + M1 - ψ p * M2 =
      (1 + ψ b) * (((1 + ψ p) / p - ψ p / (p : ℝ) ^ 2) * hD ψ d') * L * X / q := by
    simp only [M1, M2]
    linear_combination (ψ b * hD ψ d' * L * X / (p * q)) * hsqp
  have e : ψ p * P1 + P1 - ψ p * P2 -
      (1 + ψ b) * (((1 + ψ p) / p - ψ p / (p : ℝ) ^ 2) * hD ψ d') * L * X / q =
      ψ p * (P1 - M1) + (P1 - M1) - ψ p * (P2 - M2) := by rw [← hzero]; ring
  rw [e]
  have hψp := G.abs_le p
  have s1 : Real.sqrt (X / p / d') = Real.sqrt (X / ((p * d' : ℕ) : ℝ)) := by
    congr 1; push_cast; rw [div_div]
  have s2 : Real.sqrt (X / p / p / d') ≤ Real.sqrt (X / p / d') := by
    apply Real.sqrt_le_sqrt
    have : X / p / p / d' = X / p / d' / p := by ring
    rw [this]
    exact div_le_self (by positivity) hp1
  have a1 : |ψ p * (P1 - M1)| ≤ |P1 - M1| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hψp
  have a2 : |ψ p * (P2 - M2)| ≤ |P2 - M2| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hψp
  have t := abs_sub (ψ p * (P1 - M1) + (P1 - M1)) (ψ p * (P2 - M2))
  have t2 := abs_add_le (ψ p * (P1 - M1)) (P1 - M1)
  have hE2 : E * Real.sqrt (X / p / p / d') ≤ E * Real.sqrt (X / p / d') :=
    mul_le_mul_of_nonneg_left s2 hE
  calc _ ≤ 3 * (E * Real.sqrt (X / p / d')) := by linarith
    _ = 16 * 3 ^ (d'.primeFactors.card + 1) * Real.sqrt (X / ((p * d' : ℕ) : ℝ)) := by
      rw [s1]; simp only [E]; ring

lemma conv (ψ : ℕ → ℝ) (q d N a : ℕ) :
    ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n ∧ n ≡ a [MOD q]), ∑ e ∈ n.divisors, ψ e =
      P ψ q d N a := by
  have h1 : ∀ n ∈ Icc 1 N, ∑ e ∈ n.divisors, ψ e =
      ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N, if k * l = n then ψ k else 0 := by
    intro n hn
    simp only [mem_Icc] at hn
    have h2 : ∀ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N, (if k * l = n then ψ k else 0) =
        if k ∣ n then ψ k else 0 := by
      intro k hk
      simp only [mem_Icc] at hk
      split_ifs with hkn
      · obtain ⟨m, rfl⟩ := hkn
        rw [sum_eq_single m]
        · simp
        · intro l _ hlm; rw [if_neg]; intro h; exact hlm (Nat.eq_of_mul_eq_mul_left (by omega) h)
        · intro hm; exfalso; apply hm; simp only [mem_Icc]
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h; simp at hn
          · exact ⟨h, by nlinarith⟩
      · apply sum_eq_zero; intro l _; rw [if_neg]; rintro rfl; exact hkn (dvd_mul_right k l)
    rw [sum_congr rfl h2, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext k; simp only [mem_filter, mem_Icc, Nat.mem_divisors]; constructor
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), le_trans (Nat.le_of_dvd (by omega) h) hn.2⟩, h⟩
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
  rw [sum_congr rfl (fun n hn => h1 n (mem_filter.1 hn).1)]
  unfold P
  rw [sum_comm]; apply sum_congr rfl; intro k hk
  rw [sum_comm]; apply sum_congr rfl; intro l hl
  rw [sum_ite_eq]
  simp only [mem_Icc] at hk hl
  have hkl : 1 ≤ k * l := Nat.mul_pos (by omega) (by omega)
  by_cases hc : k * l ≤ N ∧ d ∣ k * l ∧ k * l ≡ a [MOD q]
  · rw [if_pos hc, if_pos]; simp only [mem_filter, mem_Icc]; exact ⟨⟨hkl, hc.1⟩, hc.2⟩
  · rw [if_neg hc, if_neg]; simp only [mem_filter, mem_Icc]
    rintro ⟨⟨_, h1⟩, h2⟩; exact hc ⟨h1, h2⟩

/-! ### The concrete character -/

def psiH (q : ℕ) (H : Subgroup (ZMod q)ˣ) (n : ℕ) : ℝ :=
  if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then 1 else if n.Coprime q then -1 else 0

lemma psi_mem (q : ℕ) (H : Subgroup (ZMod q)ˣ) (n : ℕ) (hn : n.Coprime q) :
    (∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n) ↔ ZMod.unitOfCoprime n hn ∈ H := by
  constructor
  · rintro ⟨h, hH, he⟩
    have : h = ZMod.unitOfCoprime n hn := Units.ext (by simpa using he)
    rwa [← this]
  · intro h; exact ⟨_, h, by simp⟩

lemma psi_not_cop (q : ℕ) (H : Subgroup (ZMod q)ˣ) (n : ℕ) (hn : ¬ n.Coprime q) :
    ¬ (∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n) := by
  rintro ⟨h, -, he⟩
  apply hn
  rw [← ZMod.isUnit_iff_coprime, ← he]
  exact h.isUnit

lemma psi_mul (q : ℕ) (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (m n : ℕ) :
    ψ (m * n) = ψ m * ψ n := by
  by_cases hm : m.Coprime q
  · by_cases hn : n.Coprime q
    · have hmn : (m * n).Coprime q := Nat.Coprime.mul_left hm hn
      have hu : ZMod.unitOfCoprime (m * n) hmn = ZMod.unitOfCoprime m hm * ZMod.unitOfCoprime n hn :=
        Units.ext (by simp)
      rw [hψ, hψ m, hψ n, psi_mem q H _ hmn, psi_mem q H _ hm, psi_mem q H _ hn, hu,
        Subgroup.mul_mem_iff_of_index_two hH]
      simp only [if_pos hm, if_pos hn, if_pos hmn]
      by_cases h1 : ZMod.unitOfCoprime m hm ∈ H <;> by_cases h2 : ZMod.unitOfCoprime n hn ∈ H <;>
        simp [h1, h2]
    · have hmn : ¬ (m * n).Coprime q := fun h => hn (Nat.Coprime.coprime_mul_left h)
      rw [hψ, hψ n, if_neg (psi_not_cop q H _ hmn), if_neg hmn, if_neg (psi_not_cop q H _ hn),
        if_neg hn, mul_zero]
  · have hmn : ¬ (m * n).Coprime q := fun h => hm (Nat.Coprime.coprime_mul_right h)
    rw [hψ, hψ m, if_neg (psi_not_cop q H _ hmn), if_neg hmn, if_neg (psi_not_cop q H _ hm),
      if_neg hm, zero_mul]

lemma range_shift (ψ : ℕ → ℝ) (q : ℕ) (hq : 0 < q) (hper : ∀ m n, m ≡ n [MOD q] → ψ m = ψ n) :
    ∀ N, ∑ k ∈ range q, ψ (N + k) = ∑ k ∈ range q, ψ k := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [← ih, sum_range_succ, sum_range_succ' (fun k => ψ (N + k))]
    congr 1
    · apply sum_congr rfl; intro k _; congr 1; ring
    · apply hper
      have : N + 1 + q' = N + 0 + (q' + 1) := by ring
      rw [this]; exact Nat.add_modEq_right

lemma range_zero (q : ℕ) (hq : 0 < q) (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) :
    ∑ k ∈ range q, psiH q H k = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  set f : ZMod q → ℝ := fun u =>
    if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = u then 1 else if IsUnit u then -1 else 0 with hf
  have e1 : ∑ k ∈ range q, psiH q H k = ∑ u : ZMod q, f u := by
    refine Finset.sum_nbij (fun k : ℕ => (k : ZMod q)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a ha b hb h
      simp only [coe_range, Set.mem_Iio] at ha hb
      have := congrArg ZMod.val h
      simp only at this
      rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this
    · intro u _
      exact ⟨u.val, by simp [ZMod.val_lt], ZMod.natCast_zmod_val u⟩
    · intro k _
      simp only [psiH, hf, ZMod.isUnit_iff_coprime]
      split_ifs <;> simp_all
  obtain ⟨g, hg⟩ : ∃ g : (ZMod q)ˣ, g ∉ H := by
    by_contra hcon
    push Not at hcon
    have : H = ⊤ := eq_top_iff.2 (fun x _ => hcon x)
    rw [this, Subgroup.index_top] at hH
    omega
  have hval : ∀ w : (ZMod q)ˣ, f (w : ZMod q) = if w ∈ H then 1 else -1 := by
    intro w
    have : (∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = (w : ZMod q)) ↔ w ∈ H :=
      ⟨fun ⟨h, hH, he⟩ => (Units.ext he) ▸ hH, fun h => ⟨w, h, rfl⟩⟩
    simp only [hf, this, w.isUnit, if_true]
  have key : ∀ u : ZMod q, f ((g : ZMod q) * u) = - f u := by
    intro u
    by_cases hu : IsUnit u
    · obtain ⟨w, rfl⟩ := hu
      rw [← Units.val_mul, hval, hval, Subgroup.mul_mem_iff_of_index_two hH]
      by_cases hw : w ∈ H <;> simp [hw, hg]
    · have hgu : ¬ IsUnit ((g : ZMod q) * u) := fun h => hu (isUnit_of_mul_isUnit_right h)
      have z : ∀ x : ZMod q, ¬ IsUnit x → f x = 0 := by
        intro x hx
        simp only [hf]
        rw [if_neg, if_neg hx]
        rintro ⟨h, _, he⟩; exact hx (he ▸ h.isUnit)
      rw [z _ hgu, z _ hu, neg_zero]
  have e2 : ∑ u : ZMod q, f u = - ∑ u : ZMod q, f u := by
    rw [← sum_neg_distrib]
    have := Equiv.sum_comp (Units.mulLeft g) f
    rw [← this]
    apply sum_congr rfl; intro u _
    exact key u
  rw [e1]; linarith

lemma goodH (q : ℕ) (hq : 1 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) :
    Good (psiH q H) q := by
  have hper : ∀ m n, m ≡ n [MOD q] → psiH q H m = psiH q H n := by
    intro m n h
    have hc : ((m : ZMod q)) = (n : ZMod q) := (ZMod.natCast_eq_natCast_iff m n q).2 h
    have hcop : m.Coprime q ↔ n.Coprime q := by unfold Nat.Coprime; rw [h.gcd_eq]
    unfold psiH; simp only [hc, hcop]
  have hb : ∀ n, |psiH q H n| ≤ 1 := by
    intro n; unfold psiH; split_ifs <;> simp
  have hB : ∀ N, |∑ k ∈ range N, psiH q H k| ≤ q := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    by_cases hN : N < q
    · calc _ ≤ ∑ k ∈ range N, |psiH q H k| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range N, (1 : ℝ) := sum_le_sum (fun k _ => hb k)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have e : N = (N - q) + q := by omega
      rw [e, sum_range_add, range_shift _ q (by omega) hper, range_zero q (by omega) H hH, add_zero]
      exact ih _ (by omega)
  refine ⟨by omega, psi_mul q H hH _ (fun n => rfl), hper, ?_, ?_, ?_⟩
  · intro n hn; unfold psiH; rw [if_neg (psi_not_cop q H n hn), if_neg hn]
  · intro n hn; unfold psiH; split_ifs <;> simp_all
  · intro N
    have e : ∑ k ∈ Icc 1 N, psiH q H k = ∑ k ∈ range (N + 1), psiH q H k - psiH q H 0 := by
      rw [sum_range_succ']
      have : Icc 1 N = Ico 1 (N + 1) := by ext x; simp
      rw [this, sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      have : ∀ k, psiH q H (1 + k) = psiH q H (k + 1) := fun k => by rw [add_comm]
      simp only [this]; ring
    rw [e]
    have h1 := hB (N + 1)
    have h2 := hb 0
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    calc _ ≤ |∑ k ∈ range (N + 1), psiH q H k| + |psiH q H 0| := abs_sub _ _
      _ ≤ 2 * q := by linarith

lemma tau_sqfree (d : ℕ) (hd : Squarefree d) : (d.divisors.card : ℝ) = 2 ^ d.primeFactors.card := by
  rw [Nat.card_divisors hd.ne_zero]
  have : ∀ p ∈ d.primeFactors, d.factorization p + 1 = 2 := by
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
  rw [prod_congr rfl this, prod_const]; push_cast; ring

end

theorem lod :
  ∃ C : ℝ, ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 → ∀ L : ℝ,
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ) else if n.Coprime q then -1 else 0) / n)
      Filter.atTop (nhds L) → ∀ x : ℝ, (q : ℝ) ≤ x → ∀ a d : ℕ, a.Coprime q →
      Squarefree d → d.Coprime q → (d : ℝ) ≤ x →
      |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n ∧ n ≡ a [MOD q]),
          ∑ e ∈ n.divisors, (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = e then (1 : ℝ)
            else if e.Coprime q then -1 else 0)) -
        (1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = a then (1 : ℝ) else -1)) *
          (∏ p ∈ d.primeFactors,
            ((1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1)) / p -
              (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1) / (p : ℝ) ^ 2)) *
          L * x / q| ≤
        C * (d.divisors.card : ℝ) ^ 2 * Real.sqrt (x / d) := by
  refine ⟨16, 1, ?_⟩
  intro q hq H hH L hL x hx a d ha hd hdq _
  have G := goodH q hq H hH
  have hL' : Filter.Tendsto (S (psiH q H)) Filter.atTop (nhds L) := hL
  have htail := tail (psiH q H) (2 * q) L G.abound hL'
  have hX : 0 ≤ x := le_trans (Nat.cast_nonneg q) hx
  have hm := main_ind G L htail d hd hdq x hX a ha
  have e1 : (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n ∧ n ≡ a [MOD q]),
          ∑ e ∈ n.divisors, (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = e then (1 : ℝ)
            else if e.Coprime q then -1 else 0)) = P (psiH q H) q d ⌊x⌋₊ a :=
    conv (psiH q H) q d ⌊x⌋₊ a
  have e2 : (1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = a then (1 : ℝ) else -1)) =
      1 + psiH q H a := by
    unfold psiH; rw [if_pos ha]
  have e3 : (∏ p ∈ d.primeFactors,
            ((1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1)) / p -
              (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1) / (p : ℝ) ^ 2)) =
      hD (psiH q H) d := by
    unfold hD
    apply prod_congr rfl
    intro p hp
    have hpq : p.Coprime q := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hdq
    unfold psiH; rw [if_pos hpq]
  rw [e1, e2, e3]
  calc _ ≤ 16 * 3 ^ d.primeFactors.card * Real.sqrt (x / d) := hm
    _ ≤ 16 * (d.divisors.card : ℝ) ^ 2 * Real.sqrt (x / d) := by
      rw [tau_sqfree d hd, ← pow_mul, mul_comm d.primeFactors.card 2, pow_mul]
      gcongr
      norm_num

end LoD
end

section
open scoped Classical
open Finset

namespace Sieve2


section SelbergPart
open Real Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem selberg_pairs (s : BoundingSieve) {Z : ℕ} (hZ : 1 ≤ Z) :
    s.siftedSum ≤
      s.totalMass / (∑ l ∈ (divisors s.prodPrimes).filter (· ≤ Z), s.selbergTerms l) +
      ∑ d1 ∈ (divisors s.prodPrimes).filter (· ≤ Z), ∑ d2 ∈ (divisors s.prodPrimes).filter (· ≤ Z),
        |s.rem (d1.lcm d2)| := by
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
  have herr : s.errSum (lambdaSquared w) ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)| := by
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
      _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)| := by
          refine sum_le_sum fun d1 hd1 => sum_le_sum fun d2 hd2 => ?_
          have h1 : |w d1| * |w d2| ≤ 1 := by
            calc |w d1| * |w d2| ≤ 1 * 1 := mul_le_mul (hw_abs d1) (hw_abs d2) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |w d1| * |w d2| * |s.rem (d1.lcm d2)|
              ≤ 1 * |s.rem (d1.lcm d2)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = |s.rem (d1.lcm d2)| := one_mul _
  have hsift := s.siftedSum_le_mainSum_errSum_of_upperMoebius (lambdaSquared w) (upperMoebius_lambdaSquared w hw1)
  rw [hmain, mul_one_div] at hsift
  linarith
end SelbergPart


theorem omega_eq_card (n : ℕ) : ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

theorem pairs_le (s : BoundingSieve) (Z : ℕ) :
    ∑ d1 ∈ (Nat.divisors s.prodPrimes).filter (· ≤ Z), ∑ d2 ∈ (Nat.divisors s.prodPrimes).filter (· ≤ Z),
        |s.rem (d1.lcm d2)| ≤
      ∑ d ∈ (Nat.divisors s.prodPrimes).filter (· ≤ Z * Z), (3:ℝ) ^ d.primeFactors.card * |s.rem d| := by
  set D := (Nat.divisors s.prodPrimes).filter (· ≤ Z)
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_squarefree.ne_zero
  have hprod : ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)| = ∑ x ∈ D ×ˢ D, |s.rem (x.1.lcm x.2)| := by
    rw [Finset.sum_product]
  rw [hprod]
  have hmaps : ∀ x ∈ D ×ˢ D, (fun x : ℕ × ℕ => x.1.lcm x.2) x ∈
      (Nat.divisors s.prodPrimes).filter (· ≤ Z * Z) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨h1d, h1z⟩ := mem_filter.mp h1
    obtain ⟨h2d, h2z⟩ := mem_filter.mp h2
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors h1d)
      (Nat.dvd_of_mem_divisors h2d), hP0⟩, ?_⟩
    calc x.1.lcm x.2 ≤ x.1 * x.2 := by
          rw [← Nat.gcd_mul_lcm x.1 x.2]
          have hpos : 0 < x.1.gcd x.2 := Nat.gcd_pos_of_pos_left _
            (Nat.pos_of_mem_divisors h1d)
          nlinarith [Nat.zero_le (x.1.lcm x.2)]
      _ ≤ Z * Z := Nat.mul_le_mul h1z h2z
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun d hd => ?_
  have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have hsq : Squarefree d := s.prodPrimes_squarefree.squarefree_of_dvd hdP
  have heq : ∑ x ∈ (D ×ˢ D).filter (fun x => x.1.lcm x.2 = d), |s.rem (x.1.lcm x.2)| =
      ((D ×ˢ D).filter (fun x => x.1.lcm x.2 = d)).card * |s.rem d| := by
    rw [Finset.sum_congr rfl (g := fun _ => |s.rem d|), sum_const, nsmul_eq_mul]
    intro x hx; rw [(mem_filter.mp hx).2]
  rw [heq]
  gcongr
  have hc := Nat.card_pair_lcm_eq hsq
  rw [omega_eq_card] at hc
  have : ((D ×ˢ D).filter (fun x => x.1.lcm x.2 = d)).card ≤ 3 ^ d.primeFactors.card := by
    rw [← hc]
    apply card_le_card
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hx2⟩
    · exact Nat.mem_divisors.mpr ⟨hx2 ▸ Nat.dvd_lcm_left _ _, hsq.ne_zero⟩
    · exact Nat.mem_divisors.mpr ⟨hx2 ▸ Nat.dvd_lcm_right _ _, hsq.ne_zero⟩
  exact_mod_cast this

theorem prod_squarefree (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) : Squarefree (∏ q ∈ Q, q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    show IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hQ p hp) (hQ q hq)).mpr hpq
  · intro q hq; exact (hQ q hq).squarefree

theorem mem_of_prime_dvd_prod {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ q ∈ Q, q) : p ∈ Q := by
  have hne : ∏ q ∈ Q, q ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hQ q hq).ne_zero
  rw [← Nat.primeFactors_prod hQ]
  exact (Nat.mem_primeFactors_of_ne_zero hne).mpr ⟨hp, h⟩

/-- The sieve setup used throughout. -/
noncomputable def mkSieve (N : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (X : ℝ) (h : ℕ → ℝ)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 0 < h q ∧ h q < 1) : BoundingSieve where
  support := Icc 1 N
  prodPrimes := ∏ q ∈ Q, q
  prodPrimes_squarefree := prod_squarefree Q (fun q hq => (hQ q hq).1)
  weights := a
  weights_nonneg := ha
  totalMass := X
  nu := ArithmeticFunction.prodPrimeFactors h
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors h
  nu_pos_of_prime := fun p hp hdvd => by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    exact (hQ p (mem_of_prime_dvd_prod (fun q hq => (hQ q hq).1) hp hdvd)).2.1
  nu_lt_one_of_prime := fun p hp hdvd => by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    exact (hQ p (mem_of_prime_dvd_prod (fun q hq => (hQ q hq).1) hp hdvd)).2.2

/-- `n ↦ n ^ ε` as an arithmetic function. -/
noncomputable def rpowAF (ε : ℝ) (hε : ε ≠ 0) : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) ^ ε, by simp [Real.zero_rpow hε]⟩

theorem rpowAF_apply (ε : ℝ) (hε : ε ≠ 0) (n : ℕ) : rpowAF ε hε n = (n : ℝ) ^ ε := rfl

theorem rpowAF_mult (ε : ℝ) (hε : ε ≠ 0) : (rpowAF ε hε).IsMultiplicative := by
  refine ⟨by simp [rpowAF_apply], fun {m n} _ => ?_⟩
  simp only [rpowAF_apply, Nat.cast_mul]
  exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem selbergTerms_prime (s : BoundingSieve) {q : ℕ} (hq : q.Prime) :
    s.selbergTerms q = s.nu q * (1 - s.nu q)⁻¹ := by
  rw [BoundingSieve.selbergTerms_apply, hq.primeFactors, prod_singleton]

/-- Rankin's trick for the Selberg main term. -/
theorem rankin_G (s : BoundingSieve) (Z : ℕ) (Y ε : ℝ) (hY : 0 < Y) (hYZ : Y ≤ Z + 1)
    (hε : 0 < ε) :
    1 - Y ^ (-ε) * ∏ q ∈ s.prodPrimes.primeFactors, (1 + s.nu q * ((q : ℝ) ^ ε - 1)) ≤
      (∏ q ∈ s.prodPrimes.primeFactors, (1 - s.nu q)) *
        ∑ l ∈ (Nat.divisors s.prodPrimes).filter (· ≤ Z), s.selbergTerms l := by
  set P := s.prodPrimes with hPdef
  have hsq : Squarefree P := s.prodPrimes_squarefree
  have hP0 : P ≠ 0 := hsq.ne_zero
  set Qf := P.primeFactors
  have hQprime : ∀ q ∈ Qf, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hQdvd : ∀ q ∈ Qf, q ∣ P := fun q hq => Nat.dvd_of_mem_primeFactors hq
  have hnu_lt : ∀ q ∈ Qf, s.nu q < 1 := fun q hq => s.nu_lt_one_of_prime q (hQprime q hq) (hQdvd q hq)
  have hnu_pos : ∀ q ∈ Qf, 0 < s.nu q := fun q hq => s.nu_pos_of_prime q (hQprime q hq) (hQdvd q hq)
  have hg_nn : ∀ l ∈ Nat.divisors P, 0 ≤ s.selbergTerms l := fun l hl =>
    (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).le
  -- total sum
  have htot : ∑ l ∈ Nat.divisors P, s.selbergTerms l = ∏ q ∈ Qf, (1 + s.selbergTerms q) :=
    (s.selbergTerms_isMultiplicative.prodPrimeFactors_one_add_of_squarefree hsq).symm
  have hmult2 := s.selbergTerms_isMultiplicative.pmul (rpowAF_mult ε hε.ne')
  have htot2 : ∑ l ∈ Nat.divisors P, s.selbergTerms l * (l : ℝ) ^ ε =
      ∏ q ∈ Qf, (1 + s.selbergTerms q * (q : ℝ) ^ ε) := by
    have := (hmult2.prodPrimeFactors_one_add_of_squarefree hsq).symm
    simpa [ArithmeticFunction.pmul_apply, rpowAF_apply] using this
  -- tail bound
  have htail : ∑ l ∈ (Nat.divisors P).filter (fun l => ¬ l ≤ Z), s.selbergTerms l ≤
      Y ^ (-ε) * ∑ l ∈ Nat.divisors P, s.selbergTerms l * (l : ℝ) ^ ε := by
    rw [Finset.mul_sum]
    calc ∑ l ∈ (Nat.divisors P).filter (fun l => ¬ l ≤ Z), s.selbergTerms l
        ≤ ∑ l ∈ (Nat.divisors P).filter (fun l => ¬ l ≤ Z), Y ^ (-ε) * (s.selbergTerms l * (l : ℝ) ^ ε) := by
          refine sum_le_sum fun l hl => ?_
          obtain ⟨hl1, hl2⟩ := mem_filter.mp hl
          have hlY : Y ≤ l := by
            have : (Z : ℝ) + 1 ≤ l := by exact_mod_cast (show Z + 1 ≤ l by omega)
            linarith
          have h1 : 1 ≤ Y ^ (-ε) * (l : ℝ) ^ ε := by
            rw [Real.rpow_neg hY.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hY ε)]
            exact Real.rpow_le_rpow hY.le hlY hε.le
          have := hg_nn l hl1
          nlinarith
      _ ≤ ∑ l ∈ Nat.divisors P, Y ^ (-ε) * (s.selbergTerms l * (l : ℝ) ^ ε) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l hl _ => ?_
          have := hg_nn l hl
          positivity
  have hsplit := Finset.sum_filter_add_sum_filter_not (Nat.divisors P) (· ≤ Z) (s.selbergTerms)
  -- products
  have hV1 : (∏ q ∈ Qf, (1 - s.nu q)) * ∏ q ∈ Qf, (1 + s.selbergTerms q) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun q hq => ?_
    rw [selbergTerms_prime s (hQprime q hq)]
    have : 1 - s.nu q ≠ 0 := by linarith [hnu_lt q hq]
    field_simp
    ring
  have hV2 : (∏ q ∈ Qf, (1 - s.nu q)) * ∏ q ∈ Qf, (1 + s.selbergTerms q * (q : ℝ) ^ ε) =
      ∏ q ∈ Qf, (1 + s.nu q * ((q : ℝ) ^ ε - 1)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun q hq => ?_
    rw [selbergTerms_prime s (hQprime q hq)]
    have : 1 - s.nu q ≠ 0 := by linarith [hnu_lt q hq]
    field_simp
    ring
  have hVnn : 0 ≤ ∏ q ∈ Qf, (1 - s.nu q) := prod_nonneg fun q hq => by linarith [hnu_lt q hq]
  have key : ∑ l ∈ (Nat.divisors P).filter (· ≤ Z), s.selbergTerms l ≥
      ∏ q ∈ Qf, (1 + s.selbergTerms q) - Y ^ (-ε) * ∏ q ∈ Qf, (1 + s.selbergTerms q * (q : ℝ) ^ ε) := by
    rw [← htot, ← htot2]; linarith
  calc 1 - Y ^ (-ε) * ∏ q ∈ Qf, (1 + s.nu q * ((q : ℝ) ^ ε - 1))
      = (∏ q ∈ Qf, (1 - s.nu q)) * (∏ q ∈ Qf, (1 + s.selbergTerms q) -
          Y ^ (-ε) * ∏ q ∈ Qf, (1 + s.selbergTerms q * (q : ℝ) ^ ε)) := by
        rw [mul_sub, hV1, ← hV2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hVnn

/-- Selberg + Rankin upper bound. -/
theorem upper_sieve (s : BoundingSieve) (Y ε : ℝ) (hY : 1 ≤ Y) (hε : 0 < ε)
    (hX : 0 ≤ s.totalMass)
    (hη : Y ^ (-ε) * ∏ q ∈ s.prodPrimes.primeFactors, (1 + s.nu q * ((q : ℝ) ^ ε - 1)) < 1) :
    s.siftedSum ≤ s.totalMass * (∏ q ∈ s.prodPrimes.primeFactors, (1 - s.nu q)) /
        (1 - Y ^ (-ε) * ∏ q ∈ s.prodPrimes.primeFactors, (1 + s.nu q * ((q : ℝ) ^ ε - 1))) +
      ∑ d ∈ (Nat.divisors s.prodPrimes).filter (· ≤ ⌊Y⌋₊ * ⌊Y⌋₊),
        (3:ℝ) ^ d.primeFactors.card * |s.rem d| := by
  set Z := ⌊Y⌋₊
  have hZ : 1 ≤ Z := Nat.le_floor (by exact_mod_cast hY)
  have hYZ : Y ≤ Z + 1 := (Nat.lt_floor_add_one Y).le
  have h1 := selberg_pairs s hZ
  have h2 := pairs_le s Z
  have h3 := rankin_G s Z Y ε (by linarith) hYZ hε
  set η := Y ^ (-ε) * ∏ q ∈ s.prodPrimes.primeFactors, (1 + s.nu q * ((q : ℝ) ^ ε - 1))
  set V := ∏ q ∈ s.prodPrimes.primeFactors, (1 - s.nu q)
  set G := ∑ l ∈ (Nat.divisors s.prodPrimes).filter (· ≤ Z), s.selbergTerms l
  have hVpos : 0 < V := prod_pos fun q hq => by
    have := s.nu_lt_one_of_prime q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    linarith
  have hGpos : 0 < G := by
    by_contra hneg; replace hneg := not_lt.mp hneg
    have : V * G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hVpos.le hneg
    linarith
  have hmain : s.totalMass / G ≤ s.totalMass * V / (1 - η) := by
    rw [div_le_div_iff₀ hGpos (by linarith)]
    have := mul_le_mul_of_nonneg_left h3 hX
    nlinarith
  linarith

theorem upper_concrete (N : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (X : ℝ) (hX : 0 ≤ X)
    (h : ℕ → ℝ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 0 < h q ∧ h q < 1) (Y ε : ℝ)
    (hY : 1 ≤ Y) (hε : 0 < ε)
    (hη : Y ^ (-ε) * ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) < 1) :
    ∑ n ∈ (Icc 1 N).filter (fun n => ∀ q ∈ Q, ¬ q ∣ n), a n ≤
      X * (∏ q ∈ Q, (1 - h q)) / (1 - Y ^ (-ε) * ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1))) +
      ∑ d ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (· ≤ ⌊Y⌋₊ * ⌊Y⌋₊),
        (3 : ℝ) ^ d.primeFactors.card *
          |(∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) - X * ∏ p ∈ d.primeFactors, h p| := by
  set s := mkSieve N a ha X h Q hQ with hs
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have hPF : s.prodPrimes.primeFactors = Q := Nat.primeFactors_prod hQp
  have hnu : ∀ d, d ≠ 0 → s.nu d = ∏ p ∈ d.primeFactors, h p := fun d hd =>
    ArithmeticFunction.prodPrimeFactors_apply hd
  have hnuQ : ∀ q ∈ Q, s.nu q = h q := fun q hq => by
    rw [hnu q (hQp q hq).ne_zero, (hQp q hq).primeFactors, prod_singleton]
  have hprod1 : ∏ q ∈ s.prodPrimes.primeFactors, (1 + s.nu q * ((q : ℝ) ^ ε - 1)) =
      ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) := by
    rw [hPF]; exact prod_congr rfl fun q hq => by rw [hnuQ q hq]
  have hprod2 : ∏ q ∈ s.prodPrimes.primeFactors, (1 - s.nu q) = ∏ q ∈ Q, (1 - h q) := by
    rw [hPF]; exact prod_congr rfl fun q hq => by rw [hnuQ q hq]
  have hmain := upper_sieve s Y ε hY hε hX (by rw [hprod1]; exact hη)
  rw [hprod1, hprod2] at hmain
  have hsift : s.siftedSum = ∑ n ∈ (Icc 1 N).filter (fun n => ∀ q ∈ Q, ¬ q ∣ n), a n := by
    rw [BoundingSieve.siftedSum, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    have : Nat.Coprime s.prodPrimes n ↔ ∀ q ∈ Q, ¬ q ∣ n := by
      show Nat.Coprime (∏ q ∈ Q, q) n ↔ _
      rw [Nat.coprime_prod_left_iff]
      exact forall₂_congr fun q hq => (hQp q hq).coprime_iff_not_dvd
    simp only [this]; rfl
  rw [hsift] at hmain
  refine hmain.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
  rw [BoundingSieve.rem, BoundingSieve.multSum, hnu d hd0, ← sum_filter]
  congr 3
  rw [mul_comm]; rfl

/-- first moment `∑_{p<x} h(p) log p` -/
noncomputable def M1 (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ q ∈ (range ⌈x⌉₊).filter Nat.Prime, h q * Real.log q

/-- second moment `∑_{p<x} h(p) log² p` -/
noncomputable def M2 (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ q ∈ (range ⌈x⌉₊).filter Nat.Prime, h q * Real.log q ^ 2

theorem exp_le_quad1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp t ≤ 1 + t + 3 / 4 * t ^ 2 := by
  have := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith

theorem exp_le_quad2 {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : Real.exp t ≤ 1 + t + 23 / 20 * t ^ 2 := by
  have h := exp_le_quad1 (t := t / 2) (by linarith) (by linarith)
  have he : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (t / 2)
  rw [he]
  have hB : 0 ≤ 1 + t / 2 + 3 / 4 * (t / 2) ^ 2 := by positivity
  calc Real.exp (t / 2) * Real.exp (t / 2) ≤ (1 + t / 2 + 3 / 4 * (t / 2) ^ 2) * (1 + t / 2 + 3 / 4 * (t / 2) ^ 2) :=
        mul_le_mul h h hpos.le hB
    _ ≤ 1 + t + 23 / 20 * t ^ 2 := by nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

theorem prod_bound (Q : Finset ℕ) (h : ℕ → ℝ) (x ε c κ : ℝ)
    (hQ : Q ⊆ (range ⌈x⌉₊).filter Nat.Prime) (hh : ∀ p, p.Prime → 0 ≤ h p) (hε : 0 < ε)
    (hc : ε * Real.log x ≤ c) (hκ : 0 ≤ κ)
    (hexp : ∀ t, 0 ≤ t → t ≤ c → Real.exp t ≤ 1 + t + κ * t ^ 2) :
    ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) ≤ Real.exp (ε * M1 h x + κ * ε ^ 2 * M2 h x) := by
  have hterm : ∀ q ∈ (range ⌈x⌉₊).filter Nat.Prime,
      0 ≤ h q * (ε * Real.log q + κ * (ε * Real.log q) ^ 2) ∧
      (q : ℝ) ^ ε - 1 ≤ ε * Real.log q + κ * (ε * Real.log q) ^ 2 ∧ 0 ≤ (q : ℝ) ^ ε - 1 := by
    intro q hq
    obtain ⟨hqr, hqp⟩ := mem_filter.mp hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
    have hlog0 : 0 ≤ Real.log q := Real.log_nonneg hq1
    have hqx : (q : ℝ) < x := Nat.lt_ceil.mp (mem_range.mp hqr)
    have hlogx : Real.log q ≤ Real.log x := Real.log_le_log (by linarith) hqx.le
    have ht0 : 0 ≤ ε * Real.log q := mul_nonneg hε.le hlog0
    have htc : ε * Real.log q ≤ c := (mul_le_mul_of_nonneg_left hlogx hε.le).trans hc
    refine ⟨mul_nonneg (hh q hqp) (by positivity), ?_, ?_⟩
    · rw [Real.rpow_def_of_pos (by linarith), mul_comm]
      have := hexp _ ht0 htc
      linarith
    · have := Real.one_le_rpow hq1 hε.le
      linarith
  calc ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1))
      ≤ ∏ q ∈ Q, Real.exp (h q * (ε * Real.log q + κ * (ε * Real.log q) ^ 2)) := by
        refine prod_le_prod (fun q hq => ?_) (fun q hq => ?_)
        · have := hterm q (hQ hq)
          have := hh q (mem_filter.mp (hQ hq)).2
          nlinarith
        · have ht := hterm q (hQ hq)
          have := hh q (mem_filter.mp (hQ hq)).2
          calc 1 + h q * ((q : ℝ) ^ ε - 1) ≤ 1 + h q * (ε * Real.log q + κ * (ε * Real.log q) ^ 2) := by
                nlinarith
            _ ≤ _ := by linarith [Real.add_one_le_exp (h q * (ε * Real.log q + κ * (ε * Real.log q) ^ 2))]
    _ = Real.exp (∑ q ∈ Q, h q * (ε * Real.log q + κ * (ε * Real.log q) ^ 2)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ q ∈ (range ⌈x⌉₊).filter Nat.Prime, h q * (ε * Real.log q + κ * (ε * Real.log q) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        exact sum_le_sum_of_subset_of_nonneg hQ fun q hq _ => (hterm q hq).1
    _ = Real.exp (ε * M1 h x + κ * ε ^ 2 * M2 h x) := by
        congr 1
        rw [M1, M2, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun q _ => by ring

theorem abel_step (f : ℝ → ℝ) (hf : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b) (u : ℕ → ℝ)
    (hu : ∀ k, u (k + 1) ≤ u k) (hu0 : ∀ k, 0 ≤ u k) (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ u 0)
    (J : ℕ) :
    f v ≤ f (u J) + ∑ k ∈ range J, (f (u k) - f (u (k + 1))) * (if u (k + 1) < v then 1 else 0) := by
  induction J with
  | zero => simpa using hf v (u 0) hv0 hv
  | succ J ih =>
    rw [sum_range_succ]
    by_cases hJ : u (J + 1) < v
    · rw [if_pos hJ]; linarith
    · rw [if_neg hJ]
      replace hJ := not_lt.mp hJ
      have hnn : ∀ k ∈ range J, 0 ≤ (f (u k) - f (u (k + 1))) * (if u (k + 1) < v then 1 else 0) := by
        intro k _
        have := hf _ _ (hu0 (k + 1)) (hu k)
        split_ifs <;> nlinarith
      have := sum_nonneg hnn
      have := hf v (u (J + 1)) hv0 hJ
      linarith

theorem sum_kgeom (r : ℝ) (J : ℕ) :
    (∑ k ∈ range J, ((k : ℝ) + 1) * r ^ k) * (1 - r) ^ 2 = 1 - (J + 1) * r ^ J + J * r ^ (J + 1) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring

theorem sum_kgeom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (J : ℕ) :
    ∑ k ∈ range J, ((k : ℝ) + 1) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have hid := sum_kgeom r J
  have hpos : 0 < (1 - r) ^ 2 := by have : 0 < 1 - r := by linarith
                                    positivity
  rw [le_div_iff₀ hpos, hid]
  have hrJ : 0 ≤ r ^ J := pow_nonneg h0 J
  have : (J : ℝ) * r ^ (J + 1) ≤ (J + 1) * r ^ J := by
    rw [pow_succ]
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h2 : (J : ℝ) * r ^ J * r ≤ J * r ^ J := mul_le_of_le_one_right (mul_nonneg hJ hrJ) h1.le
    have h3 : (J : ℝ) * (r ^ J * r) = J * r ^ J * r := by ring
    rw [h3]; linarith
  linarith

theorem sum_geom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (J : ℕ) :
    ∑ k ∈ range J, r ^ k ≤ 1 / (1 - r) := by
  have hid : (∑ k ∈ range J, r ^ k) * (1 - r) = 1 - r ^ J := by
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, add_mul, ih]; ring
  rw [le_div_iff₀ (by linarith), hid]
  linarith [pow_nonneg h0 J]

/-- The dimension hypothesis in additive form. -/
def HS (h : ℕ → ℝ) (K z : ℝ) : Prop :=
  ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
    ∑ q ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), h q ≤
      2 * Real.log (Real.log y / Real.log w) + K / Real.log w

theorem moment_generic (h : ℕ → ℝ) (K z x : ℝ) (hh : ∀ p, p.Prime → 0 ≤ h p) (hS : HS h K z)
    (hx2 : 2 ≤ x) (hxz : x ≤ z) (f : ℝ → ℝ) (hf : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b)
    (u : ℕ → ℝ) (hu : ∀ k, u (k + 1) ≤ u k) (hu0 : ∀ k, 0 ≤ u k) (hu00 : u 0 = Real.log x) (J : ℕ)
    (huJ : Real.log 2 ≤ u J) (_hfJ0 : 0 ≤ f (u J)) (hfJ1 : f (u J) ≤ 1) :
    ∑ q ∈ (range ⌈x⌉₊).filter Nat.Prime, h q * f (Real.log q) ≤
      (2 * Real.log (Real.log x / Real.log 2) + K / Real.log 2) +
      ∑ k ∈ range J, (f (u k) - f (u (k + 1))) *
        (2 * Real.log (Real.log x / u (k + 1)) + K / u (k + 1)) := by
  have hanti : Antitone u := antitone_nat_of_succ_le hu
  set Pr := (range ⌈x⌉₊).filter Nat.Prime with hPr
  have hqprop : ∀ q ∈ Pr, 0 ≤ Real.log q ∧ Real.log q ≤ u 0 := by
    intro q hq
    obtain ⟨hqr, hqp⟩ := mem_filter.mp hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
    have hqx : (q : ℝ) < x := Nat.lt_ceil.mp (mem_range.mp hqr)
    exact ⟨Real.log_nonneg hq1, hu00 ▸ Real.log_le_log (by linarith) hqx.le⟩
  set I : ℕ → ℕ → ℝ := fun k q => if u (k + 1) < Real.log q then 1 else 0 with hI
  set Δ : ℕ → ℝ := fun k => f (u k) - f (u (k + 1)) with hΔ
  have hΔnn : ∀ k, 0 ≤ Δ k := fun k => by
    simp only [hΔ]; linarith [hf _ _ (hu0 (k + 1)) (hu k)]
  have hsumh : ∑ q ∈ Pr, h q ≤ 2 * Real.log (Real.log x / Real.log 2) + K / Real.log 2 := by
    have := hS 2 x le_rfl hx2 hxz
    have hfe : (range ⌈x⌉₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) ≤ p) = Pr := by
      rw [hPr]; refine filter_congr fun q _ => ?_
      constructor
      · exact fun h => h.1
      · intro hq; exact ⟨hq, by exact_mod_cast hq.two_le⟩
    rw [hfe] at this; exact this
  have hsumh0 : 0 ≤ ∑ q ∈ Pr, h q := sum_nonneg fun q hq => hh q (mem_filter.mp hq).2
  have hBk : ∀ k ∈ range J, ∑ q ∈ Pr, h q * I k q ≤
      2 * Real.log (Real.log x / u (k + 1)) + K / u (k + 1) := by
    intro k hk
    have hkJ : k + 1 ≤ J := mem_range.mp hk
    have hu1 : Real.log 2 ≤ u (k + 1) := huJ.trans (hanti hkJ)
    have hw2 : (2 : ℝ) ≤ Real.exp (u (k + 1)) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.mpr hu1
    have hwx : Real.exp (u (k + 1)) ≤ x := by
      calc Real.exp (u (k + 1)) ≤ Real.exp (u 0) := Real.exp_le_exp.mpr (hanti (Nat.zero_le _))
        _ = x := by rw [hu00, Real.exp_log (by linarith)]
    have := hS (Real.exp (u (k + 1))) x hw2 hwx hxz
    rw [Real.log_exp] at this
    refine le_trans ?_ this
    simp only [hI, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ => hh q (mem_filter.mp hq).2.1
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    obtain ⟨hqr, hqp⟩ := mem_filter.mp hq1
    refine mem_filter.mpr ⟨hqr, hqp, ?_⟩
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    calc Real.exp (u (k + 1)) ≤ Real.exp (Real.log q) := Real.exp_le_exp.mpr hq2.le
      _ = q := Real.exp_log hqpos
  calc ∑ q ∈ Pr, h q * f (Real.log q)
      ≤ ∑ q ∈ Pr, (f (u J) * h q + ∑ k ∈ range J, Δ k * (h q * I k q)) := by
        refine sum_le_sum fun q hq => ?_
        have hab := abel_step f hf u hu hu0 (Real.log q) (hqprop q hq).1 (hqprop q hq).2 J
        have hhq := hh q (mem_filter.mp hq).2
        calc h q * f (Real.log q) ≤ h q * (f (u J) + ∑ k ∈ range J, Δ k * I k q) :=
              mul_le_mul_of_nonneg_left hab hhq
          _ = _ := by
              rw [mul_add, mul_sum]; congr 1
              · ring
              · exact sum_congr rfl fun k _ => by ring
    _ = f (u J) * ∑ q ∈ Pr, h q + ∑ k ∈ range J, Δ k * ∑ q ∈ Pr, h q * I k q := by
        rw [sum_add_distrib, ← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun k _ => by rw [mul_sum]
    _ ≤ _ := by
        apply add_le_add
        · nlinarith
        · exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hBk k hk) (hΔnn k)

theorem exists_J (L : ℝ) (hL : Real.log 2 ≤ L) :
    ∃ J : ℕ, Real.log 2 ≤ L * (99 / 100 : ℝ) ^ J ∧ L * (99 / 100 : ℝ) ^ J ≤ 1 := by
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  by_cases hL1 : L ≤ 1
  · exact ⟨0, by simpa using hL, by simpa using hL1⟩
  · push Not at hL1
    have hex : ∃ n : ℕ, L * (99 / 100 : ℝ) ^ n ≤ 1 := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / L by positivity)
        (show (99 / 100 : ℝ) < 1 by norm_num)
      refine ⟨n, ?_⟩
      rw [lt_div_iff₀ (by linarith)] at hn
      linarith
    classical
    set J := Nat.find hex with hJdef
    have hJspec : L * (99 / 100 : ℝ) ^ J ≤ 1 := Nat.find_spec hex
    have hJ0 : J ≠ 0 := by
      intro h0; rw [h0] at hJspec; simp at hJspec; linarith
    obtain ⟨j, hj⟩ : ∃ j, J = j + 1 := Nat.exists_eq_succ_of_ne_zero hJ0
    have hmin : ¬ (L * (99 / 100 : ℝ) ^ j ≤ 1) := Nat.find_min hex (by omega)
    push Not at hmin
    refine ⟨J, ?_, hJspec⟩
    rw [hj, pow_succ]
    nlinarith

theorem log_ratio_pow (L : ℝ) (hL : 0 < L) (k : ℕ) :
    Real.log (L / (L * (99 / 100 : ℝ) ^ k)) = k * Real.log (100 / 99) := by
  rw [← Real.log_pow]; congr 1
  field_simp
  rw [← mul_pow]; norm_num

theorem moments (h : ℕ → ℝ) (K z x : ℝ) (hh : ∀ p, p.Prime → 0 ≤ h p) (hS : HS h K z)
    (hK : 0 ≤ K) (hx2 : 2 ≤ x) (hxz : x ≤ z) :
    M1 h x ≤ 200 / 99 * Real.log x +
        (2 * Real.log (Real.log x / Real.log 2) + K / Real.log 2) +
        100 / 99 * K * Real.log (Real.log x / Real.log 2) ∧
    M2 h x ≤ 20000 / 19701 * Real.log x ^ 2 +
        (2 * Real.log (Real.log x / Real.log 2) + K / Real.log 2) + 199 / 99 * K * Real.log x := by
  set L := Real.log x with hLdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx2
  have hL : 0 < L := lt_of_lt_of_le hlog2 hL2
  obtain ⟨J, hJ1, hJ2⟩ := exists_J L hL2
  set ρ : ℝ := 99 / 100 with hρ
  set ℓ := Real.log (100 / 99) with hℓ
  have hℓup : ℓ ≤ 1 / 99 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 99 by norm_num); linarith
  have hℓlo : 1 / 100 ≤ ℓ := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 100 / 99 by norm_num)
    norm_num at this ⊢; linarith
  set u : ℕ → ℝ := fun k => L * ρ ^ k with hu
  have hu1 : ∀ k, u (k + 1) ≤ u k := fun k => by
    have hp : 0 < L * ρ ^ k := by positivity
    have : L * ρ ^ (k + 1) = (L * ρ ^ k) * ρ := by ring
    simp only [hu]; rw [this]; exact mul_le_of_le_one_right hp.le (by norm_num [hρ])
  have hupos : ∀ k, 0 < u k := fun k => by simp only [hu]; positivity
  have hu00 : u 0 = L := by simp [hu]
  have hlogr : ∀ k, Real.log (L / u (k + 1)) = ((k : ℝ) + 1) * ℓ := fun k => by
    simp only [hu]; rw [log_ratio_pow L hL]; push_cast; ring
  -- bound on J
  have hJbound : (J : ℝ) ≤ 100 * Real.log (L / Real.log 2) := by
    have h1 : (100 / 99 : ℝ) ^ J ≤ L / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have : (100 / 99 : ℝ) ^ J * (99 / 100) ^ J = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (show (0 : ℝ) < 100 / 99 by norm_num) J]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    nlinarith
  have hρs := sum_kgeom_le (r := ρ) (by norm_num) (by norm_num) J
  have hρ2s := sum_kgeom_le (r := ρ ^ 2) (by positivity) (by norm_num) J
  have hρg := sum_geom_le (r := ρ) (by norm_num) (by norm_num) J
  constructor
  · have hg := moment_generic h K z x hh hS hx2 hxz id (fun a b _ hab => hab) u hu1
      (fun k => (hupos k).le) hu00 J hJ1 (hupos J).le hJ2
    have hterm : ∀ k ∈ range J, (id (u k) - id (u (k + 1))) *
        (2 * Real.log (L / u (k + 1)) + K / u (k + 1)) =
        (2 * ℓ * L / 100) * (((k : ℝ) + 1) * ρ ^ k) + K / 99 := by
      intro k _
      rw [hlogr k]
      simp only [id, hu, pow_succ, hρ]
      have : (0 : ℝ) < (99 / 100) ^ k := by positivity
      field_simp
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hg
    have hM1 : M1 h x = ∑ q ∈ (range ⌈x⌉₊).filter Nat.Prime, h q * id (Real.log q) := rfl
    rw [hM1]
    refine hg.trans ?_
    have e1 : 2 * ℓ * L / 100 * ∑ k ∈ range J, ((k : ℝ) + 1) * ρ ^ k ≤ 200 / 99 * L := by
      calc 2 * ℓ * L / 100 * ∑ k ∈ range J, ((k : ℝ) + 1) * ρ ^ k
          ≤ 2 * ℓ * L / 100 * (1 / (1 - ρ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hρs; positivity
        _ = 200 * ℓ * L := by rw [hρ]; norm_num; ring
        _ ≤ 200 / 99 * L := by nlinarith
    have e2 : (J : ℝ) * (K / 99) ≤ 100 / 99 * K * Real.log (L / Real.log 2) := by
      nlinarith
    linarith
  · have hg := moment_generic h K z x hh hS hx2 hxz (fun a => a ^ 2)
      (fun a b ha hab => pow_le_pow_left₀ ha hab 2) u hu1
      (fun k => (hupos k).le) hu00 J hJ1 (by positivity) (by nlinarith [hupos J])
    have hterm : ∀ k ∈ range J, (u k ^ 2 - u (k + 1) ^ 2) *
        (2 * Real.log (L / u (k + 1)) + K / u (k + 1)) =
        (2 * ℓ * L ^ 2 * (199 / 10000)) * (((k : ℝ) + 1) * (ρ ^ 2) ^ k) +
          K * L * (199 / 9900) * ρ ^ k := by
      intro k _
      rw [hlogr k]
      simp only [hu, hρ]
      have hr : (0 : ℝ) < (99 / 100) ^ k := by positivity
      have e1 : ((99 / 100 : ℝ) ^ 2) ^ k = ((99 / 100 : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
      have e2 : (99 / 100 : ℝ) ^ (k + 1) = (99 / 100 : ℝ) ^ k * (99 / 100) := pow_succ _ _
      rw [e1, e2]
      generalize (99 / 100 : ℝ) ^ k = r at hr ⊢
      field_simp
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum] at hg
    have hM2 : M2 h x = ∑ q ∈ (range ⌈x⌉₊).filter Nat.Prime, h q * (Real.log q) ^ 2 := rfl
    rw [hM2]
    refine hg.trans ?_
    have e1 : 2 * ℓ * L ^ 2 * (199 / 10000) * ∑ k ∈ range J, ((k : ℝ) + 1) * (ρ ^ 2) ^ k ≤
        20000 / 19701 * L ^ 2 := by
      calc 2 * ℓ * L ^ 2 * (199 / 10000) * ∑ k ∈ range J, ((k : ℝ) + 1) * (ρ ^ 2) ^ k
          ≤ 2 * ℓ * L ^ 2 * (199 / 10000) * (1 / (1 - ρ ^ 2) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hρ2s; positivity
        _ = 2 * ℓ * L ^ 2 * (10000 / 199) := by rw [hρ]; norm_num; ring
        _ ≤ 20000 / 19701 * L ^ 2 := by nlinarith [sq_nonneg L]
    have e2 : K * L * (199 / 9900) * ∑ k ∈ range J, ρ ^ k ≤ 199 / 99 * K * L := by
      calc K * L * (199 / 9900) * ∑ k ∈ range J, ρ ^ k ≤ K * L * (199 / 9900) * (1 / (1 - ρ)) := by
            apply mul_le_mul_of_nonneg_left hρg; positivity
        _ = 199 / 99 * K * L := by rw [hρ]; norm_num; ring
    linarith

theorem moments_ev (h : ℕ → ℝ) (K z x : ℝ) (hh : ∀ p, p.Prime → 0 ≤ h p) (hS : HS h K z)
    (hK : 0 ≤ K) (hx2 : 2 ≤ x) (hxz : x ≤ z) (hL : (2000 * (1 + K)) ^ 2 ≤ Real.log x) :
    M1 h x ≤ 203 / 100 * Real.log x ∧ M2 h x ≤ 103 / 100 * Real.log x ^ 2 := by
  obtain ⟨h1, h2⟩ := moments h K z x hh hS hK hx2 hxz
  set L := Real.log x
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlog2 : 0 < Real.log 2 := by linarith
  have hL0 : 0 ≤ L := le_trans (sq_nonneg _) hL
  set s := Real.sqrt L with hsdef
  have hs : s ^ 2 = L := Real.sq_sqrt hL0
  have hs0 : 2000 * (1 + K) ≤ s := Real.le_sqrt_of_sq_le hL
  have hs1 : 1 ≤ s := by nlinarith
  have hL1 : 1 ≤ L := by nlinarith
  have hlogb : Real.log (L / Real.log 2) ≤ 4 * s := by
    set y := L / Real.log 2
    have hy0 : 0 < y := by positivity
    have hy4 : y ≤ (2 * s) ^ 2 := by
      rw [div_le_iff₀ hlog2]; nlinarith
    have hsy : Real.sqrt y ≤ 2 * s := by
      calc Real.sqrt y ≤ Real.sqrt ((2 * s) ^ 2) := Real.sqrt_le_sqrt hy4
        _ = 2 * s := Real.sqrt_sq (by linarith)
    have hlsq : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy0.le
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy0)
    linarith
  have hK2 : K / Real.log 2 ≤ 2 * K := by
    rw [div_le_iff₀ hlog2]; nlinarith
  have hlogb0 : 0 ≤ Real.log (L / Real.log 2) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hlog2]; nlinarith
  have hKs : K * Real.log (L / Real.log 2) ≤ K * (4 * s) := mul_le_mul_of_nonneg_left hlogb hK
  have P1 : 2000 * (1 + K) * s ≤ s * s := mul_le_mul_of_nonneg_right hs0 (by linarith)
  have P2 : K ≤ K * s := le_mul_of_one_le_right hK hs1
  have hLs : L = s * s := by rw [← hs]; ring
  have P4 : s ≤ L := by nlinarith
  have hL2000 : 2000 * (1 + K) ≤ L := by nlinarith
  have P3 : 2000 * (1 + K) * L ≤ L * L := mul_le_mul_of_nonneg_right hL2000 hL0
  have P5 : K ≤ K * L := le_mul_of_one_le_right hK hL1
  constructor
  · have e : 100 / 99 * K * Real.log (L / Real.log 2) = 100 / 99 * (K * Real.log (L / Real.log 2)) := by ring
    rw [e] at h1
    have hKs' : K * s = K * s := rfl
    nlinarith
  · have e : 199 / 99 * K * L = 199 / 99 * (K * L) := by ring
    rw [e] at h2
    have e2 : L ^ 2 = L * L := by ring
    rw [e2] at h2 ⊢
    linarith

/-- sifted sum by the primes `< m` -/
noncomputable def siftS (N : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → m ≤ p), a n

/-- Buchstab term -/
noncomputable def bterm (N : ℕ) (a : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q), a n

/-- product `V(m) = ∏_{p<m} (1 - h p)` -/
noncomputable def Vp (h : ℕ → ℝ) (m : ℕ) : ℝ := ∏ p ∈ (range m).filter Nat.Prime, (1 - h p)

theorem siftS_step (N : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    siftS N a m = siftS N a (m + 1) + (if m.Prime then bterm N a m else 0) := by
  unfold siftS bterm
  split_ifs with hm
  · rw [← sum_filter_add_sum_filter_not ((Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → m ≤ p))
      (fun n => m ∣ n), add_comm]
    congr 1
    · congr 1; ext n; simp only [mem_filter]
      constructor
      · rintro ⟨⟨hn, hP⟩, hmn⟩
        refine ⟨hn, fun p hp hpn => ?_⟩
        have := hP p hp hpn
        rcases this.lt_or_eq with h | h
        · omega
        · subst h; exact absurd hpn hmn
      · rintro ⟨hn, hP⟩
        refine ⟨⟨hn, fun p hp hpn => by have := hP p hp hpn; omega⟩, fun hmn => ?_⟩
        have := hP m hm hmn; omega
    · congr 1; ext n; simp only [mem_filter]; tauto
  · rw [add_zero]
    congr 1; ext n; simp only [mem_filter]
    constructor
    · rintro ⟨hn, hP⟩
      refine ⟨hn, fun p hp hpn => ?_⟩
      have := hP p hp hpn
      rcases this.lt_or_eq with h | h
      · omega
      · subst h; exact absurd hp hm
    · rintro ⟨hn, hP⟩
      exact ⟨hn, fun p hp hpn => by have := hP p hp hpn; omega⟩

theorem buchstab (N : ℕ) (a : ℕ → ℝ) (w m : ℕ) (hwm : w ≤ m) :
    siftS N a w = siftS N a m + ∑ p ∈ (Ico w m).filter Nat.Prime, bterm N a p := by
  induction m, hwm using Nat.le_induction with
  | base => simp
  | succ m hwm ih =>
    rw [ih, siftS_step N a m, Nat.Ico_succ_right_eq_insert_Ico hwm, filter_insert]
    split_ifs with hm
    · rw [sum_insert (by simp)]; ring
    · ring

theorem telescope (h : ℕ → ℝ) (w m : ℕ) (hwm : w ≤ m) :
    ∑ p ∈ (Ico w m).filter Nat.Prime, h p * Vp h p = Vp h w - Vp h m := by
  induction m, hwm using Nat.le_induction with
  | base => simp
  | succ m hwm ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico hwm, filter_insert]
    unfold Vp at *
    rw [range_add_one, filter_insert]
    split_ifs with hm
    · rw [sum_insert (by simp), ih, prod_insert (by simp)]; ring
    · rw [ih]

theorem sum_moebius_divisors (k : ℕ) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) = if k = 1 then 1 else 0 := by
  have h : ((ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ)) k =
      (1 : ArithmeticFunction ℤ) k := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  have hR : ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) =
      (((1 : ArithmeticFunction ℤ) k : ℤ) : ℝ) := by exact_mod_cast h
  rw [hR]
  by_cases hk : k = 1
  · subst hk; simp
  · simp [hk, ArithmeticFunction.one_apply_ne hk]

theorem legendre (N : ℕ) (a : ℕ → ℝ) (w : ℕ) :
    siftS N a w = ∑ d ∈ Nat.divisors (∏ p ∈ (range w).filter Nat.Prime, p),
      (ArithmeticFunction.moebius d : ℝ) * ∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n := by
  set P := ∏ p ∈ (range w).filter Nat.Prime, p
  have hPp : ∀ p ∈ (range w).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hP0 : P ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hPp p hp).ne_zero
  have hind : ∀ n, (if (∀ p : ℕ, p.Prime → p ∣ n → w ≤ p) then (1 : ℝ) else 0) =
      ∑ d ∈ (Nat.divisors P).filter (· ∣ n), (ArithmeticFunction.moebius d : ℝ) := by
    intro n
    have hset : (Nat.divisors P).filter (· ∣ n) = Nat.divisors (Nat.gcd P n) := by
      ext d; simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have : Nat.gcd P n ≠ 0 := Nat.gcd_ne_zero_left hP0
      tauto
    rw [hset, sum_moebius_divisors]
    have hiff : (∀ p : ℕ, p.Prime → p ∣ n → w ≤ p) ↔ Nat.gcd P n = 1 := by
      rw [← Nat.Coprime, Nat.coprime_prod_left_iff]
      constructor
      · intro H p hp
        rw [(hPp p hp).coprime_iff_not_dvd]
        intro hpn
        have := H p (hPp p hp) hpn
        have := mem_range.mp (mem_filter.mp hp).1
        omega
      · intro H p hp hpn
        by_contra hlt
        have hpm : p ∈ (range w).filter Nat.Prime := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
        exact ((hp.coprime_iff_not_dvd).mp (H p hpm)) hpn
    simp only [hiff]
  unfold siftS
  rw [sum_filter]
  calc ∑ n ∈ Icc 1 N, (if ∀ p : ℕ, p.Prime → p ∣ n → w ≤ p then a n else 0)
      = ∑ n ∈ Icc 1 N, a n * ∑ d ∈ (Nat.divisors P).filter (· ∣ n), (ArithmeticFunction.moebius d : ℝ) := by
        refine sum_congr rfl fun n _ => ?_
        rw [← hind n]; split_ifs <;> simp
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Nat.divisors P, if d ∣ n then (ArithmeticFunction.moebius d : ℝ) * a n else 0 := by
        refine sum_congr rfl fun n _ => ?_
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum, sum_filter]

theorem legendre_lower (N : ℕ) (a : ℕ → ℝ) (X : ℝ) (h : ℕ → ℝ) (w : ℕ) :
    X * Vp h w - ∑ d ∈ Nat.divisors (∏ p ∈ (range w).filter Nat.Prime, p),
      |(∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) - X * ∏ p ∈ d.primeFactors, h p| ≤ siftS N a w := by
  rw [legendre]
  set P := ∏ p ∈ (range w).filter Nat.Prime, p
  have hPp : ∀ p ∈ (range w).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hsq : Squarefree P := prod_squarefree _ hPp
  have hPF : P.primeFactors = (range w).filter Nat.Prime := Nat.primeFactors_prod hPp
  set f := ArithmeticFunction.prodPrimeFactors h
  have hf : f.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors h
  have h1 := hf.prodPrimeFactors_one_sub_of_squarefree f hsq
  have hfp : ∀ p ∈ P.primeFactors, f p = h p := fun p hp => by
    have hp := Nat.prime_of_mem_primeFactors hp
    simp only [f]; rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      prod_singleton]
  have hfd : ∀ d ∈ P.divisors, f d = ∏ p ∈ d.primeFactors, h p := fun d hd => by
    simp only [f]; rw [ArithmeticFunction.prodPrimeFactors_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  have hV : Vp h w = ∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) * ∏ p ∈ d.primeFactors, h p := by
    unfold Vp
    rw [← hPF, show ∏ p ∈ P.primeFactors, (1 - h p) = ∏ p ∈ P.primeFactors, (1 - f p) from
      prod_congr rfl (fun p hp => by rw [hfp p hp]), h1]
    exact sum_congr rfl fun d hd => by rw [hfd d hd]
  rw [hV, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  set r := (∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) - X * ∏ p ∈ d.primeFactors, h p
  have hA : (∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) = X * ∏ p ∈ d.primeFactors, h p + r := by ring
  rw [hA]
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := d)
    exact_mod_cast this
  have : -(|r|) ≤ (ArithmeticFunction.moebius d : ℝ) * r := by
    have := abs_mul (ArithmeticFunction.moebius d : ℝ) r
    have h2 : |(ArithmeticFunction.moebius d : ℝ) * r| ≤ |r| := by
      rw [this]; exact mul_le_of_le_one_left (abs_nonneg _) hmu
    linarith [neg_abs_le ((ArithmeticFunction.moebius d : ℝ) * r)]
  nlinarith

theorem hyp_to_HS (h : ℕ → ℝ) (K z : ℝ) (hK : 0 ≤ K) (hh : ∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1)
    (hdim : ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
        (Real.log y / Real.log w) ^ 2 * (1 + K / Real.log w)) : HS h K z := by
  intro w y hw hwy hyz
  have hdw := hdim w y hw hwy hyz
  set S := (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p)
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hly : Real.log w ≤ Real.log y := Real.log_le_log (by linarith) hwy
  have hpos : ∀ p ∈ S, 0 < (1 - h p)⁻¹ := fun p hp => by
    have := (hh p (mem_filter.mp hp).2.1).2; apply inv_pos.mpr; linarith
  have hstep : ∀ p ∈ S, h p ≤ Real.log ((1 - h p)⁻¹) := fun p hp => by
    have := (hh p (mem_filter.mp hp).2.1).2
    rw [Real.log_inv]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - h p by linarith)
    linarith
  have hratio : 0 < Real.log y / Real.log w := div_pos (by linarith) hlw
  have hKw : 0 ≤ K / Real.log w := div_nonneg hK hlw.le
  calc ∑ p ∈ S, h p ≤ ∑ p ∈ S, Real.log ((1 - h p)⁻¹) := sum_le_sum hstep
    _ = Real.log (∏ p ∈ S, (1 - h p)⁻¹) := (Real.log_prod (fun p hp => (hpos p hp).ne')).symm
    _ ≤ Real.log ((Real.log y / Real.log w) ^ 2 * (1 + K / Real.log w)) :=
        Real.log_le_log (prod_pos hpos) hdw
    _ = 2 * Real.log (Real.log y / Real.log w) + Real.log (1 + K / Real.log w) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 2 * Real.log (Real.log y / Real.log w) + K / Real.log w := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + K / Real.log w by positivity)
        linarith

theorem exp_neg_one_lt : Real.exp (-1) < 3 / 7 := by
  have := Real.exp_one_gt_d9
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

theorem exp_5702 : 290 ≤ Real.exp (5702 / 1000) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 5
  simp [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp (5702 / 1000) ≥ Real.exp 5 * Real.exp (7 / 10) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
  have h5 : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1.le 5
  have h6 : (0 : ℝ) ≤ Real.exp 5 := (Real.exp_pos 5).le
  nlinarith

theorem cube_exp (u : ℝ) (hu : 1 ≤ u) : u ^ 3 * Real.exp (-(31 / 2) * u) ≤ Real.exp (-(31 / 2)) := by
  have h1 : u ≤ Real.exp (31 / 6 * (u - 1)) := by
    have := Real.add_one_le_exp (31 / 6 * (u - 1)); nlinarith
  have h2 : u ^ 3 ≤ Real.exp (31 / 2 * (u - 1)) := by
    have : Real.exp (31 / 2 * (u - 1)) = Real.exp (31 / 6 * (u - 1)) ^ 3 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [this]; exact pow_le_pow_left₀ (by linarith) h1 3
  have h3 : Real.exp (31 / 2 * (u - 1)) * Real.exp (-(31 / 2) * u) = Real.exp (-(31 / 2)) := by
    rw [← Real.exp_add]; ring_nf
  calc u ^ 3 * Real.exp (-(31 / 2) * u) ≤ Real.exp (31 / 2 * (u - 1)) * Real.exp (-(31 / 2) * u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := h3

theorem err_subset (z D Y : ℝ) (hYD : Y * Y ≤ D) (hY0 : 0 ≤ Y) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) < z) (d : ℕ)
    (hd : d ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (· ≤ ⌊Y⌋₊ * ⌊Y⌋₊)) :
    d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z) := by
  obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
  have hdP : d ∣ ∏ q ∈ Q, q := Nat.dvd_of_mem_divisors hd1
  have hsq : Squarefree (∏ q ∈ Q, q) := prod_squarefree Q fun q hq => (hQ q hq).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd1, Nat.le_floor ?_⟩,
    hsq.squarefree_of_dvd hdP, fun p hp => ?_⟩
  · have hZ : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY0
    have : (d : ℝ) ≤ ⌊Y⌋₊ * ⌊Y⌋₊ := by exact_mod_cast hd2
    nlinarith [Nat.cast_nonneg (α := ℝ) ⌊Y⌋₊]
  · have hpQ := mem_of_prime_dvd_prod (fun q hq => (hQ q hq).1) (Nat.prime_of_mem_primeFactors hp)
      ((Nat.dvd_of_mem_primeFactors hp).trans hdP)
    exact (hQ p hpQ).2

theorem upper_main (K z : ℝ) (hK : 0 ≤ K) (hz2 : 2 ≤ z) (hLz : (2000 * (1 + K)) ^ 2 ≤ Real.log z)
    (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ) (ha : ∀ n, 0 ≤ a n) (hX : 0 ≤ X)
    (hh : ∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1)
    (hmult : ∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p) (hS : HS h K z)
    (hD : z ^ ((39 : ℝ) / 5) ≤ D) :
    ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n ≤
        7 / 4 * X * ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - h p) +
        2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d| := by
  set L := Real.log z with hLdef
  have hz0 : 0 < z := by linarith
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hh0 : ∀ p, p.Prime → 0 ≤ h p := fun p hp => (hh p hp).1
  set Q := ((range ⌈z⌉₊).filter Nat.Prime).filter (fun p => 0 < h p) with hQdef
  have hQ : ∀ q ∈ Q, q.Prime ∧ 0 < h q ∧ h q < 1 := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    have hp := (mem_filter.mp h1).2
    exact ⟨hp, h2, (hh q hp).2⟩
  have hQz : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) < z := fun q hq => by
    obtain ⟨h1, _⟩ := mem_filter.mp hq
    obtain ⟨h3, h4⟩ := mem_filter.mp h1
    exact ⟨h4, Nat.lt_ceil.mp (mem_range.mp h3)⟩
  have hzD : 1 ≤ z ^ ((39 : ℝ) / 5) := Real.one_le_rpow (by linarith) (by norm_num)
  have hD1 : 1 ≤ D := hzD.trans hD
  set Y := Real.sqrt D with hYdef
  have hY : 1 ≤ Y := Real.one_le_sqrt.mpr hD1
  have hYY : Y * Y = D := Real.mul_self_sqrt (by linarith)
  set ε := 1 / L with hεdef
  have hε : 0 < ε := by positivity
  have hlogD : 39 / 5 * L ≤ Real.log D := by
    have := Real.log_le_log (by positivity) hD
    rwa [Real.log_rpow hz0] at this
  have hlogY : Real.log Y = Real.log D / 2 := Real.log_sqrt (by linarith)
  have hQsub : Q ⊆ (range ⌈z⌉₊).filter Nat.Prime := filter_subset _ _
  have hprod := prod_bound Q h z ε 1 (3 / 4) hQsub hh0 hε (by rw [hεdef]; field_simp; rfl)
    (by norm_num) (fun t h0 h1 => exp_le_quad1 h0 h1)
  obtain ⟨hm1, hm2⟩ := moments_ev h K z z hh0 hS hK hz2 le_rfl hLz
  set η := Y ^ (-ε) * ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) with hηdef
  have hprod0 : 0 ≤ ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) := prod_nonneg fun q hq => by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).1.one_lt.le
    have := Real.one_le_rpow hq1 hε.le
    have := (hQ q hq).2.1
    nlinarith
  have hη0 : 0 ≤ η := mul_nonneg (by positivity) hprod0
  have hη37 : η < 3 / 7 := by
    have hYe : Y ^ (-ε) = Real.exp (Real.log Y * (-ε)) := Real.rpow_def_of_pos (by linarith) _
    have hexp : η ≤ Real.exp (Real.log Y * (-ε) + (ε * M1 h z + 3 / 4 * ε ^ 2 * M2 h z)) := by
      rw [Real.exp_add, ← hYe]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have hE : Real.log Y * (-ε) + (ε * M1 h z + 3 / 4 * ε ^ 2 * M2 h z) ≤ -1 := by
      rw [hlogY, hεdef]
      have e1 : Real.log D / 2 * -(1 / L) = -(Real.log D / L) / 2 := by ring
      have e2 : 1 / L * M1 h z = M1 h z / L := by ring
      have e3 : 3 / 4 * (1 / L) ^ 2 * M2 h z = 3 / 4 * (M2 h z / L ^ 2) := by ring
      rw [e1, e2, e3]
      have f1 : 39 / 5 ≤ Real.log D / L := by rw [le_div_iff₀ hL0]; linarith
      have f2 : M1 h z / L ≤ 203 / 100 := by rw [div_le_iff₀ hL0]; linarith
      have f3 : M2 h z / L ^ 2 ≤ 103 / 100 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    calc η ≤ _ := hexp
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr hE
      _ < 3 / 7 := exp_neg_one_lt
  have hU := upper_concrete N a ha X hX h Q hQ Y ε hY hε (by linarith)
  rw [← hηdef] at hU
  -- main term
  have hVQ : ∏ q ∈ Q, (1 - h q) = ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - h p) := by
    rw [hQdef]; apply prod_filter_of_ne
    intro p hp hne
    have := hh0 p (mem_filter.mp hp).2
    rcases this.lt_or_eq with h1 | h1
    · exact h1
    · exfalso; apply hne; rw [← h1]; ring
  rw [hVQ] at hU
  set V := ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - h p)
  have hV0 : 0 ≤ V := prod_nonneg fun p hp => by linarith [(hh p (mem_filter.mp hp).2).2]
  have hmain : X * V / (1 - η) ≤ 7 / 4 * X * V := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ X * V := mul_nonneg hX hV0
    nlinarith
  -- error term
  set T := ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
    (3 : ℝ) ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => by positivity
  have herr : ∑ d ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (· ≤ ⌊Y⌋₊ * ⌊Y⌋₊),
        (3 : ℝ) ^ d.primeFactors.card *
          |(∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) - X * ∏ p ∈ d.primeFactors, h p| ≤ T := by
    have hsq : Squarefree (∏ q ∈ Q, q) := prod_squarefree Q fun q hq => (hQ q hq).1
    rw [sum_congr rfl (g := fun d => (3 : ℝ) ^ d.primeFactors.card *
        |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|)]
    · exact sum_le_sum_of_subset_of_nonneg
        (fun d hd => err_subset z D Y (le_of_eq hYY) (by linarith) Q hQz d hd)
        (fun _ _ _ => by positivity)
    · intro d hd
      rw [hmult d (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))]
  have hsub : ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n ≤
      ∑ n ∈ (Icc 1 N).filter (fun n => ∀ q ∈ Q, ¬ q ∣ n), a n := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => ha n)
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn1, fun q hq hqn => ?_⟩
    have := hn2 q (hQz q hq).1 hqn
    linarith [(hQz q hq).2]
  linarith

/-- sifting primes below `p` with positive density -/
noncomputable def Qp (h : ℕ → ℝ) (p : ℕ) : Finset ℕ := ((range p).filter Nat.Prime).filter (fun q => 0 < h q)

/-- level set for the Buchstab terms -/
noncomputable def Sp (h : ℕ → ℝ) (D : ℝ) (p : ℕ) : Finset ℕ :=
  (Nat.divisors (∏ q ∈ Qp h p, q)).filter
    (· ≤ ⌊Real.sqrt (D / p)⌋₊ * ⌊Real.sqrt (D / p)⌋₊)

/-- remainder weight -/
noncomputable def Fm (N : ℕ) (a : ℕ → ℝ) (X : ℝ) (h : ℕ → ℝ) (m : ℕ) : ℝ :=
  (3 : ℝ) ^ m.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => m ∣ n), a n) - X * h m|

theorem Qp_prop {h : ℕ → ℝ} {p q : ℕ} (hq : q ∈ Qp h p) : q.Prime ∧ q < p ∧ 0 < h q := by
  unfold Qp at hq
  obtain ⟨h1, h2⟩ := mem_filter.mp hq
  obtain ⟨h3, h4⟩ := mem_filter.mp h1
  exact ⟨h4, mem_range.mp h3, h2⟩

theorem Sp_prime_lt {h : ℕ → ℝ} {D : ℝ} {p d : ℕ} (hd : d ∈ Sp h D p) :
    ∀ q ∈ d.primeFactors, q < p := by
  intro q hq
  have hdP : d ∣ ∏ q ∈ Qp h p, q := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have := mem_of_prime_dvd_prod (fun q hq => (Qp_prop hq).1) (Nat.prime_of_mem_primeFactors hq)
    ((Nat.dvd_of_mem_primeFactors hq).trans hdP)
  exact (Qp_prop this).2.1

theorem Sp_sqf {h : ℕ → ℝ} {D : ℝ} {p d : ℕ} (hd : d ∈ Sp h D p) : Squarefree d :=
  (prod_squarefree _ (fun _ hq => (Qp_prop hq).1)).squarefree_of_dvd
    (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)

theorem Sp_coprime {h : ℕ → ℝ} {D : ℝ} {p d : ℕ} (hp : p.Prime) (hd : d ∈ Sp h D p) :
    Nat.Coprime p d := by
  rw [hp.coprime_iff_not_dvd]
  intro hpd
  have hd0 : d ≠ 0 := (Sp_sqf hd).ne_zero
  have := Sp_prime_lt hd p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩)
  omega

theorem Vp_split (h : ℕ → ℝ) (p m : ℕ) (hpm : p ≤ m) :
    Vp h m = Vp h p * ∏ q ∈ (range m).filter (fun q : ℕ => q.Prime ∧ (p : ℝ) ≤ q), (1 - h q) := by
  unfold Vp
  rw [← prod_filter_mul_prod_filter_not ((range m).filter Nat.Prime) (fun q => q < p)]
  congr 1
  · congr 1; ext q; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, h1⟩
  · congr 1; ext q; simp only [mem_filter, mem_range, not_lt, Nat.cast_le]; tauto

set_option maxHeartbeats 4000000 in
theorem bterm_bound (K z : ℝ) (hK : 0 ≤ K) (hz2 : 2 ≤ z)
    (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ) (ha : ∀ n, 0 ≤ a n) (hX : 0 ≤ X)
    (hh : ∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1)
    (hmult : ∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p)
    (hdim : ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
        (Real.log y / Real.log w) ^ 2 * (1 + K / Real.log w))
    (hS : HS h K z) (hD : z ^ ((31 : ℝ) / 2) ≤ D) (p : ℕ) (hp : p.Prime) (hpz : (p : ℝ) < z)
    (hLp : (2000 * (1 + K)) ^ 2 ≤ Real.log p) :
    bterm N a p ≤ X * h p * Vp h p +
      1 / 250 * X * Vp h ⌈z⌉₊ * (h p * Real.log p / Real.log z) +
      ∑ d ∈ Sp h D p, Fm N a X h (p * d) := by
  set L := Real.log z with hLdef
  set lp := Real.log (p : ℝ) with hlpdef
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp0 : 0 < lp := Real.log_pos (by linarith)
  have hlpL : lp ≤ L := Real.log_le_log hp0 hpz.le
  have hL0 : 0 < L := lt_of_lt_of_le hlp0 hlpL
  have hh0 : ∀ q, q.Prime → 0 ≤ h q := fun q hq => (hh q hq).1
  have hhp0 := hh0 p hp
  set a' : ℕ → ℝ := fun n => if p ∣ n then a n else 0 with ha'def
  have ha' : ∀ n, 0 ≤ a' n := fun n => by simp only [ha'def]; split_ifs; exacts [ha n, le_rfl]
  set X' := X * h p
  have hX' : 0 ≤ X' := mul_nonneg hX hhp0
  set Q := Qp h p
  have hQ : ∀ q ∈ Q, q.Prime ∧ 0 < h q ∧ h q < 1 := fun q hq =>
    ⟨(Qp_prop hq).1, (Qp_prop hq).2.2, (hh q (Qp_prop hq).1).2⟩
  -- level
  have hz1 : (1 : ℝ) ≤ z := by linarith
  have hzD : z ≤ D := by
    have : z ^ (1 : ℝ) ≤ z ^ ((31 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
    rw [Real.rpow_one] at this; linarith
  have hDp : 1 ≤ D / p := by rw [le_div_iff₀ hp0]; linarith
  set Y := Real.sqrt (D / p) with hYdef
  have hY : 1 ≤ Y := Real.one_le_sqrt.mpr hDp
  have hlogY : Real.log Y = (Real.log D - lp) / 2 := by
    rw [hYdef, Real.log_sqrt (by linarith), Real.log_div (by linarith) hp0.ne']
  have hlogD : 31 / 2 * L ≤ Real.log D := by
    have := Real.log_le_log (by positivity) hD
    rwa [Real.log_rpow (by linarith)] at this
  set ε := 2 / lp with hεdef
  have hε : 0 < ε := by positivity
  have hQsub : Q ⊆ (range ⌈(p : ℝ)⌉₊).filter Nat.Prime := by
    rw [Nat.ceil_natCast]; intro q hq; exact (mem_filter.mp hq).1
  have hprod := prod_bound Q h (p : ℝ) ε 2 (23 / 20) hQsub hh0 hε
    (by rw [hεdef]; field_simp; rfl) (by norm_num) (fun t h0 h2 => exp_le_quad2 h0 h2)
  obtain ⟨hm1, hm2⟩ := moments_ev h K z p hh0 hS hK hp2 hpz.le hLp
  set η := Y ^ (-ε) * ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) with hηdef
  have hprod0 : 0 ≤ ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) := prod_nonneg fun q hq => by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).1.one_lt.le
    have := Real.one_le_rpow hq1 hε.le
    have := (hQ q hq).2.1
    nlinarith
  have hη0 : 0 ≤ η := mul_nonneg (by positivity) hprod0
  set u := L / lp with hudef
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ hlp0]; linarith
  have hηE : η ≤ Real.exp (9798 / 1000 - 31 / 2 * u) := by
    have hYe : Y ^ (-ε) = Real.exp (Real.log Y * (-ε)) := Real.rpow_def_of_pos (by linarith) _
    have hexp : η ≤ Real.exp (Real.log Y * (-ε) + (ε * M1 h p + 23 / 20 * ε ^ 2 * M2 h p)) := by
      rw [Real.exp_add, ← hYe]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    refine hexp.trans (Real.exp_le_exp.mpr ?_)
    rw [hlogY, hεdef, hudef]
    have e1 : (Real.log D - lp) / 2 * -(2 / lp) = 1 - Real.log D / lp := by field_simp; ring
    have e2 : 2 / lp * M1 h p = 2 * (M1 h p / lp) := by ring
    have e3 : 23 / 20 * (2 / lp) ^ 2 * M2 h p = 23 / 5 * (M2 h p / lp ^ 2) := by ring
    rw [e1, e2, e3]
    have f1 : 31 / 2 * (L / lp) ≤ Real.log D / lp := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlogD hlp0.le
    have f2 : M1 h p / lp ≤ 203 / 100 := by rw [div_le_iff₀ hlp0]; linarith
    have f3 : M2 h p / lp ^ 2 ≤ 103 / 100 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hexp1 : Real.exp (9798 / 1000 - 31 / 2) ≤ 1 / 290 := by
    have h1 := exp_5702
    have : Real.exp (9798 / 1000 - 31 / 2) = (Real.exp (5702 / 1000))⁻¹ := by
      rw [← Real.exp_neg]; norm_num
    rw [this, one_div]; exact inv_anti₀ (by norm_num) h1
  have hηsmall : η ≤ 1 / 290 := by
    refine hηE.trans ((Real.exp_le_exp.mpr ?_).trans hexp1); linarith
  have hU := upper_concrete N a' ha' X' hX' h Q hQ Y ε hY hε (by rw [← hηdef]; linarith)
  rw [← hηdef] at hU
  -- left side
  have hleft : bterm N a p ≤ ∑ n ∈ (Icc 1 N).filter (fun n => ∀ q ∈ Q, ¬ q ∣ n), a' n := by
    unfold bterm
    rw [sum_filter (p := fun n => ∀ q ∈ Q, ¬ q ∣ n)]
    rw [sum_filter]
    refine sum_le_sum fun n _ => ?_
    by_cases hc : p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q
    · rw [if_pos hc]
      have hc2 : ∀ q ∈ Q, ¬ q ∣ n := fun q hq hqn => by
        have := hc.2 q (Qp_prop hq).1 hqn; have := (Qp_prop hq).2.1; omega
      rw [if_pos hc2, ha'def]; simp only [if_pos hc.1]; exact le_rfl
    · rw [if_neg hc]; split_ifs; exacts [ha' n, le_rfl]
  -- main term
  have hVQ : ∏ q ∈ Q, (1 - h q) = Vp h p := by
    unfold Vp; apply prod_filter_of_ne
    intro q hq hne
    have := hh0 q (mem_filter.mp hq).2
    rcases this.lt_or_eq with h1 | h1
    · exact h1
    · exfalso; apply hne; rw [← h1]; ring
  rw [hVQ] at hU
  have hVp0 : 0 ≤ Vp h p := prod_nonneg fun q hq => by linarith [(hh q (mem_filter.mp hq).2).2]
  -- compare Vp p with Vp mz
  set mz := ⌈z⌉₊
  have hpmz : p ≤ mz := by
    have : (p : ℝ) ≤ mz := hpz.le.trans (Nat.le_ceil z)
    exact_mod_cast this
  set R := ∏ q ∈ (range mz).filter (fun q : ℕ => q.Prime ∧ (p : ℝ) ≤ q), (1 - h q) with hRdef
  have hsplit := Vp_split h p mz hpmz
  rw [← hRdef] at hsplit
  have hRpos : 0 < R := prod_pos fun q hq => by linarith [(hh q (mem_filter.mp hq).2.1).2]
  have hRinv : R⁻¹ ≤ u ^ 2 * (1 + K / lp) := by
    have := hdim p z hp2 hpz.le le_rfl
    rw [prod_inv_distrib] at this
    exact this
  have hVpp : Vp h p ≤ Vp h mz * (u ^ 2 * (1 + K / lp)) := by
    rw [hsplit]
    calc Vp h p = Vp h p * R * R⁻¹ := by field_simp
      _ ≤ Vp h p * R * (u ^ 2 * (1 + K / lp)) :=
          mul_le_mul_of_nonneg_left hRinv (mul_nonneg hVp0 hRpos.le)
  have hKlp : K / lp ≤ 1 / 100 := by
    rw [div_le_iff₀ hlp0]; nlinarith
  have hVmz0 : 0 ≤ Vp h mz := prod_nonneg fun q hq => by linarith [(hh q (mem_filter.mp hq).2).2]
  -- key numeric bound
  have hcube := cube_exp u hu1
  have hE : u ^ 3 * Real.exp (9798 / 1000 - 31 / 2 * u) ≤ 1 / 290 := by
    have : Real.exp (9798 / 1000 - 31 / 2 * u) = Real.exp (9798 / 1000) * Real.exp (-(31 / 2) * u) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have h2 : Real.exp (9798 / 1000) * Real.exp (-(31 / 2)) = Real.exp (9798 / 1000 - 31 / 2) := by
      rw [← Real.exp_add]; ring_nf
    calc u ^ 3 * (Real.exp (9798 / 1000) * Real.exp (-(31 / 2) * u))
        = Real.exp (9798 / 1000) * (u ^ 3 * Real.exp (-(31 / 2) * u)) := by ring
      _ ≤ Real.exp (9798 / 1000) * Real.exp (-(31 / 2)) :=
          mul_le_mul_of_nonneg_left hcube (Real.exp_pos _).le
      _ = _ := h2
      _ ≤ 1 / 290 := hexp1
  have hmainp : X' * Vp h p / (1 - η) ≤ X * h p * Vp h p +
      1 / 250 * X * Vp h mz * (h p * lp / L) := by
    have h1η : 0 < 1 - η := by linarith
    have hfrac : 1 / (1 - η) ≤ 1 + 290 / 289 * η := by
      rw [div_le_iff₀ h1η]; nlinarith [mul_nonneg hη0 (show 0 ≤ 1 / 290 - η by linarith)]
    have hlpL' : lp / L = 1 / u := by rw [hudef]; field_simp
    have hA : 0 ≤ X * h p := mul_nonneg hX hhp0
    calc X' * Vp h p / (1 - η) = X * h p * Vp h p * (1 / (1 - η)) := by ring
      _ ≤ X * h p * Vp h p * (1 + 290 / 289 * η) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg hA hVp0)
      _ = X * h p * Vp h p + X * h p * (Vp h p * η) * (290 / 289) := by ring
      _ ≤ X * h p * Vp h p + X * h p * (Vp h mz * (u ^ 2 * (1 + 1 / 100)) *
            Real.exp (9798 / 1000 - 31 / 2 * u)) * (290 / 289) := by
          have hVη : Vp h p * η ≤ Vp h mz * (u ^ 2 * (1 + 1 / 100)) *
              Real.exp (9798 / 1000 - 31 / 2 * u) := by
            calc Vp h p * η ≤ Vp h mz * (u ^ 2 * (1 + K / lp)) * Real.exp (9798 / 1000 - 31 / 2 * u) :=
                  mul_le_mul hVpp hηE hη0 (by positivity)
              _ ≤ _ := by gcongr
          exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVη hA)
            (by norm_num)) _
      _ ≤ X * h p * Vp h p + 1 / 250 * X * Vp h mz * (h p * lp / L) := by
          have hl : h p * lp / L = h p * (1 / u) := by rw [mul_div_assoc, hlpL']
          rw [hl]
          have hu0 : 0 < u := by linarith
          set E := Real.exp (9798 / 1000 - 31 / 2 * u)
          have key : u ^ 2 * (1 + 1 / 100) * E * (290 / 289) ≤ 1 / 250 * (1 / u) := by
            have e : u ^ 2 * (1 + 1 / 100) * E * (290 / 289) =
                (101 / 100 * (290 / 289)) * (u ^ 3 * E) * (1 / u) := by field_simp; ring
            rw [e]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hB : 0 ≤ X * h p * Vp h mz := mul_nonneg hA hVmz0
          have := mul_le_mul_of_nonneg_left key hB
          have e1 : X * h p * (Vp h mz * (u ^ 2 * (1 + 1 / 100)) * E) * (290 / 289) =
              X * h p * Vp h mz * (u ^ 2 * (1 + 1 / 100) * E * (290 / 289)) := by ring
          have e2 : 1 / 250 * X * Vp h mz * (h p * (1 / u)) = X * h p * Vp h mz * (1 / 250 * (1 / u)) := by
            ring
          rw [e1, e2]; linarith
  -- error term
  have herr : ∑ d ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (· ≤ ⌊Y⌋₊ * ⌊Y⌋₊),
        (3 : ℝ) ^ d.primeFactors.card *
          |(∑ n ∈ (Icc 1 N).filter (d ∣ ·), a' n) - X' * ∏ q ∈ d.primeFactors, h q| ≤
      ∑ d ∈ Sp h D p, Fm N a X h (p * d) := by
    refine sum_le_sum fun d hd => ?_
    have hcop := Sp_coprime hp hd
    have hdsq := Sp_sqf hd
    have hd0 : d ≠ 0 := hdsq.ne_zero
    have hpdsq : Squarefree (p * d) := Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hdsq⟩
    have hpf : (p * d).primeFactors = insert p d.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hd0, hp.primeFactors]; rfl
    have hpnot : p ∉ d.primeFactors := fun hpd => by have := Sp_prime_lt hd p hpd; omega
    unfold Fm
    have hA' : ∑ n ∈ (Icc 1 N).filter (d ∣ ·), a' n =
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => p * d ∣ n), a n := by
      rw [sum_filter, sum_filter]; refine sum_congr rfl fun n _ => ?_
      simp only [ha'def]
      by_cases h1 : p * d ∣ n
      · rw [if_pos h1, if_pos (dvd_of_mul_left_dvd h1), if_pos (dvd_of_mul_right_dvd h1)]
      · rw [if_neg h1]
        split_ifs with h2 h3
        · exact absurd (hcop.mul_dvd_of_dvd_of_dvd h3 h2) h1
        · rfl
        · rfl
    have hX'' : X' * ∏ q ∈ d.primeFactors, h q = X * h (p * d) := by
      rw [hmult _ hpdsq, hpf, prod_insert hpnot]; ring
    rw [hA', hX'']
    gcongr
    · norm_num
    · rw [hpf]; exact subset_insert p d.primeFactors
  have hfinal := hU.trans (add_le_add hmainp herr)
  linarith [hleft]

theorem Fm_nonneg (N : ℕ) (a : ℕ → ℝ) (X : ℝ) (h : ℕ → ℝ) (m : ℕ) : 0 ≤ Fm N a X h m := by
  unfold Fm; positivity

theorem err_inj (z D : ℝ) (N : ℕ) (a : ℕ → ℝ) (X : ℝ) (h : ℕ → ℝ) (w mz : ℕ)
    (hmz : ∀ p : ℕ, p < mz → (p : ℝ) < z) (hD0 : 0 < D) :
    ∑ p ∈ (Ico w mz).filter Nat.Prime, ∑ d ∈ Sp h D p, Fm N a X h (p * d) ≤
      ∑ m ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
        Fm N a X h m := by
  set S := (Ico w mz).filter Nat.Prime
  rw [← sum_sigma (s := S) (t := fun p => Sp h D p) (f := fun x => Fm N a X h (x.1 * x.2))]
  have hinj : ∀ x ∈ S.sigma (fun p => Sp h D p), ∀ y ∈ S.sigma (fun p => Sp h D p),
      (fun x : (_ : ℕ) × ℕ => x.1 * x.2) x = (fun x : (_ : ℕ) × ℕ => x.1 * x.2) y → x = y := by
    rintro ⟨p, d⟩ hx ⟨p', d'⟩ hy hxy
    simp only [mem_sigma] at hx hy
    simp only at hxy
    have hp := (mem_filter.mp hx.1).2
    have hp' := (mem_filter.mp hy.1).2
    have hpp : p = p' := by
      by_contra hne
      have h1 : p ∣ p' * d' := hxy ▸ dvd_mul_right p d
      have h2 : p' ∣ p * d := hxy.symm ▸ dvd_mul_right p' d'
      rcases (Nat.Prime.dvd_mul hp).mp h1 with h3 | h3
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp hp').mp h3)
      rcases (Nat.Prime.dvd_mul hp').mp h2 with h4 | h4
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp' hp).mp h4).symm
      have hd'0 := (Sp_sqf hy.2).ne_zero
      have hd0 := (Sp_sqf hx.2).ne_zero
      have l1 := Sp_prime_lt hy.2 p (Nat.mem_primeFactors.mpr ⟨hp, h3, hd'0⟩)
      have l2 := Sp_prime_lt hx.2 p' (Nat.mem_primeFactors.mpr ⟨hp', h4, hd0⟩)
      omega
    subst hpp
    have hdd : d = d' := Nat.eq_of_mul_eq_mul_left hp.pos hxy
    subst hdd
    rfl
  rw [← sum_image (f := Fm N a X h) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => Fm_nonneg N a X h m)
  intro m hm
  obtain ⟨⟨p, d⟩, hx, rfl⟩ := mem_image.mp hm
  simp only [mem_sigma] at hx
  obtain ⟨hpS, hd⟩ := hx
  obtain ⟨hpI, hp⟩ := mem_filter.mp hpS
  have hpmz : p < mz := (mem_Ico.mp hpI).2
  have hdsq := Sp_sqf hd
  have hd0 : d ≠ 0 := hdsq.ne_zero
  have hcop := Sp_coprime hp hd
  simp only
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero hd0), ?_⟩,
    Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hdsq⟩, ?_⟩
  · apply Nat.le_floor
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hdZ : d ≤ ⌊Real.sqrt (D / p)⌋₊ * ⌊Real.sqrt (D / p)⌋₊ := (mem_filter.mp hd).2
    have hZ : (⌊Real.sqrt (D / p)⌋₊ : ℝ) ≤ Real.sqrt (D / p) := Nat.floor_le (Real.sqrt_nonneg _)
    have hZZ : (⌊Real.sqrt (D / p)⌋₊ : ℝ) * ⌊Real.sqrt (D / p)⌋₊ ≤ D / p := by
      calc (⌊Real.sqrt (D / p)⌋₊ : ℝ) * ⌊Real.sqrt (D / p)⌋₊ ≤ Real.sqrt (D / p) * Real.sqrt (D / p) :=
            mul_le_mul hZ hZ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = D / p := Real.mul_self_sqrt (by positivity)
    have hd' : (d : ℝ) ≤ D / p := le_trans (by exact_mod_cast hdZ) hZZ
    push_cast
    calc (p : ℝ) * d ≤ p * (D / p) := mul_le_mul_of_nonneg_left hd' hp0.le
      _ = D := by field_simp
  · intro q hq
    rw [Nat.primeFactors_mul hp.ne_zero hd0, hp.primeFactors] at hq
    rcases mem_union.mp hq with hq | hq
    · rw [mem_singleton.mp hq]; exact hmz p hpmz
    · have := Sp_prime_lt hd q hq
      exact hmz q (by omega)

set_option maxHeartbeats 4000000 in
theorem lower_main (K z : ℝ) (hK : 0 ≤ K) (hz2 : 2 ≤ z)
    (hLz : Real.exp ((2000 * (1 + K)) ^ 2) + (2000 * (1 + K)) ^ 2 + 1 ≤ Real.log z)
    (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ) (ha : ∀ n, 0 ≤ a n) (hX : 0 ≤ X)
    (hh : ∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1)
    (hmult : ∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p)
    (hdim : ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
        (Real.log y / Real.log w) ^ 2 * (1 + K / Real.log w))
    (hS : HS h K z) (hD : z ^ ((31 : ℝ) / 2) ≤ D) :
    99 / 100 * X * ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - h p) -
        2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d| ≤
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n := by
  set L₀ := (2000 * (1 + K)) ^ 2 with hL₀
  set W₀ := Real.exp L₀ with hW₀
  set L := Real.log z with hLdef
  have hL₀0 : 0 ≤ L₀ := sq_nonneg _
  have hW₀pos : 0 < W₀ := Real.exp_pos _
  have hz0 : 0 < z := by linarith
  have hL0 : 0 < L := by linarith
  have hLL₀ : L₀ ≤ L := by linarith
  have hh0 : ∀ p, p.Prime → 0 ≤ h p := fun p hp => (hh p hp).1
  set mz := ⌈z⌉₊ with hmzdef
  have hmz : ∀ p : ℕ, p < mz → (p : ℝ) < z := fun p hp => Nat.lt_ceil.mp hp
  have hzW : W₀ ≤ z := by
    rw [hW₀, ← Real.exp_log hz0]; exact Real.exp_le_exp.mpr hLL₀
  -- D
  have hzD1 : 1 ≤ z ^ ((31 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
  have hD0 : 0 < D := by linarith
  have hlogD : 31 / 2 * L ≤ Real.log D := by
    have := Real.log_le_log (by positivity) hD
    rwa [Real.log_rpow hz0] at this
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4' : Real.log 4 < 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    have h2 := Real.log_two_lt_d9
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  set w := min ⌊Real.log D / Real.log 4⌋₊ mz with hwdef
  have hwmz : w ≤ mz := min_le_right _ _
  have hwW : W₀ ≤ (w : ℝ) := by
    rw [hwdef, Nat.cast_min]
    apply le_min
    · have h1 : W₀ + 1 ≤ Real.log D / Real.log 4 := by
        rw [le_div_iff₀ hlog4]; nlinarith
      have := Nat.lt_floor_add_one (Real.log D / Real.log 4)
      linarith
    · exact hzW.trans (Nat.le_ceil z)
  -- primorial bound
  set Pw := ∏ p ∈ (range w).filter Nat.Prime, p with hPw
  have hPwD : (Pw : ℝ) ≤ D := by
    have h1 : Pw ≤ primorial w := by
      unfold primorial
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
      · intro p hp _; exact (mem_filter.mp hp).2.one_lt.le
    have h2 := primorial_le_four_pow w
    have h3 : ((4 ^ w : ℕ) : ℝ) ≤ D := by
      push_cast
      have hw4 : (w : ℝ) ≤ Real.log D / Real.log 4 := by
        calc (w : ℝ) ≤ ⌊Real.log D / Real.log 4⌋₊ := by exact_mod_cast min_le_left _ _
          _ ≤ _ := Nat.floor_le (div_nonneg (by linarith) hlog4.le)
      have : (4 : ℝ) ^ w = Real.exp (w * Real.log 4) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
      rw [this, ← Real.exp_log hD0]
      apply Real.exp_le_exp.mpr
      rwa [le_div_iff₀ hlog4] at hw4
    calc (Pw : ℝ) ≤ ((4 ^ w : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
      _ ≤ D := h3
  -- the target
  set T := ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
    (3 : ℝ) ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|
    with hTdef
  have hT : T = ∑ m ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
      Fm N a X h m := rfl
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => by positivity
  have htarget : ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n =
      siftS N a mz := by
    unfold siftS; congr 1; ext n; simp only [mem_filter]
    refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun _ =>
      forall_congr' fun _ => ?_
    exact Nat.ceil_le.symm
  rw [htarget]
  have hB := buchstab N a w mz hwmz
  have hLeg := legendre_lower N a X h w
  -- Legendre error
  have hErrL : ∑ d ∈ Nat.divisors Pw,
      |(∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) - X * ∏ p ∈ d.primeFactors, h p| ≤ T := by
    have hPp : ∀ p ∈ (range w).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.mp hp).2
    have hsq : Squarefree Pw := prod_squarefree _ hPp
    have hP0 : Pw ≠ 0 := hsq.ne_zero
    calc _ ≤ ∑ d ∈ Nat.divisors Pw, Fm N a X h d := by
          refine sum_le_sum fun d hd => ?_
          unfold Fm
          rw [← hmult d (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
          exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
      _ ≤ T := by
          rw [hT]
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => Fm_nonneg N a X h m)
          intro d hd
          have hdP := Nat.dvd_of_mem_divisors hd
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor ?_⟩,
            hsq.squarefree_of_dvd hdP, fun q hq => ?_⟩
          · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hdP
            calc (d : ℝ) ≤ Pw := by exact_mod_cast this
              _ ≤ D := hPwD
          · have hqP := (Nat.dvd_of_mem_primeFactors hq).trans hdP
            have hqm := mem_of_prime_dvd_prod hPp (Nat.prime_of_mem_primeFactors hq) hqP
            have := mem_range.mp (mem_filter.mp hqm).1
            exact hmz q (by omega)
  -- Buchstab terms
  set Ps := (Ico w mz).filter Nat.Prime
  have hbt : ∀ p ∈ Ps, bterm N a p ≤ X * h p * Vp h p +
      1 / 250 * X * Vp h mz * (h p * Real.log p / L) + ∑ d ∈ Sp h D p, Fm N a X h (p * d) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    have hpw : w ≤ p := (mem_Ico.mp hpI).1
    have hpmz : p < mz := (mem_Ico.mp hpI).2
    have hpW : W₀ ≤ (p : ℝ) := hwW.trans (by exact_mod_cast hpw)
    have hlp : L₀ ≤ Real.log p := by
      rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hpW
    exact bterm_bound K z hK hz2 N a h X D ha hX hh hmult hdim hS hD p hpp (hmz p hpmz) hlp
  have hsumB : ∑ p ∈ Ps, bterm N a p ≤ X * (Vp h w - Vp h mz) +
      1 / 250 * X * Vp h mz * ((∑ p ∈ Ps, h p * Real.log p) / L) +
      ∑ p ∈ Ps, ∑ d ∈ Sp h D p, Fm N a X h (p * d) := by
    refine (sum_le_sum hbt).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib]
    congr 1; congr 1
    · rw [← telescope h w mz hwmz, mul_sum]; exact sum_congr rfl fun p _ => by ring
    · rw [sum_div, mul_sum]
  have hErrB := err_inj z D N a X h w mz hmz hD0
  rw [← hT] at hErrB
  have hM1 : ∑ p ∈ Ps, h p * Real.log p ≤ 203 / 100 * L := by
    have := (moments_ev h K z z hh0 hS hK hz2 le_rfl (by linarith)).1
    refine le_trans ?_ this
    unfold M1
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
    · intro p hp
      obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hpI).2, hpp⟩
    · have hpp := (mem_filter.mp hp).2
      exact mul_nonneg (hh0 p hpp) (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
  have hVmz0 : 0 ≤ Vp h mz := prod_nonneg fun q hq => by linarith [(hh q (mem_filter.mp hq).2).2]
  have hXV : 0 ≤ X * Vp h mz := mul_nonneg hX hVmz0
  have hfrac : (∑ p ∈ Ps, h p * Real.log p) / L ≤ 203 / 100 := by
    rw [div_le_iff₀ hL0]; linarith
  have hlast : 1 / 250 * X * Vp h mz * ((∑ p ∈ Ps, h p * Real.log p) / L) ≤
      1 / 250 * X * Vp h mz * (203 / 100) := by
    apply mul_le_mul_of_nonneg_left hfrac; positivity
  have hVdef : Vp h mz = ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - h p) := rfl
  rw [← hVdef]
  nlinarith

theorem sieve2 :
  ∀ K : ℝ, 0 ≤ K → ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z → ∀ (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ),
    (∀ n, 0 ≤ a n) → 0 ≤ X → (∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1) →
    (∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p) →
    (∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
        (Real.log y / Real.log w) ^ 2 * (1 + K / Real.log w)) →
    (z ^ ((39 : ℝ) / 5) ≤ D →
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n ≤
        7 / 4 * X * ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - h p) +
        2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|) ∧
    (z ^ ((31 : ℝ) / 2) ≤ D →
      99 / 100 * X * ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - h p) -
        2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d| ≤
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n) := by
  intro K hK
  set L₀ := (2000 * (1 + K)) ^ 2 with hL₀
  refine ⟨max 2 (Real.exp (Real.exp L₀ + L₀ + 1)), ?_⟩
  intro z hz N a h X D ha hX hh hmult hdim
  have hz2 : 2 ≤ z := (le_max_left _ _).trans hz
  have hzE : Real.exp (Real.exp L₀ + L₀ + 1) ≤ z := (le_max_right _ _).trans hz
  have hLz : Real.exp L₀ + L₀ + 1 ≤ Real.log z := by
    rw [← Real.log_exp (Real.exp L₀ + L₀ + 1)]
    exact Real.log_le_log (Real.exp_pos _) hzE
  have hL₀0 : 0 ≤ L₀ := sq_nonneg _
  have hLz' : L₀ ≤ Real.log z := by linarith [Real.exp_pos L₀]
  have hS := hyp_to_HS h K z hK hh hdim
  refine ⟨fun hD => ?_, fun hD => ?_⟩
  · exact upper_main K z hK hz2 hLz' N a h X D ha hX hh hmult hS hD
  · exact lower_main K z hK hz2 hLz N a h X D ha hX hh hmult hdim hS hD


end Sieve2
end


-- Reduction Erdos694.erdos_694.R1.H2.R1.H3.R1 of step Erdos694.erdos_694.R1.H2.R1.H3
-- Credit: @ennui2342

/-! Proposition 11.5 of Matomäki–Merikoski–Teräväinen (arXiv:2401.17570) for the class `1` and the
window `(q^{125/3}, q^{1000/3}]` (window ratio `8`), following their Section 11.4.

Let `H` be the index-two subgroup and `ψ` its quadratic character, `r = 1 * ψ ≥ 0`. If no prime
`p ≡ 1 (mod q)` is at most `X = q^{2000/3}`, then the sum of `r(n) 1_{n ≡ 1}` over `n ≤ X` free of
primes below `z = q^{125/3}` is at most `1 + Σ_{z < p₁ ≤ X^{1/2}} (1 + ψ(p₁)) S(𝒜^{p₁}, z)` plus the
`p₁² ∣ n` terms (negligible), where `𝒜^{p₁}` is `r(m) 1_{m ≡ p₁⁻¹}` on `m ≤ X/p₁`.

* `H1` (their Lemmas 11.7–11.10): `r` restricted to a reduced class has level of distribution
  almost `x/q³` with main term `(1 + ψ(a)) h(d) L x/q`, `h(p) = (1+ψ(p))/p − ψ(p)/p²`,
  where `L = L(1,ψ) ≥ c q^{-1/2}`.
* `H2` a two-dimensional sieve of fundamental-lemma strength: upper bound `7/4` at `s ≥ 7.8`
  (Selberg's sieve with Rankin's trick) and lower bound `99/100` at `s ≥ 15.5` (Buchstab iteration
  from Legendre's identity below `log D`).
* `H3` Mertens' second theorem with error term.

`main`: the light-subgroup hypothesis gives `Σ_{z < p ≤ X^{1/2}} (1+ψ(p))/p ≤ 0.249 log 8 + o(1)
< 0.52`, so the lower bound `0.99 · 2LXV(z)/q` for the full sifted sum beats the upper bound
`1.75 · 0.52 · 2LXV(z)/q` for the subtracted terms; the remainders are `O(√(XD) (log X)^{12})`
with `D = X q^{-3} (log X)^{-40}`, against `2LXV(z)/q ≫ X q^{-3/2} (log X)^{-2}`. -/

open scoped Classical

namespace Bundle694H3

open Finset

/-- `L(1,ψ) ≫ q^{-1/2}` (their Lemma 11.10; e.g. from Siegel's theorem for the primitive character
inducing `ψ`), with `L(1,ψ)` the limit of the partial sums of `ψ(n)/n`. Here `ψ(n) = 1` on `H`, `-1` on the
other reduced classes, `0` otherwise. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
    ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ) else if n.Coprime q then -1 else 0) / n)
        Filter.atTop (nhds L) ∧ c / Real.sqrt q ≤ L

/-- Level of distribution of `r = 1 * ψ` in reduced classes (their Lemmas 11.7–11.9), with main term
`(1 + ψ(a)) h(d) L(1,ψ) x/q`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 → ∀ L : ℝ,
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ) else if n.Coprime q then -1 else 0) / n)
      Filter.atTop (nhds L) → ∀ x : ℝ, (q : ℝ) ≤ x → ∀ a d : ℕ, a.Coprime q →
      Squarefree d → d.Coprime q → (d : ℝ) ≤ x →
      |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n ∧ n ≡ a [MOD q]),
          ∑ e ∈ n.divisors, (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = e then (1 : ℝ)
            else if e.Coprime q then -1 else 0)) -
        (1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = a then (1 : ℝ) else -1)) *
          (∏ p ∈ d.primeFactors,
            ((1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1)) / p -
              (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1) / (p : ℝ) ^ 2)) *
          L * x / q| ≤
        C * (d.divisors.card : ℝ) ^ 2 * Real.sqrt (x / d)

/-- A two-dimensional sieve of fundamental-lemma strength (upper bound at `s ≥ 7.8`, lower bound
at `s ≥ 15.5`), for any nonnegative weights and any multiplicative density of dimension `2`. -/
def H3 : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z → ∀ (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ),
    (∀ n, 0 ≤ a n) → 0 ≤ X → (∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1) →
    (∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p) →
    (∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
        (Real.log y / Real.log w) ^ 2 * (1 + K / Real.log w)) →
    (z ^ ((39 : ℝ) / 5) ≤ D →
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n ≤
        7 / 4 * X * ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - h p) +
        2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|) ∧
    (z ^ ((31 : ℝ) / 2) ≤ D →
      99 / 100 * X * ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - h p) -
        2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d| ≤
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n)

/-- Mertens' second theorem with an error term `O(1 / log x)`. -/
def H4 : Prop :=
  ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
      ≤ K / Real.log x

-- Helper lemmas


lemma psi_mem (q : ℕ) (H : Subgroup (ZMod q)ˣ) (n : ℕ) (hn : n.Coprime q) :
    (∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n) ↔ ZMod.unitOfCoprime n hn ∈ H := by
  constructor
  · rintro ⟨h, hH, he⟩
    have : h = ZMod.unitOfCoprime n hn := Units.ext (by simpa using he)
    rwa [← this]
  · intro h; exact ⟨_, h, by simp⟩

lemma psi_not_cop (q : ℕ) (H : Subgroup (ZMod q)ˣ) (n : ℕ) (hn : ¬ n.Coprime q) :
    ¬ (∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n) := by
  rintro ⟨h, -, he⟩
  apply hn
  rw [← ZMod.isUnit_iff_coprime, ← he]
  exact h.isUnit

lemma psi_mul (q : ℕ) (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (m n : ℕ) :
    ψ (m * n) = ψ m * ψ n := by
  by_cases hm : m.Coprime q
  · by_cases hn : n.Coprime q
    · have hmn : (m * n).Coprime q := Nat.Coprime.mul_left hm hn
      have hu : ZMod.unitOfCoprime (m * n) hmn = ZMod.unitOfCoprime m hm * ZMod.unitOfCoprime n hn :=
        Units.ext (by simp)
      rw [hψ, hψ m, hψ n, psi_mem q H _ hmn, psi_mem q H _ hm, psi_mem q H _ hn, hu,
        Subgroup.mul_mem_iff_of_index_two hH]
      simp only [if_pos hm, if_pos hn, if_pos hmn]
      by_cases h1 : ZMod.unitOfCoprime m hm ∈ H <;> by_cases h2 : ZMod.unitOfCoprime n hn ∈ H <;>
        simp [h1, h2]
    · have hmn : ¬ (m * n).Coprime q := fun h => hn (Nat.Coprime.coprime_mul_left h)
      rw [hψ, hψ n, if_neg (psi_not_cop q H _ hmn), if_neg hmn, if_neg (psi_not_cop q H _ hn),
        if_neg hn, mul_zero]
  · have hmn : ¬ (m * n).Coprime q := fun h => hm (Nat.Coprime.coprime_mul_right h)
    rw [hψ, hψ m, if_neg (psi_not_cop q H _ hmn), if_neg hmn, if_neg (psi_not_cop q H _ hm),
      if_neg hm, zero_mul]

lemma psi_bound (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (n : ℕ) : -1 ≤ ψ n ∧ ψ n ≤ 1 := by
  rw [hψ]; split_ifs <;> norm_num

lemma psi_one (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) : ψ 1 = 1 := by
  rw [hψ, if_pos ⟨1, H.one_mem, by simp⟩]

/-- `r = 1 * ψ` is multiplicative on coprime pairs. -/
lemma r_mul (ψ : ℕ → ℝ) (hmul : ∀ m n, ψ (m * n) = ψ m * ψ n) (h1 : ψ 1 = 1) (m n : ℕ)
    (hmn : m.Coprime n) :
    ∑ e ∈ (m * n).divisors, ψ e = (∑ e ∈ m.divisors, ψ e) * ∑ e ∈ n.divisors, ψ e := by
  rw [Nat.Coprime.divisors_mul hmn, Finset.sum_map]
  refine Eq.trans (Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun x : ℕ × ℕ => ψ (x.1 * x.2))) ?_
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  simp [hmul]

lemma r_prime_pow_nonneg (ψ : ℕ → ℝ) (hmul : ∀ m n, ψ (m * n) = ψ m * ψ n) (h1 : ψ 1 = 1)
    (hb : ∀ n, -1 ≤ ψ n ∧ ψ n ≤ 1) (p k : ℕ) (hp : p.Prime) :
    0 ≤ ∑ e ∈ (p ^ k).divisors, ψ e := by
  rw [Nat.sum_divisors_prime_pow hp]
  have hpow : ∀ j, ψ (p ^ j) = ψ p ^ j := by
    intro j; induction j with
    | zero => simp [h1]
    | succ j ih => rw [pow_succ, hmul, ih, pow_succ]
  simp_rw [hpow]
  obtain ⟨hl, hu⟩ := hb p
  rcases eq_or_lt_of_le hu with h | h
  · rw [h]; simp; positivity
  · have h1t : 0 < 1 - ψ p := by linarith
    have := geom_sum_eq (ne_of_lt h) (k + 1)
    rw [this]
    apply div_nonneg_of_nonpos
    · have : ψ p ^ (k + 1) ≤ 1 := by
        calc ψ p ^ (k + 1) ≤ |ψ p ^ (k + 1)| := le_abs_self _
          _ = |ψ p| ^ (k + 1) := abs_pow _ _
          _ ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hl, hu⟩)
      linarith
    · linarith
  


lemma harm_real (N : ℕ) : ∑ i ∈ Icc 1 N, (1 / (i : ℝ)) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  have : ((∑ i ∈ Icc 1 N, ((i : ℚ))⁻¹ : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, (1 / (i : ℝ)) := by
    push_cast; simp [one_div]
  rw [← this]; exact h

lemma r_nonneg (ψ : ℕ → ℝ) (hmul : ∀ m n, ψ (m * n) = ψ m * ψ n) (h1 : ψ 1 = 1)
    (hb : ∀ n, -1 ≤ ψ n ∧ ψ n ≤ 1) (n : ℕ) : 0 ≤ ∑ e ∈ n.divisors, ψ e := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ => exact r_prime_pow_nonneg ψ hmul h1 hb p k hp
  | zero => simp
  | one => simp [h1]
  | coprime a b _ _ hab ha hb' => rw [r_mul ψ hmul h1 a b hab]; exact mul_nonneg ha hb'

lemma r_le_tau (ψ : ℕ → ℝ) (hb : ∀ n, -1 ≤ ψ n ∧ ψ n ≤ 1) (n : ℕ) :
    ∑ e ∈ n.divisors, ψ e ≤ (n.divisors.card : ℝ) := by
  calc ∑ e ∈ n.divisors, ψ e ≤ ∑ e ∈ n.divisors, (1 : ℝ) := sum_le_sum fun e _ => (hb e).2
    _ = _ := by simp

lemma r_prime_mul (ψ : ℕ → ℝ) (hmul : ∀ m n, ψ (m * n) = ψ m * ψ n) (h1 : ψ 1 = 1) (p m : ℕ)
    (hp : p.Prime) (hpm : ¬ p ∣ m) :
    ∑ e ∈ (p * m).divisors, ψ e = (1 + ψ p) * ∑ e ∈ m.divisors, ψ e := by
  rw [r_mul ψ hmul h1 p m ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm), Nat.Prime.sum_divisors hp,
    h1, add_comm (ψ p)]

lemma tau_sum (M : ℕ) : ∑ k ∈ Icc 1 M, (k.divisors.card : ℝ) ≤ M * (1 + Real.log M) := by
  have h1 : ∀ k ∈ Icc 1 M, (k.divisors.card : ℝ) = ∑ d ∈ Icc 1 M, if d ∣ k then (1 : ℝ) else 0 := by
    intro k hk
    rw [sum_boole]
    congr 2
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc] at hk ⊢
    constructor
    · rintro ⟨hd, hk0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hk.2⟩, hd⟩
    · rintro ⟨-, hd⟩; exact ⟨hd, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ d ∈ Icc 1 M, (∑ k ∈ Icc 1 M, if d ∣ k then (1 : ℝ) else 0) ≤ M * (1 / (d : ℝ)) := by
    intro d hd
    rw [sum_boole]
    have : (Icc 1 M).filter (fun k => d ∣ k) = (Ioc 0 M).filter (fun k => d ∣ k) := by
      congr 1
    rw [this, Nat.Ioc_filter_dvd_card_eq_div]
    rw [mul_one_div]
    exact Nat.cast_div_le
  calc _ ≤ ∑ d ∈ Icc 1 M, (M : ℝ) * (1 / (d : ℝ)) := sum_le_sum h2
    _ = M * ∑ d ∈ Icc 1 M, (1 / (d : ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harm_real M) (by positivity)

lemma tau_mul_le (a b : ℕ) : ((a * b).divisors.card : ℝ) ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

lemma tau_sq_mul (p k : ℕ) (hp : p.Prime) :
    ((p ^ 2 * k).divisors.card : ℝ) ≤ 3 * k.divisors.card := by
  have := tau_mul_le (p ^ 2) k
  rwa [Nat.divisors_prime_pow hp, card_map, card_range] at this

/-- Divisor sums over multiples of `p²`. -/
lemma tau_sum_sq (N p : ℕ) (hp : p.Prime) :
    ∑ n ∈ (Icc 1 N).filter (fun n => p ^ 2 ∣ n), (n.divisors.card : ℝ) ≤
      3 * ((N : ℝ) / p ^ 2) * (1 + Real.log N) := by
  have hp2 : 0 < p ^ 2 := by have := hp.pos; positivity
  have himg : (Icc 1 N).filter (fun n => p ^ 2 ∣ n) = (Icc 1 (N / p ^ 2)).image (fun k => p ^ 2 * k) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hp2).mpr (by linarith [mul_comm (p ^ 2) k])
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · nlinarith
      · have := (Nat.le_div_iff_mul_le hp2).mp h2; linarith [mul_comm (p ^ 2) k]
  rw [himg, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp2 h)]
  have hM : ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / p ^ 2 := by
    have := (Nat.cast_div_le (α := ℝ) (m := N) (n := p ^ 2)); push_cast at this; exact this
  have hlog : Real.log ((N / p ^ 2 : ℕ) : ℝ) ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos (N / p ^ 2) with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self _ _)
  calc ∑ k ∈ Icc 1 (N / p ^ 2), (((p ^ 2 * k).divisors.card : ℕ) : ℝ)
      ≤ ∑ k ∈ Icc 1 (N / p ^ 2), 3 * (k.divisors.card : ℝ) := sum_le_sum fun k _ => tau_sq_mul p k hp
    _ = 3 * ∑ k ∈ Icc 1 (N / p ^ 2), (k.divisors.card : ℝ) := by rw [mul_sum]
    _ ≤ 3 * (((N / p ^ 2 : ℕ) : ℝ) * (1 + Real.log ((N / p ^ 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (tau_sum _) (by norm_num)
    _ ≤ _ := by
        have h0 : 0 ≤ 1 + Real.log ((N / p ^ 2 : ℕ) : ℝ) := by
          have := Real.log_natCast_nonneg (N / p ^ 2); linarith
        have : ((N / p ^ 2 : ℕ) : ℝ) * (1 + Real.log ((N / p ^ 2 : ℕ) : ℝ)) ≤
            (N : ℝ) / p ^ 2 * (1 + Real.log N) :=
          mul_le_mul hM (by linarith) h0 (by positivity)
        linarith



/-- `Σ_{w ≤ p < y} 1/p ≤ S(y) - S(w) + 1/w`. -/
lemma win_sum_le (w y : ℝ) (hw : 2 ≤ w) (hwy : w ≤ y) :
    ∑ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 / p : ℝ) ≤
      (∑ p ∈ Finset.Icc 0 ⌊y⌋₊ with p.Prime, (1 / p : ℝ)) -
        (∑ p ∈ Finset.Icc 0 ⌊w⌋₊ with p.Prime, (1 / p : ℝ)) + 1 / w := by
  set F := (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p) with hF
  have hy0 : 0 ≤ y := by linarith
  have hw0 : 0 ≤ w := by linarith
  rw [← sum_filter_add_sum_filter_not F (fun p => p ≤ ⌊w⌋₊)]
  have hSy := sum_filter_add_sum_filter_not ((Finset.Icc 0 ⌊y⌋₊).filter Nat.Prime)
    (fun p => p ≤ ⌊w⌋₊) (fun p : ℕ => (1 / p : ℝ))
  have hSw : ((Finset.Icc 0 ⌊y⌋₊).filter Nat.Prime).filter (fun p => p ≤ ⌊w⌋₊) =
      (Finset.Icc 0 ⌊w⌋₊).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hp⟩, h⟩; exact ⟨⟨Nat.zero_le _, h⟩, hp⟩
    · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨⟨⟨Nat.zero_le _, h.trans (Nat.floor_le_floor hwy)⟩, hp⟩, h⟩
  rw [hSw] at hSy
  have h1 : ∑ p ∈ F.filter (fun p => p ≤ ⌊w⌋₊), (1 / p : ℝ) ≤ 1 / w := by
    have hc : (F.filter (fun p => p ≤ ⌊w⌋₊)) ⊆ {⌊w⌋₊} := by
      intro p hp
      simp only [hF, mem_filter, mem_range] at hp
      rw [mem_singleton]
      exact le_antisymm hp.2 (Nat.floor_le_of_le hp.1.2.2)
    calc _ ≤ ∑ p ∈ F.filter (fun p => p ≤ ⌊w⌋₊), (1 / w : ℝ) := by
          apply sum_le_sum; intro p hp
          simp only [hF, mem_filter] at hp
          exact one_div_le_one_div_of_le (by linarith) hp.1.2.2
      _ = (F.filter (fun p => p ≤ ⌊w⌋₊)).card * (1 / w) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / w) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_le_card hc).trans (by simp)
      _ = 1 / w := one_mul _
  have h2 : ∑ p ∈ F.filter (fun p => ¬ p ≤ ⌊w⌋₊), (1 / p : ℝ) ≤
      ∑ p ∈ ((Finset.Icc 0 ⌊y⌋₊).filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊w⌋₊), (1 / p : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [hF, mem_filter, mem_range, mem_Icc] at hp ⊢
      refine ⟨⟨⟨Nat.zero_le _, ?_⟩, hp.1.2.1⟩, hp.2⟩
      have : (p : ℝ) < y := (Nat.lt_ceil).mp hp.1.1
      exact Nat.le_floor this.le
    · intros; positivity
  linarith

lemma exp_le_one_add (t : ℝ) (ht : 0 ≤ t) : Real.exp t ≤ 1 + t * Real.exp t := by
  have h := Real.add_one_le_exp (-t)
  have he := Real.exp_pos t
  have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith

lemma inv_sq_sum (w y : ℝ) (hw : 2 ≤ w) :
    ∑ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 / ((p : ℝ) * (p - 1))) ≤ 8 / w := by
  have hfl : 2 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have hflw : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le (by linarith)
  have hflw2 : w / 2 ≤ (⌊w⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one w
    have h2 : (2 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast hfl
    linarith
  calc _ ≤ ∑ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), 2 * ((p : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum; intro p hp
        simp only [mem_filter] at hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
        rw [one_div, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
    _ = 2 * ∑ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), ((p : ℝ) ^ 2)⁻¹ := by
        rw [mul_sum]
    _ ≤ 2 * ∑ i ∈ Ioo (⌊w⌋₊ - 1) ⌈y⌉₊, ((i : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [mem_filter, mem_range, mem_Ioo] at hp ⊢
          refine ⟨?_, hp.1⟩
          have : ⌊w⌋₊ ≤ p := Nat.floor_le_of_le hp.2.2
          omega
        · intros; positivity
    _ ≤ 2 * (2 / (((⌊w⌋₊ - 1 : ℕ) : ℝ) + 1)) := mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) (by norm_num)
    _ = 4 / (⌊w⌋₊ : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    _ ≤ 8 / w := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith

/-- Mertens' product (dimension-two form) from Mertens' second theorem. -/
lemma mert_prod (B K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
        ≤ K / Real.log x) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ w y : ℝ, 2 ≤ w → w ≤ y →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), ((1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤
        (Real.log y / Real.log w) ^ 2 * (1 + K' / Real.log w) := by
  set c := 2 * K + 9 with hc
  set T := 2 * c / Real.log 2 with hT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * c * Real.exp T, by positivity, fun w y hw hwy => ?_⟩
  have hlw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hlw0 : 0 < Real.log w := by linarith
  have hly : Real.log w ≤ Real.log y := Real.log_le_log (by linarith) hwy
  have hly0 : 0 < Real.log y := by linarith
  set F := (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p) with hF
  -- Σ 1/(p-1)
  have hsum : ∑ p ∈ F, (1 / ((p : ℝ) - 1)) ≤ Real.log (Real.log y / Real.log w) + c / Real.log w := by
    have e1 : ∀ p ∈ F, 1 / ((p : ℝ) - 1) = 1 / p + 1 / ((p : ℝ) * (p - 1)) := by
      intro p hp
      simp only [hF, mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
      have hne : (p : ℝ) - 1 ≠ 0 := by linarith
      have hne' : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [sum_congr rfl e1, sum_add_distrib]
    have a1 := win_sum_le w y hw hwy
    have a2 := inv_sq_sum w y hw
    have ey := hM y (hw.trans hwy)
    have ew := hM w hw
    rw [abs_le] at ey ew
    have hwl : Real.log w ≤ w := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have i1 : 1 / w ≤ 1 / Real.log w := one_div_le_one_div_of_le hlw0 hwl
    have i2 : 8 / w ≤ 8 / Real.log w := div_le_div_of_nonneg_left (by norm_num) hlw0 hwl
    have i3 : K / Real.log y ≤ K / Real.log w := div_le_div_of_nonneg_left hK hlw0 hly
    have hll : Real.log (Real.log y / Real.log w) = Real.log (Real.log y) - Real.log (Real.log w) :=
      Real.log_div hly0.ne' hlw0.ne'
    have : c / Real.log w = 2 * (K / Real.log w) + 1 / Real.log w + 8 / Real.log w := by
      rw [hc]; field_simp; ring
    linarith
  have hprod : ∏ p ∈ F, (1 - 1 / (p : ℝ))⁻¹ ≤ (Real.log y / Real.log w) * Real.exp (c / Real.log w) := by
    calc ∏ p ∈ F, (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ p ∈ F, Real.exp (1 / ((p : ℝ) - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp
            simp only [hF, mem_filter] at hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
            have : 0 < 1 - 1 / (p : ℝ) := by
              rw [sub_pos, div_lt_one (by linarith)]; linarith
            positivity
          · intro p hp
            simp only [hF, mem_filter] at hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
            have hne : (p : ℝ) - 1 ≠ 0 := by linarith
            have hne' : (p : ℝ) ≠ 0 := by linarith
            have : (1 - 1 / (p : ℝ))⁻¹ = 1 / ((p : ℝ) - 1) + 1 := by
              field_simp; ring
            rw [this]; exact Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ F, 1 / ((p : ℝ) - 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.log (Real.log y / Real.log w) + c / Real.log w) := Real.exp_le_exp.mpr hsum
      _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity)]
  have hp0 : 0 ≤ ∏ p ∈ F, (1 - 1 / (p : ℝ))⁻¹ := by
    apply prod_nonneg; intro p hp
    simp only [hF, mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
    have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    positivity
  have ht0 : 0 ≤ 2 * c / Real.log w := by positivity
  have htT : 2 * c / Real.log w ≤ T := div_le_div_of_nonneg_left (by positivity) hl2 hlw
  have hexp : Real.exp (2 * c / Real.log w) ≤ 1 + 2 * c * Real.exp T / Real.log w := by
    have := exp_le_one_add _ ht0
    have h2 : 2 * c / Real.log w * Real.exp (2 * c / Real.log w) ≤ 2 * c / Real.log w * Real.exp T :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htT) ht0
    have h3 : 2 * c / Real.log w * Real.exp T = 2 * c * Real.exp T / Real.log w := by ring
    linarith
  rw [prod_pow]
  calc (∏ p ∈ F, (1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤ ((Real.log y / Real.log w) * Real.exp (c / Real.log w)) ^ 2 :=
        pow_le_pow_left₀ hp0 hprod 2
    _ = (Real.log y / Real.log w) ^ 2 * Real.exp (2 * c / Real.log w) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- `∏_{p < z} (1 + 12/p) ≤ e^{12(B + K/log 2)} (log z)^{12}`. -/
lemma prod_twelve (B K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
        ≤ K / Real.log x) (z : ℝ) (hz : 2 ≤ z) :
    ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 + 12 / (p : ℝ)) ≤
      Real.exp (12 * (B + K / Real.log 2)) * Real.log z ^ 12 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlz : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
  have hs : ∑ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 / p : ℝ) ≤
      Real.log (Real.log z) + (B + K / Real.log 2) := by
    have e := hM z hz
    rw [abs_le] at e
    have : ∑ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 / p : ℝ) ≤
        ∑ p ∈ Finset.Icc 0 ⌊z⌋₊ with p.Prime, (1 / p : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter, mem_range, mem_Icc] at hp ⊢
        exact ⟨⟨Nat.zero_le _, Nat.le_floor ((Nat.lt_ceil).mp hp.1).le⟩, hp.2⟩
      · intros; positivity
    have : K / Real.log z ≤ K / Real.log 2 := div_le_div_of_nonneg_left hK hl2 hlz
    linarith
  calc _ ≤ ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, Real.exp (12 * (1 / (p : ℝ))) := by
        apply Finset.prod_le_prod
        · intros; positivity
        · intro p _
          have := Real.add_one_le_exp (12 * (1 / (p : ℝ)))
          rw [mul_one_div] at this ⊢; linarith
    _ = Real.exp (12 * ∑ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 / p : ℝ)) := by
        rw [← Real.exp_sum, mul_sum]
    _ ≤ Real.exp (12 * (Real.log (Real.log z) + (B + K / Real.log 2))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
        have hlz0 : 0 < Real.log z := by linarith
        rw [mul_add, Real.exp_add, show (12 : ℝ) * Real.log (Real.log z) =
          ((12 : ℕ) : ℝ) * Real.log (Real.log z) by norm_num, ← Real.log_pow,
          Real.exp_log (pow_pos hlz0 12)]
        ring



lemma tau_sqfree (d : ℕ) (hd : Squarefree d) : (d.divisors.card : ℝ) = 2 ^ d.primeFactors.card := by
  rw [Nat.card_divisors hd.ne_zero]
  have : ∀ p ∈ d.primeFactors, d.factorization p + 1 = 2 := by
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
  rw [prod_congr rfl this, prod_const]; push_cast; ring

lemma sqfree_sum (z : ℝ) (D : ℕ) :
    ∑ d ∈ (Icc 1 D).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
      (12 : ℝ) ^ d.primeFactors.card / d ≤
      ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 + 12 / (p : ℝ)) := by
  set S := (Icc 1 D).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z) with hS
  set P := (range ⌈z⌉₊).filter Nat.Prime with hP
  rw [prod_one_add]
  have hterm : ∀ d ∈ S, (12 : ℝ) ^ d.primeFactors.card / d = ∏ p ∈ d.primeFactors, (12 / (p : ℝ)) := by
    intro d hd
    simp only [hS, mem_filter] at hd
    rw [prod_div_distrib, prod_const]
    congr 1
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd.2.1]
    push_cast; rfl
  rw [sum_congr rfl hterm]
  have hinj : Set.InjOn (fun d : ℕ => d.primeFactors) S := by
    intro a ha b hb hab
    simp only [hS, coe_filter, Set.mem_ofPred_eq] at ha hb
    rw [← Nat.prod_primeFactors_of_squarefree ha.2.1, ← Nat.prod_primeFactors_of_squarefree hb.2.1]
    simp only at hab; rw [hab]
  rw [← sum_image (f := fun t : Finset ℕ => ∏ p ∈ t, (12 / (p : ℝ))) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    simp only [mem_image] at ht
    obtain ⟨d, hd, rfl⟩ := ht
    simp only [hS, mem_filter] at hd
    rw [mem_powerset]
    intro p hp
    simp only [hP, mem_filter, mem_range]
    exact ⟨Nat.lt_ceil.mpr (hd.2.2 p hp), Nat.prime_of_mem_primeFactors hp⟩
  · intros; apply prod_nonneg; intros; positivity

/-- Remainder sums. -/
lemma rem_bound (z x C : ℝ) (D : ℝ) (hD : 1 ≤ D) (hx : 0 ≤ x) (hC : 0 ≤ C) (E : ℕ → ℝ)
    (hE : ∀ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
      |E d| ≤ C * (d.divisors.card : ℝ) ^ 2 * Real.sqrt (x / d)) :
    ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
      3 ^ d.primeFactors.card * |E d| ≤
      C * Real.sqrt (x * D) * ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 + 12 / (p : ℝ)) := by
  have hD0 : 0 ≤ D := by linarith
  calc _ ≤ ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
        C * Real.sqrt (x * D) * ((12 : ℝ) ^ d.primeFactors.card / d) := by
        apply sum_le_sum
        intro d hd
        have hE' := hE d hd
        simp only [mem_filter, mem_Icc] at hd
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1.1
        have hdD : (d : ℝ) ≤ D := (Nat.le_floor_iff hD0).mp hd.1.2
        rw [tau_sqfree d hd.2.1] at hE'
        have hsq : Real.sqrt (x / d) ≤ Real.sqrt (x * D) / d := by
          rw [le_div_iff₀ (by linarith)]
          have h1 : Real.sqrt (x / d) * d = Real.sqrt (x * d) := by
            rw [show x * d = (x / d) * d ^ 2 by field_simp]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
          rw [h1]
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdD hx)
        calc (3 : ℝ) ^ d.primeFactors.card * |E d|
            ≤ 3 ^ d.primeFactors.card * (C * ((2 : ℝ) ^ d.primeFactors.card) ^ 2 * Real.sqrt (x / d)) :=
              mul_le_mul_of_nonneg_left hE' (by positivity)
          _ ≤ 3 ^ d.primeFactors.card * (C * ((2 : ℝ) ^ d.primeFactors.card) ^ 2 * (Real.sqrt (x * D) / d)) := by
              gcongr
          _ = _ := by
              rw [← pow_mul, mul_comm d.primeFactors.card 2, pow_mul]
              rw [show (12 : ℝ) ^ d.primeFactors.card = 3 ^ d.primeFactors.card * (2 ^ 2) ^ d.primeFactors.card by
                rw [← mul_pow]; norm_num]
              ring
    _ = C * Real.sqrt (x * D) * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
        ((12 : ℝ) ^ d.primeFactors.card / d) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqfree_sum z _) (by positivity)


/-- Buchstab-type decomposition of the sifted sum. -/
lemma decomp (q : ℕ) (ψ : ℕ → ℝ) (hmul : ∀ m n, ψ (m * n) = ψ m * ψ n) (h1 : ψ 1 = 1)
    (hb : ∀ n, -1 ≤ ψ n ∧ ψ n ≤ 1) (z X : ℝ) (Y : ℕ) (b : ℕ → ℕ)
    (hzX : ∀ p : ℕ, p.Prime → (p : ℝ) ≠ z)
    (hY : ∀ p : ℕ, (p : ℝ) ^ 2 ≤ X → p ≤ Y)
    (hbp : ∀ p : ℕ, p.Prime → z < p → p * b p ≡ 1 [MOD q])
    (hno : ∀ p : ℕ, p.Prime → q ∣ p - 1 → X < p) :
    ∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p),
        (if n ≡ 1 [MOD q] then ∑ e ∈ n.divisors, ψ e else 0) ≤
      1 + ∑ p₁ ∈ (Iic Y).filter (fun p : ℕ => p.Prime ∧ z < p),
        (1 + ψ p₁) * ∑ m ∈ (Icc 1 ⌊X / p₁⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p),
          (if m ≡ b p₁ [MOD q] then ∑ e ∈ m.divisors, ψ e else 0) +
      ∑ p ∈ (Icc 1 ⌊X⌋₊).filter (fun p : ℕ => p.Prime ∧ z ≤ p),
        ∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => p ^ 2 ∣ n), (n.divisors.card : ℝ) := by
  set S := (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p) with hS
  set P1 := (Iic Y).filter (fun p : ℕ => p.Prime ∧ z < p) with hP1
  set P2 := (Icc 1 ⌊X⌋₊).filter (fun p : ℕ => p.Prime ∧ z ≤ p) with hP2
  have r0 := r_nonneg ψ hmul h1 hb
  have hpsi : ∀ p, 0 ≤ 1 + ψ p := fun p => by linarith [(hb p).1]
  -- the terms
  set t : ℕ → ℕ → ℝ := fun n p₁ => if p₁ ∣ n then (1 + ψ p₁) *
      (if n / p₁ ≡ b p₁ [MOD q] then ∑ e ∈ (n / p₁).divisors, ψ e else 0) else 0 with ht
  have ht0 : ∀ n p₁, 0 ≤ t n p₁ := by
    intro n p₁; simp only [ht]; split_ifs <;> first | exact le_refl 0 | (apply mul_nonneg (hpsi _)); first | exact r0 _ | exact le_refl 0
  have hX0 : 0 ≤ X ∨ X < 0 := le_or_gt 0 X
  -- pointwise bound
  have hpt : ∀ n ∈ S, (if n ≡ 1 [MOD q] then ∑ e ∈ n.divisors, ψ e else 0) ≤
      (if n = 1 then 1 else 0) + ∑ p₁ ∈ P1, t n p₁ +
        ∑ p ∈ P2, (if p ^ 2 ∣ n then (n.divisors.card : ℝ) else 0) := by
    intro n hn
    have hn' := hn
    simp only [hS, mem_filter, mem_Icc] at hn'
    obtain ⟨⟨hn1, hnX⟩, hnz⟩ := hn'
    have hA : 0 ≤ ∑ p₁ ∈ P1, t n p₁ := sum_nonneg fun _ _ => ht0 _ _
    have hB : 0 ≤ ∑ p ∈ P2, (if p ^ 2 ∣ n then (n.divisors.card : ℝ) else 0) :=
      sum_nonneg fun _ _ => by split_ifs <;> positivity
    by_cases hmod : n ≡ 1 [MOD q]
    · rw [if_pos hmod]
      by_cases hn1' : n = 1
      · subst hn1'
        have e : ∑ e ∈ (1 : ℕ).divisors, ψ e = 1 := by rw [Nat.divisors_one, sum_singleton, h1]
        rw [if_pos rfl, e]; linarith
      rw [if_neg hn1', zero_add]
      obtain ⟨p, hp⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
      have hpp : p.Prime := hp ▸ Nat.minFac_prime hn1'
      have hpn : p ∣ n := hp ▸ Nat.minFac_dvd n
      have hzp : z ≤ p := hnz p hpp hpn
      have hnXr : (n : ℝ) ≤ X := by
        have := Nat.floor_le_of_le (le_refl (⌊X⌋₊ : ℝ)); 
        rcases hX0 with hX0 | hX0
        · exact (Nat.cast_le.mpr hnX).trans (Nat.floor_le hX0)
        · exfalso; rw [Nat.floor_of_nonpos hX0.le] at hnX; omega
      by_cases hnp : n.Prime
      · exfalso
        have : q ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).mp hmod.symm
        have := hno n hnp this
        linarith
      obtain ⟨m, hm⟩ := hpn
      have hm1 : m ≠ 1 := by rintro rfl; rw [mul_one] at hm; exact hnp (hm ▸ hpp)
      have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; omega
      have hmdiv : n / p = m := by rw [hm, Nat.mul_div_cancel_left _ hpp.pos]
      by_cases hpm : p ∣ m
      · -- p² ∣ n
        have hp2 : p ^ 2 ∣ n := by rw [hm, pow_two]; exact Nat.mul_dvd_mul_left p hpm
        have hpP2 : p ∈ P2 := by
          simp only [hP2, mem_filter, mem_Icc]
          exact ⟨⟨hpp.one_lt.le, (hp ▸ Nat.minFac_le (by omega)).trans hnX⟩, hpp, hzp⟩
        have := single_le_sum (f := fun p => if p ^ 2 ∣ n then (n.divisors.card : ℝ) else 0)
          (fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl) hpP2
        rw [if_pos hp2] at this
        have := r_le_tau ψ hb n
        linarith
      · have hr : ∑ e ∈ n.divisors, ψ e = (1 + ψ p) * ∑ e ∈ m.divisors, ψ e := by
          rw [hm]; exact r_prime_mul ψ hmul h1 p m hpp hpm
        have hzp' : z < p := lt_of_le_of_ne hzp (hzX p hpp).symm
        have hpm' : p ≤ m := by
          have h2 : m.minFac ∣ n := hm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd m) p
          have h3 : p ≤ m.minFac := hp ▸ Nat.minFac_le_of_dvd (Nat.minFac_prime hm1).two_le h2
          exact h3.trans (Nat.minFac_le (by omega))
        have hpP1 : p ∈ P1 := by
          simp only [hP1, mem_filter, mem_Iic]
          refine ⟨hY p ?_, hpp, hzp'⟩
          have : p * p ≤ n := hm ▸ Nat.mul_le_mul_left p hpm'
          have : ((p * p : ℕ) : ℝ) ≤ n := by exact_mod_cast this
          push_cast at this; nlinarith
        have hmb : m ≡ b p [MOD q] := by
          have e1 := hbp p hpp hzp'
          have e2 : p * m ≡ 1 [MOD q] := hm ▸ hmod
          calc m = m * 1 := (mul_one m).symm
            _ ≡ m * (p * b p) [MOD q] := Nat.ModEq.mul_left m e1.symm
            _ = (p * m) * b p := by ring
            _ ≡ 1 * b p [MOD q] := Nat.ModEq.mul_right _ e2
            _ = b p := one_mul _
        have htp : t n p = (1 + ψ p) * ∑ e ∈ m.divisors, ψ e := by
          simp only [ht]; rw [if_pos ⟨m, hm⟩, hmdiv, if_pos hmb]
        have : t n p ≤ ∑ p₁ ∈ P1, t n p₁ := single_le_sum (f := fun p₁ => t n p₁) (fun _ _ => ht0 _ _) hpP1
        linarith
    · rw [if_neg hmod]
      have : (0 : ℝ) ≤ if n = 1 then 1 else 0 := by split_ifs <;> norm_num
      linarith
  calc _ ≤ ∑ n ∈ S, ((if n = 1 then (1 : ℝ) else 0) + ∑ p₁ ∈ P1, t n p₁ +
        ∑ p ∈ P2, (if p ^ 2 ∣ n then (n.divisors.card : ℝ) else 0)) := sum_le_sum hpt
    _ = ∑ n ∈ S, (if n = 1 then (1 : ℝ) else 0) + ∑ p₁ ∈ P1, ∑ n ∈ S, t n p₁ +
        ∑ p ∈ P2, ∑ n ∈ S, (if p ^ 2 ∣ n then (n.divisors.card : ℝ) else 0) := by
        rw [sum_add_distrib, sum_add_distrib, sum_comm (s := S) (t := P1), sum_comm (s := S) (t := P2)]
    _ ≤ _ := by
        gcongr with p₁ hp₁ p hp
        · rw [sum_boole]
          have : (S.filter (fun n => n = 1)).card ≤ 1 := by
            apply card_le_one.mpr; intro a ha b hb; simp only [mem_filter] at ha hb; omega
          exact_mod_cast this
        · -- Σ_n t n p₁ ≤ (1+ψ) Σ_m ...
          have hp1 : 0 < p₁ := by
            simp only [hP1, mem_filter] at hp₁; exact hp₁.2.1.pos
          rw [← sum_filter_add_sum_filter_not S (fun n => p₁ ∣ n)]
          have hz : ∑ n ∈ S.filter (fun n => ¬ p₁ ∣ n), t n p₁ = 0 := by
            apply sum_eq_zero; intro n hn; simp only [mem_filter] at hn; simp only [ht, if_neg hn.2]
          rw [hz, add_zero]
          have he : ∀ n ∈ S.filter (fun n => p₁ ∣ n), t n p₁ = (1 + ψ p₁) *
              (fun m => if m ≡ b p₁ [MOD q] then ∑ e ∈ m.divisors, ψ e else 0) (n / p₁) := by
            intro n hn; simp only [mem_filter] at hn; simp only [ht, if_pos hn.2]
          rw [sum_congr rfl he, ← mul_sum]
          apply mul_le_mul_of_nonneg_left _ (hpsi _)
          rw [← sum_image (s := S.filter (fun n => p₁ ∣ n)) (g := fun n => n / p₁)
            (f := fun m => if m ≡ b p₁ [MOD q] then ∑ e ∈ m.divisors, ψ e else 0)]
          · apply sum_le_sum_of_subset_of_nonneg
            · intro m hm
              simp only [mem_image, mem_filter, hS, mem_Icc] at hm
              obtain ⟨n, ⟨⟨⟨hn1, hnX⟩, hnz⟩, ⟨k, rfl⟩⟩, rfl⟩ := hm
              rw [Nat.mul_div_cancel_left _ hp1]
              simp only [mem_filter, mem_Icc]
              have hk0 : k ≠ 0 := by rintro rfl; simp at hn1
              refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hk0, ?_⟩, fun p hp hpk => hnz p hp (dvd_mul_of_dvd_right hpk _)⟩
              rcases hX0 with hX0 | hX0
              · apply Nat.le_floor
                rw [le_div_iff₀ (by exact_mod_cast hp1)]
                have : ((p₁ * k : ℕ) : ℝ) ≤ X := (Nat.cast_le.mpr hnX).trans (Nat.floor_le hX0)
                push_cast at this; linarith
              · rw [Nat.floor_of_nonpos hX0.le] at hnX; omega
            · intro m _ _; split_ifs <;> first | exact r0 _ | exact le_refl 0
          · intro a ha c hc hac
            simp only [coe_filter, Set.mem_ofPred_eq] at ha hc
            simp only at hac
            rw [← Nat.div_mul_cancel ha.2, ← Nat.div_mul_cancel hc.2, hac]
        · rw [← sum_filter]
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [mem_filter, hS] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
          · intros; positivity

lemma psi_cop (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (n : ℕ) (hn : n.Coprime q) :
    ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ) else -1 := by
  rw [hψ]; split_ifs <;> rfl

lemma psi_noncop (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (n : ℕ) (hn : ¬ n.Coprime q) : ψ n = 0 := by
  rw [hψ, if_neg (psi_not_cop q H n hn), if_neg hn]

lemma hf_prime (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (hf : ℕ → ℝ)
    (hhf : ∀ d, hf d = ∏ p ∈ d.primeFactors,
      (if p.Coprime q then (1 + ψ p) / p - ψ p / (p : ℝ) ^ 2 else 0)) (p : ℕ) (hp : p.Prime) :
    0 ≤ hf p ∧ hf p < 1 ∧ (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 - hf p := by
  rw [hhf, Nat.Prime.primeFactors hp, prod_singleton]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  by_cases hc : p.Coprime q
  · rw [if_pos hc, psi_cop q H ψ hψ p hc]
    have hp0 : (0 : ℝ) < p := by linarith
    split_ifs
    · refine ⟨?_, ?_, ?_⟩
      · rw [div_sub_div _ _ hp0.ne' (by positivity)]; apply div_nonneg <;> nlinarith
      · rw [div_sub_div _ _ hp0.ne' (by positivity), div_lt_one (by positivity)]; nlinarith
      · apply le_of_eq; field_simp; ring
    · have e : (1 + -1 : ℝ) / p - -1 / (p : ℝ) ^ 2 = 1 / (p : ℝ) ^ 2 := by ring
      rw [e]
      refine ⟨by positivity, by rw [div_lt_one (by positivity)]; nlinarith, ?_⟩
      rw [sub_sq, div_pow, one_pow, mul_one]
      have : 0 ≤ 2 * (1 / (p : ℝ)) - 2 * (1 / (p : ℝ) ^ 2) := by
        rw [show 2 * (1 / (p : ℝ)) - 2 * (1 / (p : ℝ) ^ 2) = 2 * (p - 1) / p ^ 2 by field_simp]
        apply div_nonneg <;> nlinarith
      nlinarith
  · rw [if_neg hc]
    refine ⟨le_refl 0, by norm_num, ?_⟩
    have h1 : 0 ≤ 1 - 1 / (p : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have h2 : 1 - 1 / (p : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    rw [sub_zero]; nlinarith

lemma hf_inv_le (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (hf : ℕ → ℝ)
    (hhf : ∀ d, hf d = ∏ p ∈ d.primeFactors,
      (if p.Coprime q then (1 + ψ p) / p - ψ p / (p : ℝ) ^ 2 else 0)) (p : ℕ) (hp : p.Prime) :
    (1 - hf p)⁻¹ ≤ ((1 - 1 / (p : ℝ))⁻¹) ^ 2 := by
  obtain ⟨_, h2, h3⟩ := hf_prime q H ψ hψ hf hhf p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [inv_pow]
  exact inv_anti₀ (by positivity) h3

lemma sieve_input (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (hf : ℕ → ℝ)
    (hhf : ∀ d, hf d = ∏ p ∈ d.primeFactors,
      (if p.Coprime q then (1 + ψ p) / p - ψ p / (p : ℝ) ^ 2 else 0)) (K' : ℝ)
    (hprod : ∀ w y : ℝ, 2 ≤ w → w ≤ y →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), ((1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤
        (Real.log y / Real.log w) ^ 2 * (1 + K' / Real.log w)) (z : ℝ) :
    (∀ p : ℕ, p.Prime → 0 ≤ hf p ∧ hf p < 1) ∧
    (∀ d : ℕ, Squarefree d → hf d = ∏ p ∈ d.primeFactors, hf p) ∧
    (∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - hf p)⁻¹ ≤
        (Real.log y / Real.log w) ^ 2 * (1 + K' / Real.log w)) := by
  refine ⟨fun p hp => ⟨(hf_prime q H ψ hψ hf hhf p hp).1, (hf_prime q H ψ hψ hf hhf p hp).2.1⟩,
    fun d _ => ?_, fun w y hw hwy _ => ?_⟩
  · rw [hhf]; apply prod_congr rfl; intro p hp
    rw [hhf, Nat.Prime.primeFactors (Nat.prime_of_mem_primeFactors hp), prod_singleton]
  · refine le_trans ?_ (hprod w y hw hwy)
    apply Finset.prod_le_prod
    · intro p hp; simp only [mem_filter] at hp
      have := (hf_prime q H ψ hψ hf hhf p hp.2.1).2.1
      have : 0 < 1 - hf p := by linarith
      positivity
    · intro p hp; simp only [mem_filter] at hp
      exact hf_inv_le q H ψ hψ hf hhf p hp.2.1

lemma V_lower (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (hf : ℕ → ℝ)
    (hhf : ∀ d, hf d = ∏ p ∈ d.primeFactors,
      (if p.Coprime q then (1 + ψ p) / p - ψ p / (p : ℝ) ^ 2 else 0)) (K' : ℝ) (hK' : 0 ≤ K')
    (hprod : ∀ w y : ℝ, 2 ≤ w → w ≤ y →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), ((1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤
        (Real.log y / Real.log w) ^ 2 * (1 + K' / Real.log w)) (z : ℝ) (hz : 2 ≤ z) :
    Real.log 2 ^ 2 / (1 + K' / Real.log 2) / Real.log z ^ 2 ≤
      ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - hf p) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hF : (range ⌈z⌉₊).filter Nat.Prime = (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) ≤ p) := by
    apply filter_congr; intro p _
    constructor
    · intro hp; exact ⟨hp, by exact_mod_cast hp.two_le⟩
    · intro h; exact h.1
  have hP := hprod 2 z (le_refl 2) hz
  rw [← hF] at hP
  have hpos : ∀ p ∈ (range ⌈z⌉₊).filter Nat.Prime, 0 < 1 - 1 / (p : ℝ) := by
    intro p hp; simp only [mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h1 : ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) ^ 2 ≤
      ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - hf p) := by
    apply Finset.prod_le_prod
    · intros; positivity
    · intro p hp; simp only [mem_filter] at hp
      exact (hf_prime q H ψ hψ hf hhf p hp.2).2.2
  refine le_trans ?_ h1
  have h2 : ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) ^ 2 =
      (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, ((1 - 1 / (p : ℝ))⁻¹) ^ 2)⁻¹ := by
    rw [← prod_inv_distrib]; apply prod_congr rfl; intro p _; rw [inv_pow, inv_inv]
  rw [h2]
  have h3 : 0 < ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, ((1 - 1 / (p : ℝ))⁻¹) ^ 2 := by
    apply prod_pos; intro p hp; have := hpos p hp; positivity
  have e : Real.log 2 ^ 2 / (1 + K' / Real.log 2) / Real.log z ^ 2 =
      ((Real.log z / Real.log 2) ^ 2 * (1 + K' / Real.log 2))⁻¹ := by
    field_simp
  rw [e]
  exact inv_anti₀ h3 hP

lemma psi_mod (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (m n : ℕ) (hmn : m ≡ n [MOD q]) : ψ m = ψ n := by
  have e : ((m : ℕ) : ZMod q) = n := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmn
  have g : m.Coprime q ↔ n.Coprime q := by
    unfold Nat.Coprime; rw [Nat.ModEq.gcd_eq hmn]
  rw [hψ, hψ n, e]
  simp only [g]

lemma psi_sq (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (n : ℕ) (hn : n.Coprime q) : ψ n ^ 2 = 1 := by
  rw [psi_cop q H ψ hψ n hn]; split_ifs <;> norm_num

lemma psi_inv (q : ℕ) (H : Subgroup (ZMod q)ˣ) (hH : H.index = 2) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (p b : ℕ) (hp : p.Coprime q) (hpb : p * b ≡ 1 [MOD q]) :
    ψ b = ψ p ∧ b.Coprime q := by
  have hpb' : (p * b).Coprime q := by
    unfold Nat.Coprime; rw [Nat.ModEq.gcd_eq hpb]; simp
  refine ⟨?_, Nat.Coprime.coprime_mul_left hpb'⟩
  have h1 : ψ p * ψ b = 1 := by
    rw [← psi_mul q H hH ψ hψ, psi_mod q H ψ hψ _ _ hpb, psi_one q H ψ hψ]
  have h2 := psi_sq q H ψ hψ p hp
  calc ψ b = ψ b * ψ p ^ 2 := by rw [h2, mul_one]
    _ = ψ p * (ψ p * ψ b) := by ring
    _ = ψ p := by rw [h1, mul_one]

lemma rem_input (q : ℕ) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0) (hf : ℕ → ℝ)
    (hhf : ∀ d, hf d = ∏ p ∈ d.primeFactors,
      (if p.Coprime q then (1 + ψ p) / p - ψ p / (p : ℝ) ^ 2 else 0))
    (L C x : ℝ) (a : ℕ) (ha : a.Coprime q)
    (hH1 : ∀ d : ℕ, Squarefree d → d.Coprime q → (d : ℝ) ≤ x →
      |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n ∧ n ≡ a [MOD q]),
          ∑ e ∈ n.divisors, (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = e then (1 : ℝ)
            else if e.Coprime q then -1 else 0)) -
        (1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = a then (1 : ℝ) else -1)) *
          (∏ p ∈ d.primeFactors,
            ((1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1)) / p -
              (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1) / (p : ℝ) ^ 2)) *
          L * x / q| ≤
        C * (d.divisors.card : ℝ) ^ 2 * Real.sqrt (x / d))
    (Xa : ℝ) (hXa : Xa = (1 + ψ a) * L * x / q)
    (d : ℕ) (hd : Squarefree d) (hdx : (d : ℝ) ≤ x) :
    |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n),
        (if n ≡ a [MOD q] then ∑ e ∈ n.divisors, ψ e else 0)) - Xa * hf d| ≤
      max C 0 * (d.divisors.card : ℝ) ^ 2 * Real.sqrt (x / d) := by
  subst hXa
  have hsum : (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n),
      (if n ≡ a [MOD q] then ∑ e ∈ n.divisors, ψ e else 0)) =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n ∧ n ≡ a [MOD q]), ∑ e ∈ n.divisors, ψ e := by
    rw [← sum_filter, filter_filter]
  rw [hsum]
  by_cases hdc : d.Coprime q
  · have h := hH1 d hd hdc hdx
    have hr : ∀ n : ℕ, ∑ e ∈ n.divisors, ψ e = ∑ e ∈ n.divisors, (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = e then (1 : ℝ)
            else if e.Coprime q then -1 else 0) := fun n => sum_congr rfl fun e _ => hψ e
    simp only [hr]
    rw [psi_cop q H ψ hψ a ha]
    have hfd : hf d = ∏ p ∈ d.primeFactors,
            ((1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1)) / p -
              (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1) / (p : ℝ) ^ 2) := by
      rw [hhf]; apply prod_congr rfl; intro p hp
      have hpc : p.Coprime q := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hdc
      rw [if_pos hpc, psi_cop q H ψ hψ p hpc]
    rw [hfd]
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · congr 2; ring
    · apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · obtain ⟨p, hp, hpd, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hdc
    have h0 : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n ∧ n ≡ a [MOD q]), ∑ e ∈ n.divisors, ψ e = 0 := by
      apply sum_eq_zero
      intro n hn
      exfalso
      simp only [mem_filter] at hn
      have hpn : p ∣ n := hpd.trans hn.2.1
      have hmod : n ≡ a [MOD p] := Nat.ModEq.of_dvd hpq hn.2.2
      have hpa : p ∣ a := (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mp hpn
      have h1 : p ∣ 1 := by have := Nat.dvd_gcd hpa hpq; rwa [ha] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    have hf0 : hf d = 0 := by
      rw [hhf]; apply prod_eq_zero (i := p)
      · exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne_zero⟩
      · rw [if_neg]; rw [Nat.Prime.coprime_iff_not_dvd hp]; exact not_not.mpr hpq
    rw [h0, hf0]
    simp only [mul_zero, sub_zero, abs_zero]
    have : 0 ≤ max C 0 := le_max_right _ _
    positivity

lemma E2_bound (X z : ℝ) (hz : 2 ≤ z) (hX : 1 ≤ X) :
    ∑ p ∈ (Icc 1 ⌊X⌋₊).filter (fun p : ℕ => p.Prime ∧ z ≤ p),
        ∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => p ^ 2 ∣ n), (n.divisors.card : ℝ) ≤
      6 * X * (1 + Real.log X) / z := by
  have hN : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hN1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hlN : Real.log ⌊X⌋₊ ≤ Real.log X := Real.log_le_log (by exact_mod_cast hN1) hN
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hc1 : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc _ ≤ ∑ p ∈ (Icc 1 ⌊X⌋₊).filter (fun p : ℕ => p.Prime ∧ z ≤ p),
        3 * X * (1 + Real.log X) * ((p : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum; intro p hp; simp only [mem_filter] at hp
        refine (tau_sum_sq _ p hp.2.1).trans ?_
        have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by have := hp.2.1.pos; positivity
        rw [div_eq_mul_inv]
        have : 3 * (⌊X⌋₊ : ℝ) * (p ^ 2 : ℝ)⁻¹ * (1 + Real.log ⌊X⌋₊) ≤
            3 * X * (p ^ 2 : ℝ)⁻¹ * (1 + Real.log X) := by
          gcongr
        nlinarith [this]
    _ = 3 * X * (1 + Real.log X) * ∑ p ∈ (Icc 1 ⌊X⌋₊).filter (fun p : ℕ => p.Prime ∧ z ≤ p),
        ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
    _ ≤ 3 * X * (1 + Real.log X) * ∑ i ∈ Ioo (⌈z⌉₊ - 1) (⌊X⌋₊ + 1), ((i : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [mem_filter, mem_Icc, mem_Ioo] at hp ⊢
          have : ⌈z⌉₊ ≤ p := Nat.ceil_le.mpr hp.2.2
          omega
        · intros; positivity
    _ ≤ 3 * X * (1 + Real.log X) * (2 / (((⌈z⌉₊ - 1 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) (by positivity)
    _ ≤ 3 * X * (1 + Real.log X) * (2 / z) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Nat.cast_sub hc1]; push_cast
        apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
        have := Nat.le_ceil z; linarith
    _ = _ := by ring

lemma prime_ne_z (q p : ℕ) (hq : 2 ≤ q) (hp : p.Prime) : (p : ℝ) ≠ (q : ℝ) ^ ((125 : ℝ) / 3) := by
  intro h
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have h3 : ((p ^ 3 : ℕ) : ℝ) = ((q ^ 125 : ℕ) : ℝ) := by
    push_cast
    rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
  have h3' : p ^ 3 = q ^ 125 := by exact_mod_cast h3
  have hpq : p ∣ q := hp.dvd_of_dvd_pow (h3' ▸ dvd_pow_self p (by norm_num) : p ∣ q ^ 125)
  have hle : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hpq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have : (q : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (q : ℝ) ^ ((125 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_natCast] at this
  nlinarith

lemma mert_block (B0 K : ℝ) (hK : 0 ≤ K)
    (hMert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B0|
        ≤ K / Real.log x)
    (q : ℕ) (a a' : ℝ) (hq : 2 ≤ q) (ha : 1 ≤ a) (haa : a ≤ a') :
    ∑ p ∈ (Iic ⌊(q : ℝ) ^ a'⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ a < p), (1 / (p : ℝ)) ≤
      Real.log (a' / a) + 2 * K / (a * Real.log q) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hxa : (2 : ℝ) ≤ (q : ℝ) ^ a := by
    calc (2 : ℝ) ≤ q := hqR
      _ = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (q : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
  have hxa' : (2 : ℝ) ≤ (q : ℝ) ^ a' :=
    hxa.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) haa)
  have hloga : Real.log ((q : ℝ) ^ a) = a * Real.log q := Real.log_rpow hq0 a
  have hloga' : Real.log ((q : ℝ) ^ a') = a' * Real.log q := Real.log_rpow hq0 a'
  have h1 := hMert _ hxa
  have h2 := hMert _ hxa'
  rw [abs_le] at h1 h2
  have hsplit : ∑ p ∈ (Iic ⌊(q : ℝ) ^ a'⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ a < p),
      (1 / (p : ℝ)) + ∑ p ∈ Finset.Icc 0 ⌊(q : ℝ) ^ a⌋₊ with p.Prime, (1 / p : ℝ) ≤
      ∑ p ∈ Finset.Icc 0 ⌊(q : ℝ) ^ a'⌋₊ with p.Prime, (1 / p : ℝ) := by
    rw [← sum_union]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [mem_union, mem_filter, mem_filter, mem_Iic, mem_Icc] at hp
        rw [mem_filter, mem_Icc]
        rcases hp with ⟨h, hpp, _⟩ | ⟨⟨_, h⟩, hpp⟩
        · exact ⟨⟨Nat.zero_le _, h⟩, hpp⟩
        · exact ⟨⟨Nat.zero_le _, h.trans (Nat.floor_le_floor
            (Real.rpow_le_rpow_of_exponent_le (by linarith) haa))⟩, hpp⟩
      · intros; positivity
    · rw [disjoint_left]
      intro p hp hp'
      rw [mem_filter] at hp hp'
      have := (mem_Icc.mp hp'.1).2
      have h3 : (p : ℝ) ≤ (q : ℝ) ^ a :=
        le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
      linarith [hp.2.2]
  have hll : Real.log (Real.log ((q : ℝ) ^ a')) - Real.log (Real.log ((q : ℝ) ^ a)) =
      Real.log (a' / a) := by
    rw [hloga, hloga', Real.log_mul (by linarith) hlq.ne', Real.log_mul (by linarith) hlq.ne',
      Real.log_div (by linarith) (by linarith)]; ring
  have hK1 : K / Real.log ((q : ℝ) ^ a') ≤ K / (a * Real.log q) := by
    rw [hloga']; apply div_le_div_of_nonneg_left hK (by positivity)
    exact mul_le_mul_of_nonneg_right haa hlq.le
  have hK2 : K / Real.log ((q : ℝ) ^ a) = K / (a * Real.log q) := by rw [hloga]
  have e2 : 2 * K / (a * Real.log q) = K / (a * Real.log q) + K / (a * Real.log q) := by ring
  linarith

lemma light_sum (q : ℕ) (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ) (ψ : ℕ → ℝ)
    (hψ : ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0)
    (hlight : (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p ∧
          ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p), (1 / p : ℝ)) <
      (249 / 2000 : ℝ) * (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p ∧ p.Coprime q), (1 / p : ℝ)))
    (hC : (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p), (1 / p : ℝ)) ≤ Real.log 8 + 1 / 1000) :
    ∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p), (1 + ψ p) / p ≤ 13 / 25 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hcop : ∀ p : ℕ, p.Prime → (q : ℝ) ^ ((125 : ℝ) / 3) < p → p.Coprime q := by
    intro p hp hlt
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hd
    have : (q : ℝ) ≤ (q : ℝ) ^ ((125 : ℝ) / 3) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hq1 (show (1 : ℝ) ≤ 125 / 3 by norm_num)
    linarith
  have e1 : ∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p), (1 + ψ p) / p =
      2 * ∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p ∧
          ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p), (1 / p : ℝ) := by
    rw [mul_sum, sum_filter, sum_filter]
    apply sum_congr rfl; intro p _
    by_cases h1 : p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p
    · rw [if_pos h1, psi_cop q H ψ hψ p (hcop p h1.1 h1.2)]
      by_cases h2 : ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p
      · rw [if_pos h2, if_pos ⟨h1.1, h1.2, h2⟩]; ring
      · rw [if_neg h2, if_neg (fun h => h2 h.2.2)]; ring
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
  have e2 : (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p ∧ p.Coprime q), (1 / p : ℝ)) ≤
      (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p), (1 / p : ℝ)) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    · intros; positivity
  have hl8 : Real.log 8 < 2.0795 := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    rw [this]; have := Real.log_two_lt_d9; linarith
  rw [e1]
  nlinarith

lemma final_contra (L X V Q sQ T Pi G Cp c v₀ lX z XA SA SP RA E₂ : ℝ)
    (hc : 0 < c) (hv : 0 < v₀) (hX : 0 < X) (hQ : 0 < Q) (hsQ : 0 < sQ) (hlX : 1 ≤ lX) (hCp : 0 ≤ Cp)
    (hG : 0 ≤ G) (hPi0 : 0 ≤ Pi) (hz : 0 < z)
    (hT : T = Q * sQ * lX ^ 20)
    (hXA : XA = 2 * L * X / Q)
    (hlow : 99 / 100 * XA * V - 2 * RA ≤ SA)
    (hRA : RA ≤ Cp * (X / T) * Pi)
    (hdec : SA ≤ 1 + SP + E₂)
    (hSP : SP ≤ (7 / 2 * (L * X * V / Q) + 2 * Cp * (X / T) * Pi) * (13 / 25))
    (hE : E₂ ≤ 6 * X * (1 + lX) / z)
    (hPi : Pi ≤ G * lX ^ 12)
    (hL : c / sQ ≤ L) (hV : 256 * v₀ / lX ^ 2 ≤ V)
    (s1 : 1 ≤ (256 * c * v₀ / 25) * (X / (Q * sQ)) / lX ^ 2)
    (s2 : 76 / 25 * Cp * G ≤ (256 * c * v₀ / 25) * lX ^ 6)
    (s3 : 6 * X * (1 + lX) / z ≤ (256 * c * v₀ / 25) * (X / (Q * sQ)) / lX ^ 2) : False := by
  set W := X / (Q * sQ) with hW
  have hW0 : 0 < W := by positivity
  have hlX0 : 0 < lX := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hT0 : 0 < T := by rw [hT]; positivity
  -- main term
  have hM : 256 * c * v₀ * W / lX ^ 2 ≤ L * X * V / Q := by
    have e : 256 * c * v₀ * W / lX ^ 2 = (c / sQ) * X * (256 * v₀ / lX ^ 2) / Q := by
      rw [hW]; field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ hQ.le
    apply mul_le_mul (mul_le_mul_of_nonneg_right hL hX.le) hV (by positivity) (by positivity)
  -- remainder
  have hR : Cp * (X / T) * Pi ≤ Cp * G * W / lX ^ 8 := by
    have e : Cp * G * W / lX ^ 8 = Cp * (X / T) * (G * lX ^ 12) := by
      rw [hW, hT]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hPi (by positivity)
  have hR2 : 76 / 25 * (Cp * G * W / lX ^ 8) ≤ (256 * c * v₀ / 25) * W / lX ^ 2 := by
    have e1 : 76 / 25 * (Cp * G * W / lX ^ 8) = (76 / 25 * Cp * G) * W / lX ^ 8 := by ring
    have e2 : (256 * c * v₀ / 25) * W / lX ^ 2 = ((256 * c * v₀ / 25) * lX ^ 6) * W / lX ^ 8 := by
      field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right s2 hW0.le
  have hLXV : 0 ≤ L * X * V / Q := by positivity
  have key : 4 / 25 * (L * X * V / Q) ≤ 1 + 76 / 25 * (Cp * (X / T) * Pi) + E₂ := by
    have e : 99 / 100 * XA * V = 99 / 50 * (L * X * V / Q) := by rw [hXA]; ring
    nlinarith
  have : 4 / 25 * (256 * c * v₀ * W / lX ^ 2) ≤
      3 * ((256 * c * v₀ / 25) * W / lX ^ 2) := by
    nlinarith
  have hpos : 0 < (256 * c * v₀ / 25) * W / lX ^ 2 := by positivity
  have e : 4 / 25 * (256 * c * v₀ * W / lX ^ 2) = 4 * ((256 * c * v₀ / 25) * W / lX ^ 2) := by ring
  linarith

lemma rpow_u (Q u : ℝ) (hQ : 0 ≤ Q) (hu : u = Q ^ ((1 : ℝ) / 120)) (r : ℝ) (n : ℕ)
    (hrn : r = n / 120) : Q ^ r = u ^ n := by
  rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hQ]; congr 1; rw [hrn]; ring

lemma upow_rpow (u : ℝ) (hu : 0 ≤ u) (n m : ℕ) (r : ℝ) (h : (n : ℝ) * r = m) :
    (u ^ n) ^ r = u ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu, h, Real.rpow_natCast]

lemma big_u (u lX a : ℝ) (hu : 80000 ≤ u) (ha : 0 < a)
    (hua : (4 * 80000 ^ 2 + 48 * 80000 ^ 3) / a ≤ u) (hlX1 : 1 ≤ lX) (hlX : lX ≤ 80000 * u) :
    1 ≤ a * u ^ 79820 / lX ^ 2 ∧ 6 * (1 + lX) * lX ^ 2 ≤ a * u ^ 4820 ∧
      u ^ 360 * lX ^ 40 ≤ u ^ 1000 ∧ 1 ≤ u ^ 360 * lX ^ 40 := by
  have hu1 : 1 ≤ u := by linarith
  have hlX0 : 0 < lX := by linarith
  have hau : 4 * 80000 ^ 2 + 48 * 80000 ^ 3 ≤ a * u := by
    rw [div_le_iff₀ ha] at hua; linarith
  have hpow : ∀ m n : ℕ, m ≤ n → u ^ m ≤ u ^ n := fun m n h => pow_le_pow_right₀ hu1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), one_mul]
    have h1 : lX ^ 2 ≤ 80000 ^ 2 * u ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlX0.le hlX 2
    have h2 : a * u * u ^ 2 ≤ a * u ^ 79820 := by
      rw [mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (hpow 3 79820 (by norm_num)) ha.le
    have h3 : 80000 ^ 2 * u ^ 2 ≤ a * u * u ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  · have h1 : lX ^ 3 ≤ 80000 ^ 3 * u ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlX0.le hlX 3
    have h0 : 6 * (1 + lX) * lX ^ 2 ≤ 12 * lX ^ 3 := by nlinarith
    have h2 : a * u * u ^ 3 ≤ a * u ^ 4820 := by
      rw [mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (hpow 4 4820 (by norm_num)) ha.le
    have h3 : 12 * (80000 ^ 3 * u ^ 3) ≤ a * u * u ^ 3 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  · have h1 : lX ^ 40 ≤ 80000 ^ 40 * u ^ 40 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlX0.le hlX 40
    have h2 : (80000 : ℝ) ^ 40 ≤ u ^ 40 := pow_le_pow_left₀ (by norm_num) hu 40
    have h3 : lX ^ 40 ≤ u ^ 80 := by
      calc lX ^ 40 ≤ 80000 ^ 40 * u ^ 40 := h1
        _ ≤ u ^ 40 * u ^ 40 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = u ^ 80 := by rw [← pow_add]
    calc u ^ 360 * lX ^ 40 ≤ u ^ 360 * u ^ 80 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = u ^ 440 := by rw [← pow_add]
      _ ≤ u ^ 1000 := hpow _ _ (by norm_num)
  · have : 1 ≤ u ^ 360 := one_le_pow₀ hu1
    have : 1 ≤ lX ^ 40 := one_le_pow₀ hlX1
    nlinarith

set_option maxHeartbeats 1000000 in
theorem main_core (h1 :
     ∃ c C : ℝ, 0 < c ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
       ∃ L : ℝ, c / Real.sqrt q ≤ L ∧ ∀ x : ℝ, (q : ℝ) ≤ x → ∀ a d : ℕ, a.Coprime q →
         Squarefree d → d.Coprime q → (d : ℝ) ≤ x →
         |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n ∧ n ≡ a [MOD q]),
             ∑ e ∈ n.divisors, (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = e then (1 : ℝ)
               else if e.Coprime q then -1 else 0)) -
           (1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = a then (1 : ℝ) else -1)) *
             (∏ p ∈ d.primeFactors,
               ((1 + (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1)) / p -
                 (if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p then (1 : ℝ) else -1) / (p : ℝ) ^ 2)) *
             L * x / q| ≤
           C * (d.divisors.card : ℝ) ^ 2 * Real.sqrt (x / d))
    (h2 : H3) (h3 : H4) : OMA.R_Erdos694_erdos_694_R1_H2_R1.H3 := by
  obtain ⟨c, C, hc, q₁, hH1⟩ := h1
  obtain ⟨B, K, hK, hM⟩ := h3
  obtain ⟨K', hK', hprod⟩ := mert_prod B K hK hM
  obtain ⟨z₀, hz₀⟩ := h2 K' hK'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ, v₀ = Real.log 2 ^ 2 / (1 + K' / Real.log 2) := ⟨_, rfl⟩
  have hv₀0 : 0 < v₀ := by rw [hv₀]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Real.exp (12 * (B + K / Real.log 2)) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = max C 0 := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by rw [hCp]; exact le_max_right _ _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 256 * c * v₀ / 25 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 76 / 25 * Cp * G / a + K + 1 := ⟨_, rfl⟩
  have hΛ1 : K + 1 ≤ Λ := by
    have : 0 ≤ 76 / 25 * Cp * G / a := by positivity
    linarith
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = max (max 80000 ((4 * 80000 ^ 2 + 48 * 80000 ^ 3) / a))
      (max z₀ (Real.exp Λ)) := ⟨_, rfl⟩
  have hU1 : 80000 ≤ U := by rw [hU]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hU2 : (4 * 80000 ^ 2 + 48 * 80000 ^ 3) / a ≤ U := by
    rw [hU]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hU3 : z₀ ≤ U := by rw [hU]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hU4 : Real.exp Λ ≤ U := by rw [hU]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨max q₁ (⌈U ^ 120⌉₊ + 1), fun q hq H hH hlight => ?_⟩
  by_contra hno'
  have hq₁ : q₁ ≤ q := le_trans (le_max_left _ _) hq
  have hqU : U ^ 120 ≤ (q : ℝ) := by
    have h0 := Nat.le_ceil (U ^ 120)
    have h' : ((⌈U ^ 120⌉₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast le_trans (le_max_right _ _) hq
    push_cast at h'; linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (q : ℝ) ^ ((1 : ℝ) / 120) := ⟨_, rfl⟩
  have hUu : U ≤ u := by
    rw [hu]
    calc U = (U ^ 120) ^ ((1 : ℝ) / 120) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ (q : ℝ) ^ ((1 : ℝ) / 120) := Real.rpow_le_rpow (by positivity) hqU (by norm_num)
  have hu8 : 80000 ≤ u := hU1.trans hUu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hqu : (q : ℝ) = u ^ 120 := by
    rw [← rpow_u q u hq0 hu 1 120 (by norm_num), Real.rpow_one]
  have hlu : Λ ≤ Real.log u := by
    rw [← Real.log_exp Λ]; exact Real.log_le_log (Real.exp_pos _) (hU4.trans hUu)
  have hupow : ∀ n : ℕ, 1 ≤ n → u ≤ u ^ n := fun n hn => by
    have := pow_le_pow_right₀ hu1 hn; rwa [pow_one] at this
  have hq2 : 2 ≤ q := by
    have : (2 : ℝ) ≤ q := by rw [hqu]; have := hupow 120 (by norm_num); linarith
    exact_mod_cast this
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (q : ℝ) ^ ((2000 : ℝ) / 3) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (q : ℝ) ^ ((125 : ℝ) / 3) := ⟨_, rfl⟩
  have hXu : X = u ^ 80000 := by rw [hX]; exact rpow_u _ u hq0 hu _ _ (by norm_num)
  have hzu : z = u ^ 5000 := by rw [hz]; exact rpow_u _ u hq0 hu _ _ (by norm_num)
  have hYu : (q : ℝ) ^ ((1000 : ℝ) / 3) = u ^ 40000 := rpow_u _ u hq0 hu _ _ (by norm_num)
  have hsq : Real.sqrt q = u ^ 60 := by
    rw [Real.sqrt_eq_rpow]; exact rpow_u _ u hq0 hu _ _ (by norm_num)
  obtain ⟨lX, hlX⟩ : ∃ lX : ℝ, lX = Real.log X := ⟨_, rfl⟩
  have hlXu : lX = 80000 * Real.log u := by rw [hlX, hXu, Real.log_pow]; push_cast; ring
  have hlz : Real.log z = lX / 16 := by rw [hzu, Real.log_pow, hlXu]; push_cast; ring
  have hlu1 : 1 ≤ Real.log u := by linarith
  have hlX1 : 1 ≤ lX := by rw [hlXu]; linarith
  have hlXle : lX ≤ 80000 * u := by
    rw [hlXu]; have := Real.log_le_sub_one_of_pos (by linarith : 0 < u); linarith
  obtain ⟨bu1, bu2, bu3, bu4⟩ := big_u u lX a hu8 ha0 (hU2.trans hUu) hlX1 hlXle
  have hz2 : 2 ≤ z := by rw [hzu]; have := hupow 5000 (by norm_num); linarith
  have hzz₀ : z₀ ≤ z := by rw [hzu]; have := hupow 5000 (by norm_num); linarith
  have hX0 : 0 < X := by rw [hXu]; positivity
  have hX1 : 1 ≤ X := by rw [hXu]; exact one_le_pow₀ hu1
  have hXq : (q : ℝ) ≤ X := by rw [hXu, hqu]; exact pow_le_pow_right₀ hu1 (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (q : ℝ) * Real.sqrt q * lX ^ 20 := ⟨_, rfl⟩
  have hT2 : T ^ 2 = u ^ 360 * lX ^ 40 := by rw [hT, hsq, hqu]; ring
  have hT0 : 0 < T := by rw [hT, hsq, hqu]; positivity
  have hno : ∀ p : ℕ, p.Prime → q ∣ p - 1 → X < p := by
    intro p hp hd; by_contra h; exact hno' ⟨p, hp, hd, hX ▸ not_lt.mp h⟩
  -- the character and the densities
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℝ, ∀ n : ℕ, ψ n = if ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = n then (1 : ℝ)
      else if n.Coprime q then -1 else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨hf, hhf⟩ : ∃ hf : ℕ → ℝ, ∀ d, hf d = ∏ p ∈ d.primeFactors,
      (if p.Coprime q then (1 + ψ p) / p - ψ p / (p : ℝ) ^ 2 else 0) := ⟨_, fun _ => rfl⟩
  have hmul := psi_mul q H hH ψ hψ
  have hψ1 := psi_one q H ψ hψ
  have hψb := psi_bound q H ψ hψ
  have r0 := r_nonneg ψ hmul hψ1 hψb
  obtain ⟨hpr, hmulf, hdim⟩ := sieve_input q H ψ hψ hf hhf K' hprod z
  obtain ⟨L, hL, hLb⟩ := hH1 q hq₁ H hH
  have hsq0 : 0 < Real.sqrt q := by rw [hsq]; positivity
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - hf p) := ⟨_, rfl⟩
  have hVlow : 256 * v₀ / lX ^ 2 ≤ V := by
    have := V_lower q H ψ hψ hf hhf K' hK' hprod z hz2
    rw [← hV, hlz, ← hv₀] at this
    convert this using 1; field_simp; ring
  have hV0 : 0 ≤ V := le_trans (by positivity) hVlow
  obtain ⟨Pi, hPi⟩ : ∃ Pi : ℝ, Pi = ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 + 12 / (p : ℝ)) :=
    ⟨_, rfl⟩
  have hPiG : Pi ≤ G * lX ^ 12 := by
    have := prod_twelve B K hK hM z hz2
    rw [← hPi, ← hG, hlz] at this
    refine this.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 12) hG0.le)
  have hPi0 : 0 ≤ Pi := by rw [hPi]; apply prod_nonneg; intros; positivity
  -- inverses of large primes
  have hinv : ∀ p : ℕ, p.Prime → z < p → p.Coprime q ∧ p * ((p : ZMod q)⁻¹).val ≡ 1 [MOD q] := by
    intro p hp hzp
    have hpc : p.Coprime q := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      have : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hd
      have : (q : ℝ) ≤ z := by rw [hzu, hqu]; exact pow_le_pow_right₀ hu1 (by norm_num)
      linarith
    refine ⟨hpc, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact ZMod.mul_val_inv hpc
  -- the sieve lower bound for the class of 1
  obtain ⟨DA, hDA⟩ : ∃ DA : ℝ, DA = X / T ^ 2 := ⟨_, rfl⟩
  have hz31 : z ^ ((31 : ℝ) / 2) = u ^ 77500 := by rw [hzu]; exact upow_rpow u hu0 _ _ _ (by norm_num)
  have hz39 : z ^ ((39 : ℝ) / 5) = u ^ 39000 := by rw [hzu]; exact upow_rpow u hu0 _ _ _ (by norm_num)
  have hDAz : z ^ ((31 : ℝ) / 2) ≤ DA := by
    rw [hz31, hDA, hT2, hXu, le_div_iff₀ (by positivity)]
    calc u ^ 77500 * (u ^ 360 * lX ^ 40) ≤ u ^ 77500 * u ^ 1000 :=
          mul_le_mul_of_nonneg_left bu3 (by positivity)
      _ = u ^ 78500 := by rw [← pow_add]
      _ ≤ u ^ 80000 := pow_le_pow_right₀ hu1 (by norm_num)
  have hDA1 : 1 ≤ DA := le_trans (by rw [hz31]; exact one_le_pow₀ hu1) hDAz
  have hDAX : DA ≤ X := by rw [hDA, hT2]; exact div_le_self hX0.le bu4
  obtain ⟨XA, hXA⟩ : ∃ XA : ℝ, XA = (1 + ψ 1) * L * X / q := ⟨_, rfl⟩
  have hXA0 : 0 ≤ XA := by rw [hXA, hψ1]; positivity
  have hXA2 : XA = 2 * L * X / q := by rw [hXA, hψ1]; ring
  have hAsieve := (hz₀ z hzz₀ ⌊X⌋₊
    (fun n => if n ≡ 1 [MOD q] then ∑ e ∈ n.divisors, ψ e else 0) hf XA DA
    (fun n => by split_ifs; exacts [r0 n, le_refl 0]) hXA0 hpr hmulf hdim).2 hDAz
  rw [← hV] at hAsieve
  have hRA := rem_bound z X Cp DA hDA1 hX0.le hCp0
    (fun d => (∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => d ∣ n),
      (if n ≡ 1 [MOD q] then ∑ e ∈ n.divisors, ψ e else 0)) - XA * hf d)
    (fun d hd => by
      simp only [mem_filter, mem_Icc] at hd
      have hdD : (d : ℝ) ≤ DA := (Nat.le_floor_iff (by linarith)).mp hd.1.2
      rw [hCp]
      exact rem_input q H ψ hψ hf hhf L C X 1 (Nat.coprime_one_left q)
        (fun d hd hdc hdx => hLb X hXq 1 d (Nat.coprime_one_left q) hd hdc hdx) XA hXA d hd.2.1
        (hdD.trans hDAX))
  rw [← hPi] at hRA
  have hsqA : Real.sqrt (X * DA) = X / T := by
    rw [hDA, show X * (X / T ^ 2) = (X / T) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  rw [hsqA] at hRA
  -- the sieve upper bounds for the classes of p⁻¹
  have hUp : ∀ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter (fun p : ℕ => p.Prime ∧ z < p),
      ∑ m ∈ (Icc 1 ⌊X / p⌋₊).filter (fun n : ℕ => ∀ p' : ℕ, p'.Prime → p' ∣ n → z ≤ p'),
        (if m ≡ ((p : ZMod q)⁻¹).val [MOD q] then ∑ e ∈ m.divisors, ψ e else 0) ≤
      7 / 4 * ((1 + ψ p) * L * (X / p) / q) * V + 2 * (Cp * ((X / p) / T) * Pi) := by
    intro p hp
    simp only [mem_filter, mem_Iic] at hp
    obtain ⟨hpY, hpp, hzp⟩ := hp
    obtain ⟨hpc, hpb⟩ := hinv p hpp hzp
    obtain ⟨hψbp, hbc⟩ := psi_inv q H hH ψ hψ p _ hpc hpb
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpu : (p : ℝ) ≤ u ^ 40000 := by
      rw [← hYu]; exact (Nat.le_floor_iff (by positivity)).mp hpY
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X / p := ⟨_, rfl⟩
    have hxu : u ^ 40000 ≤ x := by
      rw [hx, hXu, le_div_iff₀ hp0]
      calc u ^ 40000 * p ≤ u ^ 40000 * u ^ 40000 := mul_le_mul_of_nonneg_left hpu (by positivity)
        _ = u ^ 80000 := by rw [← pow_add]
    have hxq : (q : ℝ) ≤ x := le_trans (by rw [hqu]; exact pow_le_pow_right₀ hu1 (by norm_num)) hxu
    have hx0 : 0 ≤ x := le_trans hq0 hxq
    obtain ⟨Dp, hDp⟩ : ∃ Dp : ℝ, Dp = x / T ^ 2 := ⟨_, rfl⟩
    have hDpz : z ^ ((39 : ℝ) / 5) ≤ Dp := by
      rw [hz39, hDp, hT2, le_div_iff₀ (by positivity)]
      calc u ^ 39000 * (u ^ 360 * lX ^ 40) ≤ u ^ 39000 * u ^ 1000 :=
            mul_le_mul_of_nonneg_left bu3 (by positivity)
        _ = u ^ 40000 := by rw [← pow_add]
        _ ≤ x := hxu
    have hDp1 : 1 ≤ Dp := le_trans (by rw [hz39]; exact one_le_pow₀ hu1) hDpz
    have hDpx : Dp ≤ x := by rw [hDp, hT2]; exact div_le_self hx0 bu4
    obtain ⟨Xp, hXp⟩ : ∃ Xp : ℝ, Xp = (1 + ψ ((p : ZMod q)⁻¹).val) * L * x / q := ⟨_, rfl⟩
    have hXp0 : 0 ≤ Xp := by
      rw [hXp]; have := (hψb ((p : ZMod q)⁻¹).val).1
      have : 0 ≤ 1 + ψ ((p : ZMod q)⁻¹).val := by linarith
      positivity
    have hS := (hz₀ z hzz₀ ⌊x⌋₊
      (fun n => if n ≡ ((p : ZMod q)⁻¹).val [MOD q] then ∑ e ∈ n.divisors, ψ e else 0) hf Xp Dp
      (fun n => by split_ifs; exacts [r0 n, le_refl 0]) hXp0 hpr hmulf hdim).1 hDpz
    rw [← hV] at hS
    have hR := rem_bound z x Cp Dp hDp1 hx0 hCp0
      (fun d => (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n),
        (if n ≡ ((p : ZMod q)⁻¹).val [MOD q] then ∑ e ∈ n.divisors, ψ e else 0)) - Xp * hf d)
      (fun d hd => by
        simp only [mem_filter, mem_Icc] at hd
        have hdD : (d : ℝ) ≤ Dp := (Nat.le_floor_iff (by linarith)).mp hd.1.2
        rw [hCp]
        exact rem_input q H ψ hψ hf hhf L C x _ hbc
          (fun d hd hdc hdx => hLb x hxq _ d hbc hd hdc hdx) Xp hXp d hd.2.1 (hdD.trans hDpx))
    rw [← hPi] at hR
    have hsqp : Real.sqrt (x * Dp) = x / T := by
      rw [hDp, show x * (x / T ^ 2) = (x / T) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
    rw [hsqp] at hR
    subst hx
    have e : (1 + ψ p) * L * (X / p) / q = Xp := by rw [hXp, hψbp]
    rw [e]; linarith
  -- the decomposition
  have hzX : ∀ p : ℕ, p.Prime → (p : ℝ) ≠ z := fun p hp => by rw [hz]; exact prime_ne_z q p hq2 hp
  have hYb : ∀ p : ℕ, (p : ℝ) ^ 2 ≤ X → p ≤ ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊ := by
    intro p hp
    apply Nat.le_floor
    rw [hYu]
    rw [hXu, show u ^ 80000 = (u ^ 40000) ^ 2 by rw [← pow_mul]] at hp
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp hp
  have hdec := decomp q ψ hmul hψ1 hψb z X ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊
    (fun p => ((p : ZMod q)⁻¹).val) hzX hYb (fun p hp hzp => (hinv p hp hzp).2) hno
  -- the light subgroup
  have hCm : (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p), (1 / p : ℝ)) ≤
      Real.log 8 + 1 / 1000 := by
    have hmb := mert_block B K hK hM q ((125 : ℝ) / 3) ((1000 : ℝ) / 3) hq2 (by norm_num)
      (by norm_num)
    have e : Real.log ((1000 : ℝ) / 3 / ((125 : ℝ) / 3)) = Real.log 8 := by norm_num
    rw [e] at hmb
    refine hmb.trans ?_
    have hlq : Real.log q = 120 * Real.log u := by rw [hqu, Real.log_pow]; push_cast; ring
    have : 2 * K / ((125 : ℝ) / 3 * Real.log q) ≤ 1 / 1000 := by
      rw [hlq, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hlsum := light_sum q hq2 H ψ hψ hlight hCm
  rw [← hz] at hlsum
  have hSP : ∑ p₁ ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter (fun p : ℕ => p.Prime ∧ z < p),
        (1 + ψ p₁) * ∑ m ∈ (Icc 1 ⌊X / p₁⌋₊).filter
          (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p),
          (if m ≡ ((p₁ : ZMod q)⁻¹).val [MOD q] then ∑ e ∈ m.divisors, ψ e else 0) ≤
      (7 / 2 * (L * X * V / q) + 2 * Cp * (X / T) * Pi) * (13 / 25) := by
    calc _ ≤ ∑ p₁ ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter (fun p : ℕ => p.Prime ∧ z < p),
          (7 / 2 * (L * X * V / q) + 2 * Cp * (X / T) * Pi) * ((1 + ψ p₁) / p₁) := by
          apply sum_le_sum; intro p hp
          have h := hUp p hp
          have hp' := hp
          simp only [mem_filter] at hp'
          have hψp : 0 ≤ 1 + ψ p := by linarith [(hψb p).1]
          have hsq2 : (1 + ψ p) ^ 2 = 2 * (1 + ψ p) := by
            have := psi_sq q H ψ hψ p (hinv p hp'.2.1 hp'.2.2).1
            linear_combination this
          calc (1 + ψ p) * _ ≤ (1 + ψ p) * (7 / 4 * ((1 + ψ p) * L * (X / p) / q) * V +
                2 * (Cp * ((X / p) / T) * Pi)) := mul_le_mul_of_nonneg_left h hψp
            _ = _ := by linear_combination (7 / 4 * L * (X / p) / q * V) * hsq2
      _ = (7 / 2 * (L * X * V / q) + 2 * Cp * (X / T) * Pi) *
          ∑ p₁ ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter (fun p : ℕ => p.Prime ∧ z < p),
            (1 + ψ p₁) / p₁ := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlsum (by positivity)
  have hE := E2_bound X z hz2 hX1
  rw [← hlX] at hE
  have hW : X / (q * Real.sqrt q) = u ^ 79820 := by
    rw [hXu, hsq, hqu, div_eq_iff (by positivity), ← pow_add, ← pow_add]
  have s1 : 1 ≤ (256 * c * v₀ / 25) * (X / (q * Real.sqrt q)) / lX ^ 2 := by
    rw [← ha, hW]; exact bu1
  have s2 : 76 / 25 * Cp * G ≤ (256 * c * v₀ / 25) * lX ^ 6 := by
    rw [← ha]
    have h1 : 76 / 25 * Cp * G ≤ a * lX := by
      have e1 : a * Λ = 76 / 25 * Cp * G + a * (K + 1) := by rw [hΛ]; field_simp; ring
      have e2 : 0 ≤ a * (K + 1) := by positivity
      have e3 : a * Λ ≤ a * lX :=
        mul_le_mul_of_nonneg_left (hlu.trans (by rw [hlXu]; linarith)) ha0.le
      linarith
    have h2 : lX ≤ lX ^ 6 := by
      have := pow_le_pow_right₀ hlX1 (show 1 ≤ 6 by norm_num); rwa [pow_one] at this
    nlinarith
  have s3 : 6 * X * (1 + lX) / z ≤ (256 * c * v₀ / 25) * (X / (q * Real.sqrt q)) / lX ^ 2 := by
    rw [← ha, hW, hXu, hzu, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 6 * u ^ 80000 * (1 + lX) * lX ^ 2 = u ^ 80000 * (6 * (1 + lX) * lX ^ 2) := by ring
      _ ≤ u ^ 80000 * (a * u ^ 4820) := mul_le_mul_of_nonneg_left bu2 (by positivity)
      _ = a * u ^ 79820 * u ^ 5000 := by ring
  exact final_contra L X V q (Real.sqrt q) T Pi G Cp c v₀ lX z XA _ _ _ _ hc hv₀0 hX0
    (by positivity) hsq0 hlX1 hCp0 hG0.le hPi0 (by positivity) hT hXA2 hAsieve hRA hdec hSP hE
    hPiG hL hVlow s1 s2 s3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos694_erdos_694_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  refine main_core ?_ h3 h4
  obtain ⟨c, hc, q₁, hq₁⟩ := h1
  obtain ⟨C, q₂, hq₂⟩ := h2
  refine ⟨c, C, hc, max q₁ q₂, fun q hq H hH => ?_⟩
  obtain ⟨L, hL, hcL⟩ := hq₁ q (le_of_max_le_left hq) H hH
  exact ⟨L, hcL, hq₂ q (le_of_max_le_right hq) H hH L hL⟩

end Bundle694H3

theorem OMA.solution : OMA.R_Erdos694_erdos_694_R1_H2_R1.H3 :=
  Bundle694H3.main LOne.lone LoD.lod Sieve2.sieve2 LeanClassics.MertensSecond.sum_inv_prime_explicit
