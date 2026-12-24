import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1

/-!
# Reduction of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1` (logged zero density)

The same reduction as for `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1.R1.H2`, whose statement this step repeats.

`H1` is a zero detector: a zero `ρ` of `L(s, χ)` with `σ ≤ Re ρ ≤ 1` makes either a smoothed contour
integral or one of `O(log² D)` twisted dyadic sums large. `H2` gives, for some constant `C ≥ 1`, a mean
square bound for the contour integrals over well-spaced zeros and the logged density for small
conductor heights. `H3` bounds the number of well-spaced points at which one twisted sum is large
(a large-values estimate). `main` counts zeros class by class to obtain the logged zero-density
estimate on `σ ∈ [39/50, 1]` with profile `P ≤ 7/2`.

Attribution: the mathematics and nearly all of the Lean code below are the work of the GitHub
user jdb19937, repository https://github.com/jdb19937/carmichael (commit 90765b6f, module
LoggedDensity and its dependencies), used with the author permission. For this file its definitions
are expanded inline (reductions declare only the hypotheses); the constant `Ctau` is replaced by the
constant `C` of `H2`; the conversion `zcb_eq_finsumL` and the step `logged_of` were added by the
submitter.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D σ : ℝ} (hD : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → Real.log D ≤ |ρ.im|) (hLρ : DirichletCharacter.LFunction χ ρ = 0), 1/4 ≤ ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ρ.re) : ℝ) : ℂ) + (u₉ : ℂ) * Complex.I) * ((((D ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ρ.re) : ℝ) : ℂ) + (u₉ : ℂ) * Complex.I) * DirichletCharacter.LFunction χ (ρ + ((((1/2 - ρ.re) : ℝ) : ℂ) + (u₉ : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * D) : ℝ)⌋₊, ((((ArithmeticFunction.moebius δ₉ : ℝ) * (Real.posLog (((2 * D) : ℝ) / δ₉) - Real.posLog (D / δ₉)) / Real.log (((2 * D) : ℝ) / D) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * χ δ₉ * (δ₉ : ℂ) ^ (-((ρ + ((((1/2 - ρ.re) : ℝ) : ℂ) + (u₉ : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ δ₉), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius p₉ : ℝ) * (p₉.totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * χ p₉ * (p₉ : ℂ) ^ (-((ρ + ((((1/2 - ρ.re) : ℝ) : ℂ) + (u₉ : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ∨ ∃ j < (⌈Real.log D⌉₊ : ℕ), ∃ k ≤ (⌈Real.log D⌉₊ : ℕ), 1 / (8 * ((⌈Real.log D⌉₊ : ℕ) : ℝ) * (((⌈Real.log D⌉₊ : ℕ) : ℝ) + 1)) ≤ ‖∑ n ∈ (Finset.Icc 1 ⌈2 ^ (j + 1) * D⌉₊ : Finset ℕ), (if 2 ^ j * D < (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ (j + 1) * D ∧ n ≤ (⌈8 * (D ^ (151/100 : ℝ) : ℝ) * Real.log D⌉₊ : ℕ) then (((∑ δ₉ ∈ n.divisors, ((ArithmeticFunction.moebius δ₉ : ℝ) * (Real.posLog (((2 * D) : ℝ) / δ₉) - Real.posLog (D / δ₉)) / Real.log (((2 * D) : ℝ) / D) : ℝ) : ℝ) * Real.exp (-(n : ℝ) / (D ^ (151/100 : ℝ) : ℝ)) * (-(Real.log ((n : ℝ) / (2 ^ j * D)))) ^ k * (n : ℝ) ^ (-σ) : ℝ) : ℂ) else 0 : ℂ) * χ n * Complex.exp ((-Real.log n * ρ.im : ℝ) * Complex.I)‖

def H2 : Prop :=
  ∃ Ct : ℝ, 1 ≤ Ct ∧ (∀ {ι : Type} (d : ℕ) [NeZero d] {D t σ : ℝ} (hD : D = d * (t + 2)) (ht : 2 ≤ t) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (_hσ1 : σ ≤ 1) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, σ ≤ (ρ r).re ∧ (ρ r).re ≤ 1 ∧ |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|), ∑ r ∈ s, ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - (ρ r).re) : ℝ) : ℂ) + (u₉ : ℂ) * Complex.I) * ((((D ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - (ρ r).re) : ℝ) : ℂ) + (u₉ : ℂ) * Complex.I) * DirichletCharacter.LFunction (chi r) ((ρ r) + ((((1/2 - (ρ r).re) : ℝ) : ℂ) + (u₉ : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * D) : ℝ)⌋₊, ((((ArithmeticFunction.moebius δ₉ : ℝ) * (Real.posLog (((2 * D) : ℝ) / δ₉) - Real.posLog (D / δ₉)) / Real.log (((2 * D) : ℝ) / D) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * (chi r) δ₉ * (δ₉ : ℂ) ^ (-(((ρ r) + ((((1/2 - (ρ r).re) : ℝ) : ℂ) + (u₉ : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ δ₉), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius p₉ : ℝ) * (p₉.totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * (chi r) p₉ * (p₉ : ℂ) ^ (-(((ρ r) + ((((1/2 - (ρ r).re) : ℝ) : ℂ) + (u₉ : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ^ 2 ≤ 10 ^ 22 * Ct ^ 2 * (5184 : ℝ) ^ 2 * Real.log D ^ 5 * D ^ ((151/50 : ℝ) * (1 - σ))) ∧ (∀ (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hL : Real.log ((d : ℝ) * (t + 2)) < 40), ∑ χ : DirichletCharacter ℂ d, ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧ DirichletCharacter.LFunction χ s = 0}, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2 * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ 14)

def H3 : Prop :=
  ∀ {ι : Type} (d : ℕ) [NeZero d] {D σ t : ℝ} (hD1 : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hdt : (d : ℝ) * t ≤ D) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|) {j k : ℕ} (hj : j < (⌈Real.log D⌉₊ : ℕ)) (hlarge : ∀ r ∈ s, (1 / (8 * ((⌈Real.log D⌉₊ : ℕ) : ℝ) * (((⌈Real.log D⌉₊ : ℕ) : ℝ) + 1)) : ℝ) ≤ ‖(∑ n₉ ∈ (Finset.Icc 1 ⌈2 ^ (j + 1) * D⌉₊ : Finset ℕ), (if 2 ^ j * D < (n₉ : ℝ) ∧ (n₉ : ℝ) ≤ 2 ^ (j + 1) * D ∧ n₉ ≤ (⌈8 * (D ^ (151/100 : ℝ) : ℝ) * Real.log D⌉₊ : ℕ) then (((∑ δ₉ ∈ n₉.divisors, ((ArithmeticFunction.moebius δ₉ : ℝ) * (Real.posLog (((2 * D) : ℝ) / δ₉) - Real.posLog (D / δ₉)) / Real.log (((2 * D) : ℝ) / D) : ℝ) : ℝ) * Real.exp (-(n₉ : ℝ) / (D ^ (151/100 : ℝ) : ℝ)) * (-(Real.log ((n₉ : ℝ) / (2 ^ j * D)))) ^ k * (n₉ : ℝ) ^ (-σ) : ℝ) : ℂ) else 0 : ℂ) * (chi r) n₉ * Complex.exp ((-Real.log n₉ * ((ρ r).im : ℝ) : ℝ) * Complex.I) : ℂ)‖), (s.card : ℝ) ≤ 10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))

open Classical

section
namespace Carmichael
namespace Detector
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
section LSeriesFactorisation
variable {N : ℕ} [NeZero N]
end LSeriesFactorisation
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section RealLemmas
lemma rpow_mvt {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 1 ≤ x) :
    σ * (x + 1) ^ (-σ - 1) ≤ x ^ (-σ) - (x + 1) ^ (-σ) := by
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx
  have hderiv : ∀ y ∈ Ioo x (x + 1),
      HasDerivAt (fun y : ℝ => -(y ^ (-σ))) (σ * y ^ (-σ - 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    have h0 := (Real.hasDerivAt_rpow_const (p := -σ) (x := y) (Or.inl hy0)).neg
    rw [show -(-σ * y ^ (-σ - 1)) = σ * y ^ (-σ - 1) from by ring] at h0
    exact h0
  have hcont : ContinuousOn (fun y : ℝ => -(y ^ (-σ))) (Icc x (x + 1)) := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    exact ((Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hy0)).neg).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => -(y ^ (-σ)))
    (fun y => σ * y ^ (-σ - 1)) (by linarith : x < x + 1) hcont hderiv
  have hcx : 0 < c := lt_trans hx0 hc.1
  have hmono : (x + 1) ^ (-σ - 1) ≤ c ^ (-σ - 1) :=
    Real.rpow_le_rpow_of_nonpos hcx hc.2.le (by linarith)
  have heq : σ * c ^ (-σ - 1) = x ^ (-σ) - (x + 1) ^ (-σ) := by
    rw [hc']
    have : x + 1 - x = 1 := by ring
    rw [this, div_one]
    ring
  nlinarith [hmono, hσ.le]
private lemma sum_range_rpow_aux {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    σ * ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) ≤ σ + 1 - ((K : ℝ) + 1) ^ (-σ) := by
  induction K with
  | zero =>
      have h0 : ((0:ℕ) : ℝ) ^ (-σ - 1) = 0 := by
        rw [Nat.cast_zero]; exact Real.zero_rpow (ne_of_lt (by linarith))
      have h1 : ((1:ℕ) : ℝ) ^ (-σ - 1) = 1 := by rw [Nat.cast_one]; exact Real.one_rpow _
      rw [show (0:ℕ) + 2 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
      norm_num [Real.one_rpow]
  | succ K ih =>
      rw [show K + 1 + 2 = (K + 2) + 1 from rfl, Finset.sum_range_succ, mul_add]
      have hmvt := rpow_mvt hσ (x := (K : ℝ) + 1)
        (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
      have hcast : ((K + 2 : ℕ) : ℝ) = ((K : ℝ) + 1) + 1 := by push_cast; ring
      have hcast2 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast, hcast2]
      linarith
lemma sum_range_rpow_le {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ 1 + 1 / σ := by
  have hmono : ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤
      ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) := by
    have hsub : range K ⊆ range (K + 2) := fun x hx =>
      Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg k) _
  have haux := sum_range_rpow_aux hσ K
  have hpow : (0:ℝ) ≤ ((K : ℝ) + 1) ^ (-σ) := Real.rpow_nonneg (by positivity) _
  have h2 : σ * ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) ≤ σ + 1 := by linarith
  have h3 : σ * ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ σ + 1 :=
    le_trans (mul_le_mul_of_nonneg_left hmono hσ.le) h2
  have h4 : ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ (σ + 1) / σ :=
    (le_div_iff₀' hσ).mpr h3
  calc ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ (σ + 1) / σ := h4
    _ = 1 + 1 / σ := by rw [add_div, div_self hσ.ne']
lemma norm_cpow_sub_cpow_le {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  have hk0 : (0:ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hsne : -s ≠ 0 := by
    simp only [ne_eq, neg_eq_zero]
    intro h; rw [h] at hs; simp at hs
  have hIcc : Convex ℝ (Icc (k:ℝ) ((k:ℝ) + 1)) := convex_Icc _ _
  have hderiv : ∀ y ∈ Icc (k:ℝ) ((k:ℝ) + 1),
      HasDerivWithinAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-s))
        ((-s) * ((y : ℝ) : ℂ) ^ (-s - 1)) (Icc (k:ℝ) ((k:ℝ) + 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by have := hy.1; nlinarith
    exact (hasDerivAt_ofReal_cpow_const hy0 hsne).hasDerivWithinAt
  have hbound : ∀ y ∈ Icc (k:ℝ) ((k:ℝ) + 1),
      ‖(-s) * ((y : ℝ) : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
    intro y hy
    have hy0 : (0:ℝ) < y := lt_of_lt_of_le hk0 hy.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    gcongr ‖s‖ * ?_
    exact Real.rpow_le_rpow_of_nonpos hk0 hy.1 (by linarith)
  have hx : (k:ℝ) ∈ Icc (k:ℝ) ((k:ℝ) + 1) := ⟨le_refl _, by linarith⟩
  have hy : (k:ℝ) + 1 ∈ Icc (k:ℝ) ((k:ℝ) + 1) := ⟨by linarith, le_refl _⟩
  have key := hIcc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hx hy
  have hcast : (((k:ℝ) + 1 : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  have hcast2 : ((k:ℝ) : ℂ) = ((k : ℕ) : ℂ) := by push_cast; ring
  calc ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
      = ‖(((k:ℝ) + 1 : ℝ) : ℂ) ^ (-s) - ((k:ℝ) : ℂ) ^ (-s)‖ := by
        rw [hcast, hcast2, norm_sub_rev]
    _ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) * ‖((k:ℝ) + 1) - (k:ℝ)‖ := key
    _ = ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by norm_num
end RealLemmas
section CharSum
variable {N : ℕ} [NeZero N]
private lemma sum_range_zmod (φ : ZMod N → ℂ) :
    ∑ j ∈ range N, φ ((j : ℕ) : ZMod N) = ∑ x : ZMod N, φ x := by
  refine Finset.sum_nbij' (i := fun j => ((j : ℕ) : ZMod N)) (j := fun x => x.val)
    (fun a _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun a ha => ?_) (fun x _ => ZMod.natCast_zmod_val x) (fun a _ => rfl)
  have := Finset.mem_range.mp ha
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt this]
private lemma charSum_add_period (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    (∑ k₉ ∈ Finset.range ((n + N) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) = (∑ k₉ ∈ Finset.range (n : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) := by
  try beta_reduce
  have hcast : ∀ j : ℕ, ((n + j : ℕ) : ZMod N) = ((n : ℕ) : ZMod N) + ((j : ℕ) : ZMod N) := by
    intro j; push_cast; ring
  have htail : ∑ i ∈ Finset.Ico n (n + N), χ ((i : ℕ) : ZMod N) = 0 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h1 : ∑ j ∈ range N, χ ((n + j : ℕ) : ZMod N)
        = ∑ x : ZMod N, χ (((n : ℕ) : ZMod N) + x) := by
      rw [← sum_range_zmod (fun x => χ (((n : ℕ) : ZMod N) + x))]
      exact Finset.sum_congr rfl fun j _ => by rw [hcast]
    have h2 : ∑ x : ZMod N, χ (((n : ℕ) : ZMod N) + x) = ∑ x : ZMod N, χ x :=
      Fintype.sum_equiv (Equiv.addLeft ((n : ℕ) : ZMod N)) _ _ fun x => rfl
    rw [h1, h2, χ.sum_eq_zero_of_ne_one hχ]
  have hsplit : ∑ k ∈ range (n + N), χ ((k : ℕ) : ZMod N)
      = (∑ k ∈ range n, χ ((k : ℕ) : ZMod N))
        + ∑ i ∈ Finset.Ico n (n + N), χ ((i : ℕ) : ZMod N) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le n) (Nat.le_add_right n N)).symm
  rw [hsplit, htail, add_zero]
private lemma charSum_mod (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    (∑ k₉ ∈ Finset.range (n : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) = (∑ k₉ ∈ Finset.range ((n % N) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      rw [charSum_add_period χ hχ, ih m (by omega), Nat.add_mod_right]
lemma norm_charSum_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    ‖(∑ k₉ ∈ Finset.range (n : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ)‖ ≤ N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [charSum_mod χ hχ]
  calc ‖∑ k ∈ range (n % N), χ ((k : ℕ) : ZMod N)‖
      ≤ ∑ k ∈ range (n % N), ‖χ ((k : ℕ) : ZMod N)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (n % N), (1:ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = (n % N : ℕ) := by simp
    _ ≤ N := by exact_mod_cast (Nat.mod_lt n hN).le
private lemma char_zero_val (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    χ ((0 : ℕ) : ZMod N) = 0 := by
  have hN1 : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hN : 1 < N := by
    have := NeZero.ne N; omega
  have : Fact (1 < N) := ⟨hN⟩
  have : ¬IsUnit ((0 : ℕ) : ZMod N) := by
    rw [Nat.cast_zero]
    exact not_isUnit_zero
  exact χ.map_nonunit this
end CharSum
section Abel
variable {N : ℕ} [NeZero N]
omit [NeZero N] in
private lemma abel_identity (χ : DirichletCharacter ℂ N) (s : ℂ) (M : ℕ) :
    ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s)
      = (∑ k ∈ range M, ((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) + (∑ k₉ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := (fun (k : ℕ) => ((∑ k₉ ∈ Finset.range ((k + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)))]
      have hcs : (∑ k₉ ∈ Finset.range ((M + 2) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) = (∑ k₉ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) + χ ((M + 1 : ℕ) : ZMod N) := by
        try beta_reduce; rw [Finset.sum_range_succ]
      rw [hcs]
      ring
private lemma norm_Aterm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (k : ℕ) :
    ‖((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ ≤ (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : (∑ k₉ ∈ Finset.range (1 : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) = 0 := by
      try beta_reduce; rw [Finset.sum_range_one, char_zero_val χ hχ]
    rw [h0, zero_mul, norm_zero, Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -s.re - 1 ≠ 0), mul_zero]
  · rw [norm_mul]
    have h1 := norm_charSum_le χ hχ (k + 1)
    have h2 := norm_cpow_sub_cpow_le hs hk
    calc ‖(∑ k₉ ∈ Finset.range ((k + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) := by
          exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg N)
      _ = (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
private lemma summable_majorant {s : ℂ} (hs : 0 < s.re) (c : ℝ) :
    Summable fun k : ℕ => c * (k : ℝ) ^ (-s.re - 1) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left c
private lemma summable_norm_Aterm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : Summable fun k => ‖((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_Aterm_le χ hχ hs)
    (summable_majorant hs _)
private lemma norm_Afun_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : ‖(∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_Aterm χ hχ hs
  calc ‖(∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ ∑' k, ‖((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_Aterm_le χ hχ hs) (summable_majorant hs _)
    _ = (N : ℝ) * ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ (N:ℝ) * ‖s‖)
        exact Real.tsum_le_of_sum_range_le
          (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sum_range_rpow_le hs)
private lemma LSeries_eq_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) : LSeries (χ ·) s = (∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ) := by
  have hs0 : 0 < s.re := lt_trans one_pos hs
  have hsne : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  have hsum : LSeriesSummable (χ ·) s := χ.LSeriesSummable_of_one_lt_re hs
  have hterm : ∀ k : ℕ, LSeries.term (χ ·) s k = χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [LSeries.term_zero]
      have h0 : ((0:ℕ) : ℂ) = 0 := Nat.cast_zero
      rw [h0, Complex.zero_cpow (neg_ne_zero.mpr hsne), mul_zero]
    · rw [LSeries.term_of_ne_zero hk, Complex.cpow_neg, div_eq_mul_inv]
  have h1 : Tendsto (fun M => ∑ k ∈ range M, LSeries.term (χ ·) s k) atTop
      (𝓝 (LSeries (χ ·) s)) := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun M => ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (LSeries (χ ·) s)) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr h1
    refine this.congr fun M => Finset.sum_congr rfl fun k _ => hterm k
  have h3 : Tendsto (fun M => (∑ k ∈ range M, ((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) +
      (∑ k₉ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 (LSeries (χ ·) s)) := by
    refine h2.congr fun M => ?_
    exact abel_identity χ s M
  have h4 : Tendsto (fun M => ∑ k ∈ range M, ((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) atTop (𝓝 ((∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) :=
    ((summable_norm_Aterm χ hχ hs0).of_norm).hasSum.tendsto_sum_nat
  have h5 : Tendsto (fun M => (∑ k₉ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ M : ℕ, ‖(∑ k₉ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (M : ℝ) ^ (-s.re) := by
      intro M
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · have h0 : ((0:ℕ) : ℂ) = 0 := Nat.cast_zero
        rw [h0, Complex.zero_cpow (neg_ne_zero.mpr hsne), mul_zero, norm_zero, Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -s.re ≠ 0), mul_zero]
      · rw [norm_mul]
        have hM0 : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
        have hnn : ‖((M : ℕ) : ℂ) ^ (-s)‖ = (M : ℝ) ^ (-s.re) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0, Complex.neg_re]
        rw [hnn]
        exact mul_le_mul_of_nonneg_right (norm_charSum_le χ hχ (M + 1))
          (Real.rpow_nonneg hM0.le _)
    have htend : Tendsto (fun M : ℕ => (N : ℝ) * (M : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs0
      have := (hbase.comp tendsto_natCast_atTop_atTop).const_mul (N : ℝ)
      simpa using this
    exact squeeze_zero_norm hb htend
  have := h4.add h5
  rw [add_zero] at this
  exact tendsto_nhds_unique h3 this
private lemma differentiableOn_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ ((fun (s : ℂ) => (∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ ((fun (s : ℂ) => (∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) (Metric.ball s₀ r) by
    exact (h.differentiableAt (Metric.ball_mem_nhds s₀ hrpos)).differentiableWithinAt
  have hre : ∀ w ∈ Metric.ball s₀ r, r ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
    have h2 : |(w - s₀).re| < r := lt_of_le_of_lt h1 hw
    rw [Complex.sub_re, abs_lt] at h2
    have := h2.1
    linarith [h2.1]
  have hnorm : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ ‖s₀‖ + r := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + r := by linarith
  refine differentiableOn_tsum_of_summable_norm
    (u := fun k : ℕ => (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1))
    ?_ ?_ Metric.isOpen_ball ?_
  · exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (fun s : ℂ => ((∑ k₉ ∈ Finset.range (((0 : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((0 : ℕ) : ℂ) ^ (-(s : ℂ)) - (((0 : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) = fun _ => 0 := by
        funext w
        have : (∑ k₉ ∈ Finset.range (1 : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) = 0 := by
          try beta_reduce; rw [Finset.sum_range_one, char_zero_val χ hχ]
        rw [this, zero_mul]
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => ((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) := by
        try beta_reduce
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(w : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(w : ℂ))) : ℂ)‖ ≤ (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_Aterm_le χ hχ hwre k
      _ ≤ (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -w.re - 1 ≠ 0), Real.zero_rpow (ne_of_lt (by linarith) : -r - 1 ≠ 0), mul_zero, mul_zero]
          · have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hrw : (k : ℝ) ^ (-w.re - 1) ≤ (k : ℝ) ^ (-r - 1) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [hre w hw])
            have h1 : (0:ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            have h2 : ‖w‖ ≤ ‖s₀‖ + r := hnorm w hw
            have h3 : (0:ℝ) ≤ (k : ℝ) ^ (-w.re - 1) := Real.rpow_nonneg (by positivity) _
            have h4 : (0:ℝ) ≤ ‖s₀‖ + r := by positivity
            calc (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1)
                = (N : ℝ) * (‖w‖ * (k : ℝ) ^ (-w.re - 1)) := by ring
              _ ≤ (N : ℝ) * ((‖s₀‖ + r) * (k : ℝ) ^ (-r - 1)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h2 hrw h3 h4) h1
              _ = (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by ring
private lemma LFunction_eqOn_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Set.EqOn (DirichletCharacter.LFunction χ) ((fun (s : ℂ) => (∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := by
    have : {s : ℂ | 0 < s.re} = Complex.re ⁻¹' (Set.Ioi 0) := rfl
    rw [this]
    exact isOpen_Ioi.preimage Complex.continuous_re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := DirichletCharacter.LFunction χ) (g := (fun (s : ℂ) => (∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) (z₀ := (2 : ℂ)) ?_ ?_ ?_ ?_ ?_
  · exact ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hopen
  · exact (differentiableOn_Afun χ hχ).analyticOnNhd hopen
  · exact (convex_halfSpace_re_gt 0).isPreconnected
  · show (0:ℝ) < (2:ℂ).re
    norm_num
  · have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := by
      have : IsOpen {s : ℂ | 1 < s.re} := by
        have : {s : ℂ | 1 < s.re} = Complex.re ⁻¹' (Set.Ioi 1) := rfl
        rw [this]
        exact isOpen_Ioi.preimage Complex.continuous_re
      refine this.mem_nhds ?_
      show (1:ℝ) < (2:ℂ).re
      norm_num
    filter_upwards [hmem] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries_eq_Afun χ hχ hz]
theorem norm_LFunction_le_of_re_pos (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  rw [LFunction_eqOn_Afun χ hχ (by exact hs : s ∈ {s : ℂ | 0 < s.re})]
  exact norm_Afun_le χ hχ hs
theorem norm_LFunction_le_of_one_quarter_le_re (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1/4 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 5 * (N : ℝ) * (2 + ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have h1 : 1 + 1 / s.re ≤ 5 := by
    have : 1 / s.re ≤ 4 := by
      rw [div_le_iff₀ hs0]; linarith
    linarith
  have hN0 : (0:ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) :=
        norm_LFunction_le_of_re_pos χ hχ hs0
    _ ≤ (N : ℝ) * (2 + ‖s‖) * 5 := by
        have hb : (0:ℝ) ≤ 1 + 1 / s.re := by positivity
        have hs2 : ‖s‖ ≤ 2 + ‖s‖ := by linarith [norm_nonneg s]
        nlinarith [norm_nonneg s, mul_nonneg hN0 (norm_nonneg s)]
    _ = 5 * (N : ℝ) * (2 + ‖s‖) := by ring
end Abel
section TwoLine
variable {N : ℕ} [NeZero N]
private lemma sum_inv_sq_tail_le (K : ℕ) :
    ∑ j ∈ range K, (((j : ℝ) + 2) ^ 2)⁻¹ ≤ 2/3 - ((K : ℝ) + 3/2)⁻¹ := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0:ℝ) < (K : ℝ) + 3/2 := by positivity
      have h2 : (0:ℝ) < (K : ℝ) + 5/2 := by positivity
      have h3 : (0:ℝ) < ((K : ℝ) + 2) ^ 2 := by positivity
      have key : (((K : ℝ) + 2) ^ 2)⁻¹ ≤ ((K : ℝ) + 3/2)⁻¹ - ((K : ℝ) + 5/2)⁻¹ := by
        have heq : ((K : ℝ) + 3/2)⁻¹ - ((K : ℝ) + 5/2)⁻¹
            = (((K : ℝ) + 3/2) * ((K : ℝ) + 5/2))⁻¹ := by
          field_simp
          ring
        rw [heq]
        gcongr
        nlinarith
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have : ((K : ℝ) + 1) + 3/2 = (K : ℝ) + 5/2 := by ring
      rw [this]
      linarith
private lemma summable_inv_sq_shift :
    Summable fun j : ℕ => (((j : ℝ) + 2) ^ 2)⁻¹ := by
  have h := (Real.summable_nat_rpow (p := (-2:ℝ))).mpr (by norm_num)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ)) ^ ((-2):ℝ)) 2).mpr h
  refine h2.congr fun j => ?_
  have hj : (0:ℝ) < (j : ℝ) + 2 := by positivity
  have hcast : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
  rw [hcast, Real.rpow_neg hj.le, Real.rpow_two]
theorem one_third_le_norm_LFunction_of_two_le_re (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 2 ≤ s.re) : 1/3 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hsum : LSeriesSummable (χ ·) s := χ.LSeriesSummable_of_one_lt_re hs1
  have hsum1 : Summable fun n => LSeries.term (χ ·) s (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable fun n => LSeries.term (χ ·) s (n + 2) := by
    have := (summable_nat_add_iff 2).mpr hsum
    exact this
  have hsplit : LSeries (χ ·) s = LSeries.term (χ ·) s 0 + (LSeries.term (χ ·) s 1 +
      ∑' n, LSeries.term (χ ·) s (n + 2)) := by
    rw [LSeries, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have hterm0 : LSeries.term (χ ·) s 0 = 0 := LSeries.term_zero _ _
  have hterm1 : LSeries.term (χ ·) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    norm_num
  have htail : ‖∑' n, LSeries.term (χ ·) s (n + 2)‖ ≤ 2/3 := by
    have hbound : ∀ n : ℕ, ‖LSeries.term (χ ·) s (n + 2)‖ ≤ (((n : ℝ) + 2) ^ 2)⁻¹ := by
      intro n
      rw [LSeries.term_of_ne_zero (by omega : n + 2 ≠ 0), norm_div]
      have hpos : (0:ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hnorm : ‖((n + 2 : ℕ) : ℂ) ^ s‖ = ((n + 2 : ℕ) : ℝ) ^ s.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      rw [hnorm]
      have hchi : ‖χ (((n + 2 : ℕ)) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
      have hden : (((n : ℝ) + 2) ^ 2) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re := by
        have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        calc ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 2) ^ ((2:ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
          _ ≤ ((n : ℝ) + 2) ^ s.re := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact_mod_cast hs
      have hden0 : (0:ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
      calc ‖χ (((n + 2 : ℕ)) : ZMod N)‖ / ((n + 2 : ℕ) : ℝ) ^ s.re
          ≤ 1 / (((n : ℝ) + 2) ^ 2) := div_le_div₀ zero_le_one hchi hden0 hden
        _ = (((n : ℝ) + 2) ^ 2)⁻¹ := one_div _
    have hsumnorm : Summable fun n => ‖LSeries.term (χ ·) s (n + 2)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound summable_inv_sq_shift
    calc ‖∑' n, LSeries.term (χ ·) s (n + 2)‖ ≤ ∑' n, ‖LSeries.term (χ ·) s (n + 2)‖ :=
          norm_tsum_le_tsum_norm hsumnorm
      _ ≤ ∑' n : ℕ, (((n : ℝ) + 2) ^ 2)⁻¹ :=
          hsumnorm.tsum_le_tsum hbound summable_inv_sq_shift
      _ ≤ 2/3 := by
          apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
          intro K
          have := sum_inv_sq_tail_le K
          have h0 : (0:ℝ) < ((K : ℝ) + 3/2)⁻¹ := by positivity
          linarith
  rw [hsplit, hterm0, hterm1, zero_add]
  set R := ∑' n, LSeries.term (χ ·) s (n + 2)
  have := norm_add_le (1 + R) (-R)
  simp only [add_neg_cancel_right, norm_neg] at this
  have h1 : ‖(1:ℂ)‖ = 1 := norm_one
  rw [h1] at this
  linarith
end TwoLine
section PLStrip
end PLStrip
section LeftStrip
variable {N : ℕ} [NeZero N]
end LeftStrip
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section Helpers
end Helpers
section GaussModulus
variable {N : ℕ} [NeZero N]
end GaussModulus
section RightEdge
variable {N : ℕ} [NeZero N]
end RightEdge
section GammaLineOne
end GammaLineOne
section Growth
end Growth
section GammaInterp
end GammaInterp
section LeftEdge
variable {N : ℕ} [NeZero N]
end LeftEdge
section Convexity
variable {N : ℕ} [NeZero N]
end Convexity
end Carmichael
end
section
namespace Carmichael
open Complex Finset
open scoped Real
namespace Detector
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex
open scoped Real
namespace GammaStrip
lemma CGamma_def : (5184 : ℝ) = 5184 := rfl
lemma CGamma_pos : 0 < (5184 : ℝ) := by rw [CGamma_def]; norm_num
end GammaStrip
end Carmichael
end
section
namespace Carmichael
open Complex Set intervalIntegral
open scoped Real Topology Interval
section Helpers
end Helpers
section RectInt
end RectInt
section Winding
end Winding
section CauchyFormula
end CauchyFormula
section PerronKernel
end PerronKernel
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section EulerFactors
end EulerFactors
section DivisorBound
end DivisorBound
section Imprimitive
variable {N : ℕ} [NeZero N]
end Imprimitive
section ZetaRep
open MeasureTheory intervalIntegral
end ZetaRep
section ZetaHelpers
end ZetaHelpers
section ZetaEdges
end ZetaEdges
section ZetaConvexity
end ZetaConvexity
section Principal
variable {N : ℕ} [NeZero N]
end Principal
end Carmichael
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace DetectionShift
open Detector
end DetectionShift
end Carmichael
end
section
namespace Carmichael.LoggedDetector
open Real
end Carmichael.LoggedDetector
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace LoggedDetector
open Detector DetectionShift
end LoggedDetector
end Carmichael
end
section
namespace Carmichael
namespace MeanValue
open Complex MeasureTheory Finset intervalIntegral Filter
open scoped Real ComplexConjugate FourierTransform Classical
end MeanValue
end Carmichael
end
section
namespace Carmichael
namespace LargeValues
open Complex MeasureTheory Finset intervalIntegral Filter Carmichael.MeanValue
open scoped Real ComplexConjugate Classical
end LargeValues
end Carmichael
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace LoggedDetector
open Detector DetectionShift
lemma log_le_Jpar (D : ℝ) : Real.log D ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ) := Nat.le_ceil _
lemma Jpar_le {D : ℝ} (hL : 0 ≤ Real.log D) : ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) ≤ Real.log D + 1 :=
  (Nat.ceil_lt_add_one hL).le
lemma one_le_Jpar {D : ℝ} (hL : 1 ≤ Real.log D) : 1 ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ) := by
  have := log_le_Jpar D
  exact_mod_cast (show (1 : ℝ) ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ) by linarith)
lemma Jpar_le_two_mul {D : ℝ} (hL : 1 ≤ Real.log D) : ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 * Real.log D := by
  have := Jpar_le (by linarith : 0 ≤ Real.log D)
  linarith
end LoggedDetector
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
lemma norm_le_of_sq_le {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : z.re ^ 2 + z.im ^ 2 ≤ a ^ 2) :
    ‖z‖ ≤ a := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg z]
lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp
lemma log_ninety_mul_le {X : ℝ} (hX : 2 ≤ X) : Real.log (90 * X) ≤ 8 * Real.log X := by
  have hX0 : (0 : ℝ) < X := by linarith
  have h1 : Real.log (90 * X) = Real.log 90 + Real.log X :=
    Real.log_mul (by norm_num) (ne_of_gt hX0)
  have h27 : (90 : ℝ) ≤ X ^ 7 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hX 7
    nlinarith
  have h2 : Real.log 90 ≤ Real.log (X ^ 7) := Real.log_le_log (by norm_num) h27
  rw [Real.log_pow] at h2
  have := Real.log_nonneg (by linarith : (1:ℝ) ≤ X)
  push_cast at h2
  linarith
lemma one_div_fourteen_le_log : (1 / 14 : ℝ) ≤ Real.log (14 / 13) := by
  have h := Real.log_le_sub_one_of_pos (x := 13 / 14) (by norm_num)
  have h2 : Real.log (14 / 13 : ℝ) = -Real.log (13 / 14) := by
    rw [← Real.log_inv]; norm_num
  linarith
end Helpers
section Generic
theorem finite_zeros_inter_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ}
    (hw : f w ≠ 0) {S : Set ℂ} (hS : IsCompact S) : {s ∈ S | f s = 0}.Finite := by
  have hA : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hcod : f ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ := hA.preimage_zero_mem_codiscrete hw
  obtain ⟨hopen, hdiscrete⟩ := mem_codiscrete'.mp hcod
  rw [Set.preimage_compl, compl_compl] at hdiscrete
  rw [Set.preimage_compl] at hopen
  have hzc : IsClosed (f ⁻¹' {0}) := by
    rw [← compl_compl (f ⁻¹' {0})]
    exact hopen.isClosed_compl
  have hset : {s ∈ S | f s = 0} = S ∩ f ⁻¹' {0} := by
    ext s; simp
  rw [hset]
  exact (hS.inter_right hzc).finite (hdiscrete.mono Set.inter_subset_right)
theorem sum_analyticOrderNatAt_le {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hA : AnalyticOnNhd ℂ f (closedBall c (7/4))) (hM : 1 ≤ M)
    (hc : 1/6 ≤ ‖f c‖) (hbd : ∀ z ∈ sphere c (7/4 : ℝ), ‖f z‖ ≤ M)
    {F : Finset ℂ} (hF : ∀ ρ ∈ F, ρ ∈ closedBall c (13/8 : ℝ)) :
    (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ) ≤ 14 * Real.log (6 * M) := by
  have habs74 : |(7/4 : ℝ)| = 7/4 := by norm_num
  have habs138 : |(13/8 : ℝ)| = 13/8 := by norm_num
  have hfc : f c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; linarith
  have hfc0 : (0:ℝ) < ‖f c‖ := lt_of_lt_of_le (by norm_num) hc
  have hsub : closedBall c (13/8 : ℝ) ⊆ closedBall c (7/4 : ℝ) :=
    closedBall_subset_closedBall (by norm_num)
  have hne_top : ∀ ρ ∈ closedBall c (7/4 : ℝ), analyticOrderAt f ρ ≠ ⊤ := by
    intro ρ hρ htop
    have hev : f =ᶠ[𝓝 ρ] 0 := by
      filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz using hz
    have hEq : Set.EqOn f 0 (closedBall c (7/4 : ℝ)) :=
      hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall c (7/4 : ℝ)).isPreconnected hρ hev
    exact hfc (hEq (mem_closedBall_self (by norm_num)))
  have hA74 : AnalyticOnNhd ℂ f (closedBall c |(7/4 : ℝ)|) := by rwa [habs74]
  have hbd' : ∀ z ∈ sphere c |(7/4 : ℝ)|, ‖f z‖ ≤ M := by rwa [habs74]
  have J := hA74.sum_divisor_le (r := 13/8) (R := 7/4)
    (by norm_num) (by norm_num) hM hfc hbd'
  rw [habs138] at J
  have hA138 : AnalyticOnNhd ℂ f (closedBall c (13/8 : ℝ)) := hA.mono hsub
  set D := MeromorphicOn.divisor f (closedBall c (13/8 : ℝ)) with hD
  have hDapply : ∀ ρ ∈ closedBall c (13/8 : ℝ), D ρ = (analyticOrderNatAt f ρ : ℤ) := by
    intro ρ hρ
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA138 hρ, ← Nat.cast_analyticOrderNatAt (hne_top ρ (hsub hρ))]
    rfl
  have hDnn : ∀ u : ℂ, 0 ≤ D u := by
    intro u
    by_cases hu : u ∈ closedBall c (13/8 : ℝ)
    · rw [hDapply u hu]; positivity
    · rw [hD, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hsupp := D.finiteSupport (isCompact_closedBall c (13/8 : ℝ))
  have hkey : (∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) ≤ ∑ᶠ u, D u := by
    have h1 : ∑ᶠ u, D u = ∑ u ∈ F ∪ hsupp.toFinset, D u := by
      apply finsum_eq_sum_of_support_subset
      intro x hx
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact Or.inr (hsupp.mem_toFinset.mpr hx)
    have h2 : (∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) = ∑ ρ ∈ F, D ρ :=
      Finset.sum_congr rfl fun ρ hρ => (hDapply ρ (hF ρ hρ)).symm
    have h3 : ∑ ρ ∈ F, D ρ ≤ ∑ u ∈ F ∪ hsupp.toFinset, D u :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun u _ _ => hDnn u
    rw [h2, h1]; exact h3
  have hcast : (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ)
      = ((∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) : ℝ) := by push_cast; rfl
  have hlogpos : (0:ℝ) < Real.log ((7/4) / (13/8)) := by
    have : ((7:ℝ)/4) / (13/8) = 14/13 := by norm_num
    rw [this]; linarith [one_div_fourteen_le_log]
  have hnum : Real.log (M / ‖f c‖) ≤ Real.log (6 * M) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hfc0]
    nlinarith
  have hden : Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8)) ≤ 14 * Real.log (6 * M) := by
    rcases le_or_gt (Real.log (M / ‖f c‖)) 0 with hle | hgt
    · have h6M : (0:ℝ) ≤ Real.log (6 * M) :=
        Real.log_nonneg (by nlinarith)
      have : Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle hlogpos.le
      linarith
    · have h1413 : ((7:ℝ)/4) / (13/8) = 14/13 := by norm_num
      have hb : (1/14 : ℝ) ≤ Real.log ((7/4) / (13/8)) := by
        rw [h1413]; exact one_div_fourteen_le_log
      calc Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8))
          ≤ Real.log (M / ‖f c‖) / (1/14) :=
            div_le_div_of_nonneg_left hgt.le (by norm_num) hb
        _ = 14 * Real.log (M / ‖f c‖) := by ring
        _ ≤ 14 * Real.log (6 * M) := by linarith
  calc (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ)
      = ((∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) : ℝ) := hcast
    _ ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by exact_mod_cast hkey
    _ ≤ Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8)) := J
    _ ≤ 14 * Real.log (6 * M) := hden
end Generic
section ZeroBox
variable {N : ℕ} [NeZero N]
lemma isCompact_box (σ T : ℝ) :
    IsCompact {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
  have hclosed : IsClosed {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
    have h1 : IsClosed {s : ℂ | σ ≤ s.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {s : ℂ | s.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {s : ℂ | |s.im| ≤ T} :=
      isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    have : {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T}
        = {s : ℂ | σ ≤ s.re} ∩ ({s : ℂ | s.re ≤ 1} ∩ {s : ℂ | |s.im| ≤ T}) := by
      ext s; simp
    rw [this]
    exact h1.inter (h2.inter h3)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) (|σ| + 1 + |T|))
    hclosed ?_
  intro s hs
  obtain ⟨h1, h2, h3⟩ := hs
  simp only [mem_closedBall, dist_zero_right]
  have hre : |s.re| ≤ |σ| + 1 := by
    rcases abs_cases σ with ⟨hσ, _⟩ | ⟨hσ, _⟩ <;> rcases abs_cases s.re with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      linarith
  have him : |s.im| ≤ |T| := le_trans h3 (le_abs_self T)
  linarith [norm_le_abs_re_add_abs_im s]
lemma differentiable_eulerFactor (N : ℕ) : Differentiable ℂ ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) := by
  have heq : (fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ)) = ∏ p ∈ N.primeFactors, fun s : ℂ => (1 - (p : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply]
  rw [heq]
  apply Differentiable.finsetProd
  intro p _
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors ‹p ∈ N.primeFactors›).ne_zero
  exact (differentiable_const 1).sub ((differentiable_id.neg).const_cpow (Or.inl hp0))
lemma eulerFactor_ne_zero {N : ℕ} {s : ℂ} (hs : 0 < s.re) : (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (0:ℝ) < (p:ℝ) := by positivity
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [show ((p:ℕ):ℂ) = ((p:ℝ):ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp2.trans_lt' one_lt_two
    · simpa using hs
  intro h
  rw [sub_eq_zero] at h
  rw [← h] at hnorm
  simp at hnorm
theorem finite_LZerosBox (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    (({s₉ : ℂ | (σ : ℝ) ≤ s₉.re ∧ s₉.re ≤ 1 ∧ |s₉.im| ≤ (T : ℝ) ∧ s₉ ≠ 1 ∧ DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite := by
  have hbox := isCompact_box σ T
  by_cases hχ : χ = 1
  ·
    subst hχ
    have hE : {s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} | (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) = 0}.Finite :=
      finite_zeros_inter_compact (differentiable_eulerFactor N)
        (w := 2) (eulerFactor_ne_zero (by norm_num)) hbox
    have hZ : ({s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} ∩ riemannZetaZeros).Finite :=
      hbox.inter_riemannZetaZeros_finite
    apply (hE.union hZ).subset
    rintro s ⟨h1, h2, h3, h4, h5⟩
    have hLs : (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) * riemannZeta s = 0 := by
      rw [← DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h4]
      exact h5
    rcases mul_eq_zero.mp hLs with h | h
    · exact Or.inl ⟨⟨h1, h2, h3⟩, h⟩
    · exact Or.inr ⟨⟨h1, h2, h3⟩, h⟩
  ·
    have hL2 : DirichletCharacter.LFunction χ 2 ≠ 0 := by
      intro h
      have := one_third_le_norm_LFunction_of_two_le_re χ (s := 2) (by norm_num)
      rw [h, norm_zero] at this
      linarith
    apply (finite_zeros_inter_compact (DirichletCharacter.differentiable_LFunction hχ)
      hL2 hbox).subset
    rintro s ⟨h1, h2, h3, _, h5⟩
    exact ⟨⟨h1, h2, h3⟩, h5⟩
@[simp] lemma mem_zeroFinset {χ : DirichletCharacter ℂ N} {σ T : ℝ} {ρ : ℂ} :
    ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ) ↔
      σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T ∧ ρ ≠ 1 ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  rw [Set.Finite.mem_toFinset]
  rfl
end ZeroBox
section Eta
private lemma norm_etaTerm_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.zero_mod, Nat.cast_zero, zero_mul, norm_zero]
    positivity
  · have h1 : ‖((k % 2 : ℕ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_natCast]
      exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt k (by norm_num))
    calc ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖
        = ‖((k % 2 : ℕ) : ℂ)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ :=
          norm_mul _ _
      _ ≤ 1 * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul h1 (norm_cpow_sub_cpow_le hs hk) (norm_nonneg _) (by norm_num)
      _ = ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
private lemma summable_norm_etaTerm {s : ℂ} (hs : 0 < s.re) :
    Summable fun k => ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_etaTerm_le hs)
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
lemma norm_etaFun_le {s : ℂ} (hs : 0 < s.re) : ‖(∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_etaTerm hs
  calc ‖(∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ ∑' k, ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_etaTerm_le hs)
          ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
    _ = ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
        exact Real.tsum_le_of_sum_range_le
          (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sum_range_rpow_le hs)
lemma norm_etaFun_le_of_one_quarter_le_re {s : ℂ} (hs : 1/4 ≤ s.re) :
    ‖(∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ 5 * (2 + ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have h1 : 1 + 1 / s.re ≤ 5 := by
    have : 1 / s.re ≤ 4 := by rw [div_le_iff₀ hs0]; linarith
    linarith
  have h2 := norm_etaFun_le hs0
  nlinarith [norm_nonneg s, norm_nonneg ((∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))]
private lemma eta_abel {s : ℂ} (hs : s ≠ 0) (M : ℕ) :
    ∑ n ∈ range (M + 1), (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s)
      = (∑ k ∈ range M, ((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) + ((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero =>
      simp [Complex.zero_cpow (neg_ne_zero.mpr hs)]
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := (fun (k : ℕ) => (((k % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)))]
      rcases Nat.even_or_odd M with hM | hM
      · have h1 : M % 2 = 0 := Nat.even_iff.mp hM
        have h2 : (M + 1) % 2 = 1 := by omega
        have h3 : (-1 : ℂ) ^ (M + 1 + 1) = 1 :=
          Even.neg_one_pow (Nat.even_iff.mpr (by omega))
        rw [h1, h2, h3]
        push_cast
        ring
      · have h1 : M % 2 = 1 := Nat.odd_iff.mp hM
        have h2 : (M + 1) % 2 = 0 := by omega
        have h3 : (-1 : ℂ) ^ (M + 1 + 1) = -1 :=
          Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        rw [h1, h2, h3]
        push_cast
        ring
private lemma etaFun_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ) = (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hsne : s ≠ 0 := by
    intro h; rw [h] at hs0; simp at hs0
  have hsummable : Summable (fun n : ℕ => ((n : ℕ) : ℂ) ^ (-s)) := by
    have h := Complex.summable_one_div_nat_cpow.mpr hs
    refine h.congr fun n => ?_
    rw [Complex.cpow_neg, one_div]
  have hzeta : HasSum (fun n : ℕ => ((n : ℕ) : ℂ) ^ (-s)) (riemannZeta s) := by
    have h1 : riemannZeta s = ∑' n : ℕ, ((n : ℕ) : ℂ) ^ (-s) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs]
      exact tsum_congr fun n => by rw [Complex.cpow_neg, one_div]
    rw [h1]
    exact hsummable.hasSum
  set Z := riemannZeta s with hZ
  set w := (2:ℂ) ^ (-s) with hw
  have heven : HasSum (fun k : ℕ => ((2 * k : ℕ) : ℂ) ^ (-s)) (w * Z) := by
    have h := hzeta.mul_left w
    have heq : (fun k : ℕ => w * ((k : ℕ) : ℂ) ^ (-s))
        = fun k : ℕ => ((2 * k : ℕ) : ℂ) ^ (-s) := by
      funext k
      have hcast : ((2 * k : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * ((k : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, natCast_mul_natCast_cpow]
      norm_num [hw]
    rwa [heq] at h
  have hoddsummable : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
      intro a b h
      simp only at h
      omega
    exact (hsummable.comp_injective hinj).congr fun k => rfl
  have hodd : HasSum (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) (Z - w * Z) := by
    have h := hoddsummable.hasSum
    have hcomb := HasSum.even_add_odd (f := fun n : ℕ => ((n : ℕ) : ℂ) ^ (-s)) heven h
    have huniq := hzeta.unique hcomb
    have hO : ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s) = Z - w * Z := by
      linear_combination -huniq
    rwa [hO] at h
  have hetasum : HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s))
      ((1 - 2 * w) * Z) := by
    have he2 : HasSum (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1) * ((2 * k : ℕ) : ℂ) ^ (-s))
        (-(w * Z)) := by
      have h := heven.neg
      have heq : (fun k : ℕ => -(((2 * k : ℕ) : ℂ) ^ (-s)))
          = fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1) * ((2 * k : ℕ) : ℂ) ^ (-s) := by
        funext k
        have hp : (-1 : ℂ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, by ring⟩
        rw [hp]; ring
      rwa [heq] at h
    have ho2 : HasSum (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1 + 1) * ((2 * k + 1 : ℕ) : ℂ) ^ (-s))
        (Z - w * Z) := by
      have h := hodd
      have heq : (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s))
          = fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1 + 1) * ((2 * k + 1 : ℕ) : ℂ) ^ (-s) := by
        funext k
        have hp : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
        rw [hp]; ring
      rwa [heq] at h
    have h := HasSum.even_add_odd
      (f := fun n : ℕ => (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s)) he2 ho2
    have heq : -(w * Z) + (Z - w * Z) = (1 - 2 * w) * Z := by ring
    rwa [heq] at h
  have h1 : Tendsto (fun M : ℕ => ∑ n ∈ range (M + 1), (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 ((1 - 2 * w) * Z)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hetasum.tendsto_sum_nat
  have h2 : Tendsto (fun M : ℕ => (∑ k ∈ range M, ((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ))
      + ((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 ((1 - 2 * w) * Z)) := by
    refine h1.congr fun M => ?_
    exact eta_abel hsne M
  have h3 : Tendsto (fun M : ℕ => ∑ k ∈ range M, ((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) atTop (𝓝 ((∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) :=
    ((summable_norm_etaTerm hs0).of_norm).hasSum.tendsto_sum_nat
  have h4 : Tendsto (fun M : ℕ => ((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ M : ℕ, ‖((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)‖ ≤ (M : ℝ) ^ (-s.re) := by
      intro M
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp [Complex.zero_cpow (neg_ne_zero.mpr hsne), Real.zero_rpow (ne_of_lt (by linarith : -s.re < 0))]
      · rw [norm_mul]
        have hM0 : (0:ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hnn : ‖((M : ℕ) : ℂ) ^ (-s)‖ = (M : ℝ) ^ (-s.re) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0, Complex.neg_re]
        rw [hnn]
        have h1' : ‖((M % 2 : ℕ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_natCast]
          exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt M (by norm_num))
        nlinarith [Real.rpow_nonneg hM0.le (-s.re)]
    have htend : Tendsto (fun M : ℕ => (M : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs0
      exact hbase.comp tendsto_natCast_atTop_atTop
    exact squeeze_zero_norm hb htend
  have h5 := h3.add h4
  rw [add_zero] at h5
  have hfinal := tendsto_nhds_unique h2 h5
  have h2pow : (2:ℂ) ^ ((1:ℂ) - s) = 2 * w := by
    rw [hw, show (1:ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0), Complex.cpow_one]
  rw [h2pow]
  exact hfinal.symm
private lemma differentiableOn_etaFun :
    DifferentiableOn ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) (Metric.ball s₀ r) by
    exact (h.differentiableAt (Metric.ball_mem_nhds s₀ hrpos)).differentiableWithinAt
  have hre : ∀ w ∈ Metric.ball s₀ r, r ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
    have h2 : |(w - s₀).re| < r := lt_of_le_of_lt h1 hw
    rw [Complex.sub_re, abs_lt] at h2
    linarith [h2.1]
  have hnorm : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ ‖s₀‖ + r := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + r := by linarith
  refine differentiableOn_tsum_of_summable_norm
    (u := fun k : ℕ => (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1))
    ?_ ?_ Metric.isOpen_ball ?_
  · exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (fun s : ℂ => ((((0 : ℕ) % 2 : ℕ) : ℂ) * (((0 : ℕ) : ℂ) ^ (-(s : ℂ)) - (((0 : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) = fun _ => 0 := by
        funext w
        simp
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => ((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) := by
        try beta_reduce
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(w : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(w : ℂ))) : ℂ)‖ ≤ ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_etaTerm_le hwre k
      _ ≤ (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -w.re - 1 ≠ 0), Real.zero_rpow (ne_of_lt (by linarith) : -r - 1 ≠ 0), mul_zero, mul_zero]
          · have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hrw : (k : ℝ) ^ (-w.re - 1) ≤ (k : ℝ) ^ (-r - 1) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [hre w hw])
            have h3 : (0:ℝ) ≤ (k : ℝ) ^ (-w.re - 1) := Real.rpow_nonneg (by positivity) _
            have h4 : (0:ℝ) ≤ ‖s₀‖ + r := by positivity
            exact mul_le_mul (hnorm w hw) hrw h3 h4
lemma isPreconnected_rePos_compl_one :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hA : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hB : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hC : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hD : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA : IsPreconnected (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im})) := by
    apply IsPreconnected.union ((1/2 : ℂ) + (1/2) * I) _ _ hC hA
    · exact ⟨by simp, by simp; norm_num⟩
    · exact ⟨by simp, by simp⟩
  have hCAB : IsPreconnected ((({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}))
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0})) := by
    apply IsPreconnected.union ((1/2 : ℂ) - (1/2) * I) _ _ hCA hB
    · apply Set.mem_union_left
      exact ⟨by simp, by simp; norm_num⟩
    · exact ⟨by simp, by simp⟩
  have hAll : IsPreconnected (((({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}))
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0})) ∪ {s : ℂ | 1 < s.re}) := by
    apply IsPreconnected.union ((2 : ℂ) + I) _ _ hCAB hD
    · apply Set.mem_union_left
      apply Set.mem_union_right
      exact ⟨by simp, by simp⟩
    · show (1:ℝ) < ((2:ℂ) + I).re
      simp
  have hset : {s : ℂ | 0 < s.re ∧ s ≠ 1}
      = ((({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
        ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}))
        ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0})) ∪ {s : ℂ | 1 < s.re} := by
    ext s
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inl (Or.inr ⟨h1, him⟩)
      · rcases lt_trichotomy s.re 1 with hre | hre | hre
        · exact Or.inl (Or.inl (Or.inl ⟨h1, hre⟩))
        · exact absurd (Complex.ext hre him) h2
        · exact Or.inr hre
      · exact Or.inl (Or.inl (Or.inr ⟨h1, him⟩))
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h1)
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨by linarith, fun h => by rw [h] at h1; simp at h1⟩
  rw [hset]
  exact hAll
lemma etaFun_eqOn :
    Set.EqOn (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) (fun s => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s)
      {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    have h2 : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
    have hset : {s : ℂ | 0 < s.re ∧ s ≠ 1} = {s : ℂ | 0 < s.re} ∩ {s : ℂ | s ≠ 1} := rfl
    rw [hset]
    exact hopen0.inter h2
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2:ℂ))
    ?_ ?_ isPreconnected_rePos_compl_one ?_ ?_
  · exact (differentiableOn_etaFun.analyticOnNhd hopen0).mono (fun s hs => hs.1)
  · apply DifferentiableOn.analyticOnNhd _ hopen
    intro s hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) s := by
      have h := ((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow
        (Or.inl (by norm_num : (2:ℂ) ≠ 0))
      exact (differentiableAt_const 1).sub (h s)
    exact (h1.mul (differentiableAt_riemannZeta hs.2)).differentiableWithinAt
  · constructor
    · show (0:ℝ) < (2:ℂ).re
      norm_num
    · norm_num
  · have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2:ℂ) := by
      have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      apply ho.mem_nhds
      show (1:ℝ) < (2:ℂ).re
      norm_num
    filter_upwards [hmem] with z hz
    exact etaFun_eq_of_one_lt_re hz
lemma etaFun_two_ne_zero : (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(2 : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(2 : ℂ))) : ℂ) : ℂ) ≠ 0 := by
  have h2 : (1:ℝ) < (2:ℂ).re := by norm_num
  rw [etaFun_eq_of_one_lt_re h2]
  apply mul_ne_zero
  · have h : (1:ℂ) - 2 = -1 := by norm_num
    rw [h, Complex.cpow_neg_one]
    norm_num
  · intro h
    have h13 := one_third_le_norm_LFunction_of_two_le_re (N := 1)
      (1 : DirichletCharacter ℂ 1) (s := 2) (by norm_num)
    rw [DirichletCharacter.LFunction_modOne_eq, h, norm_zero] at h13
    linarith
lemma analyticOrderAt_etaFun_ne_top {ρ : ℂ} (hρ : 0 < ρ.re) :
    analyticOrderAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ ≠ ⊤ := by
  intro htop
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) {s : ℂ | 0 < s.re} :=
    differentiableOn_etaFun.analyticOnNhd hopen0
  have hev : (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) =ᶠ[𝓝 ρ] 0 := by
    filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz using hz
  have hEq : Set.EqOn (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) 0 {s : ℂ | 0 < s.re} :=
    hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_gt 0).isPreconnected hρ hev
  have h2mem : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  exact etaFun_two_ne_zero (hEq h2mem)
private lemma analyticOrderAt_etaFun_decomp {ρ : ℂ} (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ
      = analyticOrderAt (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) ρ
        + analyticOrderAt riemannZeta ρ := by
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    have h1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
    exact h1.inter h2
  have hmem : ρ ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1} := ⟨hρ, hρ1⟩
  have hev : (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) =ᶠ[𝓝 ρ] fun s => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact etaFun_eqOn hz
  have hfac : AnalyticAt ℂ (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) ρ := by
    have h : Differentiable ℂ (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) :=
      (differentiable_const 1).sub
        (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow
          (Or.inl (by norm_num : (2:ℂ) ≠ 0)))
    exact h.analyticAt ρ
  have hζ : AnalyticAt ℂ riemannZeta ρ := by
    have hopen1 : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
    have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hd.analyticAt (hopen1.mem_nhds hρ1)
  rw [analyticOrderAt_congr hev]
  have hprod : (fun s : ℂ => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s)
      = (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta := rfl
  rw [hprod]
  exact analyticOrderAt_mul hfac hζ
lemma analyticOrderNatAt_zeta_le_etaFun {ρ : ℂ} (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ := by
  have hle : analyticOrderAt riemannZeta ρ ≤ analyticOrderAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ := by
    rw [analyticOrderAt_etaFun_decomp hρ hρ1]
    exact le_add_self
  exact ENat.toNat_le_toNat hle (analyticOrderAt_etaFun_ne_top hρ)
end Eta
section Disks
lemma disk_re_ge {t₀ : ℝ} {z : ℂ} (hz : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :
    1/4 ≤ z.re := by
  rw [mem_closedBall, Complex.dist_eq] at hz
  have h := Complex.abs_re_le_norm (z - ((2:ℂ) + t₀ * I))
  have hre : (z - ((2:ℂ) + t₀ * I)).re = z.re - 2 := by simp
  rw [hre] at h
  have := abs_le.mp (le_trans h hz)
  linarith [this.1]
lemma norm_center_le (t₀ : ℝ) : ‖(2:ℂ) + t₀ * I‖ ≤ 2 + |t₀| := by
  calc ‖(2:ℂ) + t₀ * I‖ ≤ ‖(2:ℂ)‖ + ‖(t₀:ℂ) * I‖ := norm_add_le _ _
    _ = 2 + |t₀| := by simp
lemma disk_norm_le {t₀ : ℝ} {z : ℂ} (hz : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :
    ‖z‖ ≤ |t₀| + 15/4 := by
  rw [mem_closedBall, Complex.dist_eq] at hz
  calc ‖z‖ = ‖(z - ((2:ℂ) + t₀ * I)) + ((2:ℂ) + t₀ * I)‖ := by ring_nf
    _ ≤ ‖z - ((2:ℂ) + t₀ * I)‖ + ‖(2:ℂ) + t₀ * I‖ := norm_add_le _ _
    _ ≤ 7/4 + (2 + |t₀|) := add_le_add hz (norm_center_le t₀)
    _ = |t₀| + 15/4 := by ring
lemma re_center (t₀ : ℝ) : ((2:ℂ) + t₀ * I).re = 2 := by simp
theorem sum_ord_LFunction_disk_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (t₀ : ℝ) {F : Finset ℂ}
    (hF : ∀ ρ ∈ F, ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)) :
    (∑ ρ ∈ F, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
      ≤ 112 * Real.log (N * (|t₀| + 2)) := by
  have hN1 : (1:ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have ht0 : (0:ℝ) ≤ |t₀| := abs_nonneg t₀
  have hX2 : (2:ℝ) ≤ N * (|t₀| + 2) := by nlinarith
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hM : (1:ℝ) ≤ 15 * N * (|t₀| + 2) := by nlinarith
  have hlow : 1/6 ≤ ‖DirichletCharacter.LFunction χ ((2:ℂ) + t₀ * I)‖ := by
    have h13 := one_third_le_norm_LFunction_of_two_le_re χ
      (s := (2:ℂ) + t₀ * I) (by rw [re_center])
    linarith
  have hbd : ∀ z ∈ sphere ((2:ℂ) + t₀ * I) (7/4 : ℝ),
      ‖DirichletCharacter.LFunction χ z‖ ≤ 15 * N * (|t₀| + 2) := by
    intro z hz
    have hz' : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ) := sphere_subset_closedBall hz
    have h1 := norm_LFunction_le_of_one_quarter_le_re χ hχ (disk_re_ge hz')
    have h2 := disk_norm_le hz'
    nlinarith
  have key := sum_analyticOrderNatAt_le hA hM hlow hbd hF
  have hlog : Real.log (6 * (15 * N * (|t₀| + 2))) ≤ 8 * Real.log (N * (|t₀| + 2)) := by
    have h : (6:ℝ) * (15 * N * (|t₀| + 2)) = 90 * (N * (|t₀| + 2)) := by ring
    rw [h]
    exact log_ninety_mul_le hX2
  linarith
theorem sum_ord_etaFun_disk_le (t₀ : ℝ) {F : Finset ℂ}
    (hF : ∀ ρ ∈ F, ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)) :
    (∑ ρ ∈ F, analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) ≤ 112 * Real.log (|t₀| + 2) := by
  have ht0 : (0:ℝ) ≤ |t₀| := abs_nonneg t₀
  have hX2 : (2:ℝ) ≤ |t₀| + 2 := by linarith
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) := by
    apply (differentiableOn_etaFun.analyticOnNhd hopen0).mono
    intro z hz
    have := disk_re_ge hz
    show (0:ℝ) < z.re
    linarith
  have hM : (1:ℝ) ≤ 15 * (|t₀| + 2) := by nlinarith
  have hlow : 1/6 ≤ ‖(∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(((2:ℂ) + t₀ * I) : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(((2:ℂ) + t₀ * I) : ℂ))) : ℂ) : ℂ)‖ := by
    have hre1 : (1:ℝ) < ((2:ℂ) + t₀ * I).re := by rw [re_center]; norm_num
    rw [etaFun_eq_of_one_lt_re hre1, norm_mul]
    have hζ : 1/3 ≤ ‖riemannZeta ((2:ℂ) + t₀ * I)‖ := by
      have h13 := one_third_le_norm_LFunction_of_two_le_re (N := 1)
        (1 : DirichletCharacter ℂ 1) (s := (2:ℂ) + t₀ * I) (by rw [re_center])
      rwa [DirichletCharacter.LFunction_modOne_eq] at h13
    have hfac : 1/2 ≤ ‖1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := by
      have hnorm : ‖(2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ = 1/2 := by
        have hb : (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))
            = ((2:ℝ):ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I)) := by norm_num
        have hre : ((1:ℂ) - ((2:ℂ) + t₀ * I)).re = -1 := by
          simp
          norm_num
        rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2), hre, Real.rpow_neg_one]
        norm_num
      calc (1/2 : ℝ) = ‖(1:ℂ)‖ - 1/2 := by simp; norm_num
        _ = ‖(1:ℂ)‖ - ‖(2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := by rw [hnorm]
        _ ≤ ‖1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := norm_sub_norm_le _ _
    nlinarith [norm_nonneg (1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))), norm_nonneg (riemannZeta ((2:ℂ) + t₀ * I))]
  have hbd : ∀ z ∈ sphere ((2:ℂ) + t₀ * I) (7/4 : ℝ), ‖(∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(z : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(z : ℂ))) : ℂ) : ℂ)‖ ≤ 15 * (|t₀| + 2) := by
    intro z hz
    have hz' : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ) := sphere_subset_closedBall hz
    have h1 := norm_etaFun_le_of_one_quarter_le_re (disk_re_ge hz')
    have h2 := disk_norm_le hz'
    nlinarith
  have key := sum_analyticOrderNatAt_le hA hM hlow hbd hF
  have hlog : Real.log (6 * (15 * (|t₀| + 2))) ≤ 8 * Real.log (|t₀| + 2) := by
    have h : (6:ℝ) * (15 * (|t₀| + 2)) = 90 * (|t₀| + 2) := by ring
    rw [h]
    exact log_ninety_mul_le hX2
  linarith
end Disks
section BoxCount
private lemma round_mem_Icc {T : ℝ} (_hT : 1 ≤ T) {γ : ℝ} (hγ : |γ| ≤ T) :
    round γ ∈ Finset.Icc (-⌈T⌉) ⌈T⌉ := by
  have h1 : |γ - round γ| ≤ 1/2 := abs_sub_round γ
  have h2 : |(round γ : ℝ)| ≤ T + 1/2 := by
    have h0 : (round γ : ℝ) = γ - (γ - round γ) := by ring
    rw [h0]
    calc |γ - (γ - (round γ : ℝ))| ≤ |γ| + |γ - (round γ : ℝ)| := abs_sub _ _
      _ ≤ T + 1/2 := add_le_add hγ h1
  have hceil : T ≤ (⌈T⌉ : ℝ) := Int.le_ceil T
  rw [Finset.mem_Icc]
  constructor
  · have hlow : -(T + 1/2) ≤ (round γ : ℝ) := neg_le_of_abs_le h2
    have hlt : (-(⌈T⌉ : ℝ)) - 1 < (round γ : ℝ) := by linarith
    have hz : -⌈T⌉ - 1 < round γ := by exact_mod_cast hlt
    omega
  · have hup : (round γ : ℝ) ≤ T + 1/2 := le_of_abs_le h2
    have hlt : (round γ : ℝ) < (⌈T⌉ : ℝ) + 1 := by linarith
    have hz : round γ < ⌈T⌉ + 1 := by exact_mod_cast hlt
    omega
private lemma mem_fiber_ball {ρ : ℂ} (h1 : 1/2 ≤ ρ.re) (h2 : ρ.re ≤ 1) :
    ρ ∈ closedBall ((2:ℂ) + (round ρ.im : ℝ) * I) (13/8 : ℝ) := by
  rw [mem_closedBall, Complex.dist_eq]
  apply norm_le_of_sq_le (by norm_num)
  have hre : (ρ - ((2:ℂ) + (round ρ.im : ℝ) * I)).re = ρ.re - 2 := by simp
  have him : (ρ - ((2:ℂ) + (round ρ.im : ℝ) * I)).im = ρ.im - round ρ.im := by simp
  rw [hre, him]
  have ha : |ρ.im - round ρ.im| ≤ 1/2 := abs_sub_round ρ.im
  have hb : (ρ.im - (round ρ.im : ℝ)) ^ 2 ≤ (1/2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  nlinarith
private lemma box_count_core {f : ℂ → ℂ} {A : ℝ} (hA : 1 ≤ A)
    (hdisk : ∀ t₀ : ℝ, ∀ F : Finset ℂ,
      (∀ ρ ∈ F, ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)) →
      (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ) ≤ 112 * Real.log (A * (|t₀| + 2)))
    {T : ℝ} (hT : 1 ≤ T) {G : Finset ℂ}
    (hG : ∀ ρ ∈ G, 1/2 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) :
    (∑ ρ ∈ G, analyticOrderNatAt f ρ : ℝ) ≤ 1120 * T * Real.log (A * (T + 2)) := by
  have hT0 : (0:ℝ) < T := by linarith
  have hA2 : (2:ℝ) ≤ A * (T + 2) := by nlinarith
  have hlogpos : (0:ℝ) ≤ Real.log (A * (T + 2)) := Real.log_nonneg (by linarith)
  have hmaps : ∀ ρ ∈ G, round ρ.im ∈ Finset.Icc (-⌈T⌉) ⌈T⌉ := fun ρ hρ =>
    round_mem_Icc hT (hG ρ hρ).2.2
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun ρ => (analyticOrderNatAt f ρ : ℝ))
  rw [← hfib]
  have hfiber : ∀ k ∈ Finset.Icc (-⌈T⌉) ⌈T⌉,
      (∑ ρ ∈ G.filter (fun ρ => round ρ.im = k), (analyticOrderNatAt f ρ : ℝ))
        ≤ 224 * Real.log (A * (T + 2)) := by
    intro k hk
    have hin : ∀ ρ ∈ G.filter (fun ρ => round ρ.im = k),
        ρ ∈ closedBall ((2:ℂ) + (k : ℝ) * I) (13/8 : ℝ) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have hmem := mem_fiber_ball (hG ρ hρ.1).1 (hG ρ hρ.1).2.1
      rwa [hρ.2] at hmem
    have hd := hdisk (k : ℝ) _ hin
    have hkT : |(k : ℝ)| ≤ T + 1 := by
      rw [Finset.mem_Icc] at hk
      have hu : (k : ℝ) ≤ (⌈T⌉ : ℝ) := by exact_mod_cast hk.2
      have hl : (-(⌈T⌉ : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hc : (⌈T⌉ : ℝ) < T + 1 := Int.ceil_lt_add_one T
      rw [abs_le]
      constructor <;> linarith
    have harg0 : (0:ℝ) < A * (|(k : ℝ)| + 2) := by
      nlinarith [abs_nonneg (k : ℝ)]
    have hlog1 : Real.log (A * (|(k : ℝ)| + 2)) ≤ Real.log (2 * (A * (T + 2))) := by
      apply Real.log_le_log harg0
      nlinarith [abs_nonneg (k : ℝ)]
    have hlog2 : Real.log (2 * (A * (T + 2))) = Real.log 2 + Real.log (A * (T + 2)) :=
      Real.log_mul (by norm_num) (by nlinarith)
    have hlog3 : Real.log 2 ≤ Real.log (A * (T + 2)) :=
      Real.log_le_log (by norm_num) hA2
    linarith
  calc ∑ k ∈ Finset.Icc (-⌈T⌉) ⌈T⌉,
        ∑ ρ ∈ G.filter (fun ρ => round ρ.im = k), (analyticOrderNatAt f ρ : ℝ)
      ≤ ∑ _k ∈ Finset.Icc (-⌈T⌉) ⌈T⌉, (224 * Real.log (A * (T + 2))) :=
        Finset.sum_le_sum hfiber
    _ = ((Finset.Icc (-⌈T⌉) ⌈T⌉).card : ℝ) * (224 * Real.log (A * (T + 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * T) * (224 * Real.log (A * (T + 2))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hnn : (0:ℤ) ≤ 2 * ⌈T⌉ + 1 := by
          have : (1:ℤ) ≤ ⌈T⌉ := by exact_mod_cast (le_trans hT (Int.le_ceil T) : (1:ℝ) ≤ ⌈T⌉)
          omega
        have hcardeq : (Finset.Icc (-⌈T⌉) ⌈T⌉).card = (2 * ⌈T⌉ + 1).toNat := by
          rw [Int.card_Icc]
          congr 1
          ring
        have h0 : ((2 * ⌈T⌉ + 1).toNat : ℤ) = 2 * ⌈T⌉ + 1 := Int.toNat_of_nonneg hnn
        have h2 : ((2 * ⌈T⌉ + 1).toNat : ℝ) = 2 * (⌈T⌉ : ℝ) + 1 := by
          exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h0
        rw [hcardeq, h2]
        have hc : (⌈T⌉ : ℝ) < T + 1 := Int.ceil_lt_add_one T
        linarith
    _ = 1120 * T * Real.log (A * (T + 2)) := by ring
private lemma analyticOrderAt_trivChar_decomp {N : ℕ} [NeZero N] {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    analyticOrderAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) ρ
      = analyticOrderAt ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) ρ + analyticOrderAt riemannZeta ρ := by
  have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
  have hev : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
      =ᶠ[𝓝 ρ] fun s => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) * riemannZeta s := by
    filter_upwards [hopen.mem_nhds hρ1] with z hz
    have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hz
    simpa [DirichletCharacter.LFunctionTrivChar] using h
  have hE : AnalyticAt ℂ ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) ρ := (differentiable_eulerFactor N).analyticAt ρ
  have hζ : AnalyticAt ℂ riemannZeta ρ := by
    have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds hρ1)
  rw [analyticOrderAt_congr hev]
  have hprod : (fun s : ℂ => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) * riemannZeta s)
      = (fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ)) * riemannZeta := rfl
  rw [hprod]
  exact analyticOrderAt_mul hE hζ
lemma analyticOrderNatAt_trivChar_eq {N : ℕ} [NeZero N] {ρ : ℂ}
    (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) ρ
      = analyticOrderNatAt riemannZeta ρ := by
  have hE : AnalyticAt ℂ ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) ρ := (differentiable_eulerFactor N).analyticAt ρ
  have hE0 : analyticOrderAt ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) ρ = 0 :=
    hE.analyticOrderAt_eq_zero.mpr (eulerFactor_ne_zero hρ)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_trivChar_decomp hρ1, hE0, zero_add]
theorem zeroCountBox_one_le {T : ℝ} (hT : 1 ≤ T) :
    ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 1120 * T * Real.log (T + 2) := by
  have hcast : ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      = ∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  have hstep : ∀ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
      (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℝ)
        ≤ (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) := by
    intro ρ hρ
    rw [mem_zeroFinset] at hρ
    have hρre : 0 < ρ.re := by linarith [hρ.1]
    have hord : analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
        = analyticOrderNatAt riemannZeta ρ := by
      rw [DirichletCharacter.LFunction_modOne_eq]
    rw [hord]
    exact_mod_cast analyticOrderNatAt_zeta_le_etaFun hρre hρ.2.2.2.1
  have hbound : (∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
      (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ)) ≤ 1120 * T * Real.log (1 * (T + 2)) := by
    refine box_count_core le_rfl (fun t₀ F hF => ?_) hT ?_
    · have h := sum_ord_etaFun_disk_le t₀ hF
      rw [one_mul]
      exact h
    · intro ρ hρ
      rw [mem_zeroFinset] at hρ
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1⟩
  rw [one_mul] at hbound
  exact le_trans (Finset.sum_le_sum hstep) hbound
lemma zeroCountBox_trivChar_eq (N : ℕ) [NeZero N] {σ T : ℝ} (hσ : 0 < σ) :
    (∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _)) ρ₉ : ℕ)
      = (∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) := by
  have hsets : ((finite_LZerosBox ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ)
      = ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ) := by
    ext ρ
    rw [mem_zeroFinset, mem_zeroFinset]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [DirichletCharacter.LFunction_modOne_eq]
      have hρre : 0 < ρ.re := lt_of_lt_of_le hσ h1
      have hfact : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ
          = (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-ρ))) * riemannZeta ρ :=
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) h4
      rw [hfact] at h5
      rcases mul_eq_zero.mp h5 with h | h
      · exact absurd h (by simpa using eulerFactor_ne_zero (N := N) hρre)
      · exact h
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [DirichletCharacter.LFunction_modOne_eq] at h5
      have hfact : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ
          = (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-ρ))) * riemannZeta ρ :=
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) h4
      rw [hfact, h5, mul_zero]
  rw [hsets]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [mem_zeroFinset] at hρ
  have hρre : 0 < ρ.re := lt_of_lt_of_le hσ hρ.1
  rw [analyticOrderNatAt_trivChar_eq hρre hρ.2.2.2.1, DirichletCharacter.LFunction_modOne_eq]
theorem zeroCountBox_trivChar_le {N : ℕ} [NeZero N] {T : ℝ} (hT : 1 ≤ T) :
    ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 1120 * T * Real.log (T + 2) := by
  rw [zeroCountBox_trivChar_eq N (by norm_num : (0:ℝ) < 1/2)]
  exact zeroCountBox_one_le hT
end BoxCount
section Interface
end Interface
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
end Helpers
section ZeroDisk
variable {N : ℕ} [NeZero N]
end ZeroDisk
section Factorization
variable {N : ℕ} [NeZero N]
end Factorization
section AnalyticLog
end AnalyticLog
section BCSchwarz
end BCSchwarz
section Landau
variable {N : ℕ} [NeZero N]
end Landau
section GoodLine
variable {N : ℕ} [NeZero N]
end GoodLine
end Carmichael
end
section
open Complex Finset Metric Filter Carmichael
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Census
noncomputable section
end
end Census
end
section
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Carmichael
noncomputable section
section Series
variable {N : ℕ} [NeZero N]
end Series
end
end Carmichael
end
section
namespace Carmichael
open Complex Finset Set Metric intervalIntegral MeasureTheory Filter
open scoped Real Topology Interval
namespace EF
section Elementary
end Elementary
section IntegralHelpers
end IntegralHelpers
section Pigeonhole
end Pigeonhole
section SeriesSide
variable {N : ℕ}
section KerErrBounds
variable {y c T : ℝ}
end KerErrBounds
end SeriesSide
section Interchange
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end Interchange
section GenericDisk
namespace DiskData
variable {f : ℂ → ℂ} {A : ℝ}
end DiskData
end GenericDisk
section RectResidue
end RectResidue
section Strip
end Strip
section Chain
end Chain
section BoxZeros
end BoxZeros
section WeightLemma
end WeightLemma
section SigmaPigeonhole
end SigmaPigeonhole
section LeftEdge
end LeftEdge
section Conjugation
end Conjugation
section HorizEdge
end HorizEdge
section RightEdge
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end RightEdge
section Instances
variable {N : ℕ} [NeZero N]
end Instances
section Toolkit
end Toolkit
section AssemblyNeOne
variable {N : ℕ} [NeZero N]
end AssemblyNeOne
section GFun
end GFun
section EtaZeta
end EtaZeta
section SinBound
end SinBound
section AssemblyZeta
end AssemblyZeta
section Combined
open scoped Classical
end Combined
end EF
end Carmichael
end
section
namespace Carmichael
namespace Representatives
open Complex Finset Metric
open scoped Classical
noncomputable section
variable {d : ℕ} [NeZero d]
lemma two_le_scale {t : ℝ} (ht : 0 ≤ t) : (2 : ℝ) ≤ (d : ℝ) * (t + 2) := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  nlinarith
lemma log_scale_pos {t : ℝ} (ht : 0 ≤ t) : 0 < Real.log ((d : ℝ) * (t + 2)) :=
  Real.log_pos (by linarith [two_le_scale (d := d) ht])
lemma log_height_le {t γ₀ : ℝ} (hγ₀ : |γ₀| ≤ t) :
    Real.log ((d : ℝ) * (|γ₀| + 2)) ≤ Real.log ((d : ℝ) * (t + 2)) := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have h0 : (0 : ℝ) < (d : ℝ) * (|γ₀| + 2) := by
    have := abs_nonneg γ₀
    positivity
  exact Real.log_le_log h0 (by nlinarith [abs_nonneg γ₀])
lemma log_height_le_one {t γ₀ : ℝ} (hγ₀ : |γ₀| ≤ t) :
    Real.log (|γ₀| + 2) ≤ Real.log ((d : ℝ) * (t + 2)) := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have h0 : (0 : ℝ) < |γ₀| + 2 := by linarith [abs_nonneg γ₀]
  exact Real.log_le_log h0 (by nlinarith [abs_nonneg γ₀])
lemma mem_cell {χ : DirichletCharacter ℂ d} {σ t : ℝ} {good : ℂ → Prop} {m : ℕ} {ρ : ℂ} :
    ρ ∈ ((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ) ↔ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ) ∧ good ρ ∧ (⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = m := by
  rw [Finset.mem_filter]
lemma rep_mem_cell {χ : DirichletCharacter ℂ d} {σ t : ℝ} {good : ℂ → Prop} {m : ℕ}
    (h : (((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ)).Nonempty) : (if h₉ : (((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) ∈ ((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ) := by
  rw [dif_pos h]
  exact h.choose_spec
lemma mem_repIndex {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} :
    p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ)) ↔
      p.1 ∈ 𝒳 ∧ p.2 ≤ (⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) ∧ (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p.2 % 2 = par := by
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  tauto
lemma rep_mem_cell_of_mem {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))) :
    (if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) ∈ ((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ) :=
  rep_mem_cell (mem_repIndex.mp hp).2.2.1
lemma rep_mem_zeroFinset {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))) :
    (if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) ∈ ((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ) :=
  (mem_cell.mp (rep_mem_cell_of_mem hp)).1
lemma good_rep {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))) :
    good ((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)) :=
  (mem_cell.mp (rep_mem_cell_of_mem hp)).2.1
lemma idx_rep {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))) :
    (⌊((((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)) : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = p.2 :=
  (mem_cell.mp (rep_mem_cell_of_mem hp)).2.2
lemma idx_bounds {t : ℝ} (ht : 0 ≤ t) {ρ : ℂ} (hρ : |ρ.im| ≤ t) :
    ((⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) : ℝ) ≤ (ρ.im + t) * Real.log ((d : ℝ) * (t + 2))
      ∧ (ρ.im + t) * Real.log ((d : ℝ) * (t + 2)) < (⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1 := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := log_scale_pos (d := d) ht
  have h0 : 0 ≤ (ρ.im + t) * Real.log ((d : ℝ) * (t + 2)) := by
    have := (abs_le.mp hρ).1
    exact mul_nonneg (by linarith) h𝓛.le
  exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩
lemma idx_le_Qpar {t : ℝ} (ht : 0 ≤ t) {ρ : ℂ} (hρ : |ρ.im| ≤ t) :
    (⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) ≤ (⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := log_scale_pos (d := d) ht
  apply Nat.floor_le_floor
  have := (abs_le.mp hρ).2
  nlinarith
lemma abs_im_sub_lt_of_idx_eq {t : ℝ} (ht : 0 ≤ t) {ρ ρ' : ℂ}
    (hρ : |ρ.im| ≤ t) (hρ' : |ρ'.im| ≤ t) (h : (⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (⌊((ρ' : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ)) :
    |ρ.im - ρ'.im| < 1 / Real.log ((d : ℝ) * (t + 2)) := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := log_scale_pos (d := d) ht
  obtain ⟨h1, h2⟩ := idx_bounds (d := d) ht hρ
  obtain ⟨h3, h4⟩ := idx_bounds (d := d) ht hρ'
  rw [h] at h1 h2
  rw [abs_lt]
  constructor
  · rw [neg_lt, lt_div_iff₀ h𝓛]
    linarith
  · rw [lt_div_iff₀ h𝓛]
    linarith
lemma abs_im_rep_le {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))) :
    |((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)).im| ≤ t :=
  (mem_zeroFinset.mp (rep_mem_zeroFinset hp)).2.2.1
theorem sum_good_le_of_localCount {σ t : ℝ} (ht : 0 ≤ t)
    {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} {B : ℝ}
    (hloc : ∀ χ ∈ 𝒳, ∀ γ₀ : ℝ, |γ₀| ≤ t → ((∑ ρ₉ ∈ (((finite_LZerosBox ((χ : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ) ≤ B) :
    ((∑ χ ∈ 𝒳, ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
      ≤ B * ((((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (0 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) + ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (1 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card) := by
  set Q := (⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) with hQdef
  set S : DirichletCharacter ℂ d × ℕ → ℝ := fun p =>
    ∑ ρ ∈ ((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ),
      (analyticOrderNatAt (DirichletCharacter.LFunction p.1) ρ : ℝ) with hSdef
  have hfib : ∀ χ ∈ 𝒳, (∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
        = ∑ m ∈ Finset.range (Q + 1), S (χ, m) := by
    intro χ _
    rw [← Finset.sum_fiberwise_of_maps_to (g := (fun (ρ : ℂ) => (⌊(ρ.im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ))) (t := Finset.range (Q + 1)) ?_]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [hSdef, Finset.filter_filter]
    · intro ρ hρ
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact idx_le_Qpar (d := d) ht (mem_zeroFinset.mp (Finset.mem_filter.mp hρ).1).2.2.1
  set T := (𝒳 ×ˢ Finset.range (Q + 1)).filter
    (fun p => (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty) with hTdef
  have hS_zero : ∀ p ∈ 𝒳 ×ˢ Finset.range (Q + 1), S p ≠ 0 →
      (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty := by
    intro p _ hS
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    apply hS
    simp only [hSdef, hcon, Finset.sum_empty]
  have hS_le : ∀ p ∈ T, S p ≤ B := by
    intro p hp
    rw [hTdef, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hχ, _⟩, hne⟩ := hp
    have hrep := rep_mem_cell hne
    rw [mem_cell] at hrep
    obtain ⟨hrepZ, _, hrepidx⟩ := hrep
    have hrepim := (mem_zeroFinset.mp hrepZ).2.2.1
    have hsub : ((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ) ⊆ (((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
        (fun ρ : ℂ => |ρ.im - ((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)).im|
          ≤ 1 / Real.log ((d : ℝ) * (t + 2))) := by
      intro ρ hρ
      rw [mem_cell] at hρ
      obtain ⟨hρZ, _, hρidx⟩ := hρ
      rw [Finset.mem_filter]
      refine ⟨hρZ, le_of_lt ?_⟩
      exact abs_im_sub_lt_of_idx_eq (d := d) ht (mem_zeroFinset.mp hρZ).2.2.1 hrepim
        (by rw [hρidx, hrepidx])
    calc S p ≤ ((∑ ρ₉ ∈ (((finite_LZerosBox ((p.1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)).im : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (p.1 : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ) := by
          simp only [hSdef]
          push_cast
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ B := hloc p.1 hχ _ hrepim
  have hsplit : T.card = ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (0 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card + ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (1 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := T) (p := fun p => p.2 % 2 = 0)]
    congr 1
    · rw [hTdef, Finset.filter_filter]
    · rw [hTdef, Finset.filter_filter]
      congr 1
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by omega⟩
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by omega⟩
  calc ((∑ χ ∈ 𝒳, ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
      = ∑ χ ∈ 𝒳, ∑ m ∈ Finset.range (Q + 1), S (χ, m) := by
        push_cast
        exact Finset.sum_congr rfl hfib
    _ = ∑ p ∈ 𝒳 ×ˢ Finset.range (Q + 1), S p := (Finset.sum_product _ _ _).symm
    _ = ∑ p ∈ T, S p := (Finset.sum_filter_of_ne hS_zero).symm
    _ ≤ T.card • B := Finset.sum_le_card_nsmul _ _ _ hS_le
    _ = B * ((((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (0 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) + ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (1 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card) := by
        rw [nsmul_eq_mul, hsplit]
        push_cast
        ring
end
end Representatives
end Carmichael
end
section
namespace Carmichael
end Carmichael
end
section
namespace Carmichael
namespace LoggedDensity
open Complex Finset Metric
open LoggedDetector
open Representatives (mem_repIndex rep_mem_zeroFinset good_rep idx_rep abs_im_rep_le sum_good_le_of_localCount)
open scoped Classical
noncomputable section
section Scale
variable {d : ℕ} [NeZero d]
lemma one_le_d : (1 : ℝ) ≤ d := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
lemma four_le_scale {t : ℝ} (ht : 2 ≤ t) : (4 : ℝ) ≤ (d : ℝ) * (t + 2) := by
  have := one_le_d (d := d)
  nlinarith
lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith
lemma one_lt_log_scale {t : ℝ} (ht : 2 ≤ t) : 1 < Real.log ((d : ℝ) * (t + 2)) :=
  lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) (four_le_scale ht))
lemma mul_le_scale {t : ℝ} (_ht : 2 ≤ t) : (d : ℝ) * t ≤ (d : ℝ) * (t + 2) := by
  have := one_le_d (d := d)
  nlinarith
lemma scale_le_two_mul {t : ℝ} (ht : 2 ≤ t) : (d : ℝ) * (t + 2) ≤ 2 * ((d : ℝ) * t) := by
  have := one_le_d (d := d)
  nlinarith
end Scale
lemma mem_disk_of_window {σ γ₀ : ℝ} (hσ : 39/50 ≤ σ) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    (him : |ρ.im - γ₀| ≤ 1) : ρ ∈ closedBall ((2 : ℂ) + γ₀ * I) (13/8 : ℝ) := by
  rw [mem_closedBall, Complex.dist_eq]
  have hre : (ρ - ((2 : ℂ) + γ₀ * I)).re = ρ.re - 2 := by simp
  have him' : (ρ - ((2 : ℂ) + γ₀ * I)).im = ρ.im - γ₀ := by simp
  refine norm_le_of_sq_le (by norm_num) ?_
  rw [hre, him']
  have h1 := abs_le.mp him
  have h2 : (ρ.re - 2) ^ 2 ≤ (61/50 : ℝ) ^ 2 := by nlinarith
  have h3 : (ρ.im - γ₀) ^ 2 ≤ 1 := by nlinarith
  nlinarith
theorem localCount_le_logged {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {σ t γ₀ : ℝ}
    (hσ : 39/50 ≤ σ) (_hσ1 : σ ≤ 1) (_ht : 0 ≤ t)
    (hL : 1 ≤ Real.log ((d : ℝ) * (t + 2))) (hγ₀ : |γ₀| ≤ t) :
    ((∑ ρ₉ ∈ (((finite_LZerosBox ((χ : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ) ≤ 112 * Real.log ((d : ℝ) * (t + 2)) := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := by linarith
  have hΔ : 1 / Real.log ((d : ℝ) * (t + 2)) ≤ 1 := by
    rw [div_le_one h𝓛]; exact hL
  have hdisk : ∀ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
      (fun ρ : ℂ => |ρ.im - γ₀| ≤ 1 / Real.log ((d : ℝ) * (t + 2))),
      ρ ∈ closedBall ((2 : ℂ) + γ₀ * I) (13/8 : ℝ) := by
    intro ρ hρ
    rw [Finset.mem_filter, mem_zeroFinset] at hρ
    obtain ⟨⟨h1, h2, -, -, -⟩, h6⟩ := hρ
    exact mem_disk_of_window hσ h1 h2 (h6.trans hΔ)
  have hcast : ((∑ ρ₉ ∈ (((finite_LZerosBox ((χ : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ)
      = ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
          (fun ρ : ℂ => |ρ.im - γ₀| ≤ 1 / Real.log ((d : ℝ) * (t + 2))),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
    rw [Nat.cast_sum]
  rw [hcast]
  by_cases hχ : χ = 1
  · subst hχ
    have hstep : ∀ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
        (fun ρ : ℂ => |ρ.im - γ₀| ≤ 1 / Real.log ((d : ℝ) * (t + 2))),
        (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) ρ : ℝ)
          ≤ (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) := by
      intro ρ hρ
      rw [Finset.mem_filter, mem_zeroFinset] at hρ
      obtain ⟨⟨h1, -, -, h4, -⟩, -⟩ := hρ
      have hre : 0 < ρ.re := by linarith
      rw [analyticOrderNatAt_trivChar_eq hre h4]
      exact_mod_cast analyticOrderNatAt_zeta_le_etaFun hre h4
    calc _ ≤ ∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
          (fun ρ : ℂ => |ρ.im - γ₀| ≤ 1 / Real.log ((d : ℝ) * (t + 2))),
          (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) := Finset.sum_le_sum hstep
      _ ≤ 112 * Real.log (|γ₀| + 2) := sum_ord_etaFun_disk_le γ₀ hdisk
      _ ≤ 112 * Real.log ((d : ℝ) * (t + 2)) := by
          have := Representatives.log_height_le_one (d := d) hγ₀
          linarith
  · calc _ ≤ 112 * Real.log ((d : ℝ) * (|γ₀| + 2)) := sum_ord_LFunction_disk_le χ hχ γ₀ hdisk
      _ ≤ 112 * Real.log ((d : ℝ) * (t + 2)) := by
          have := Representatives.log_height_le (d := d) hγ₀
          linarith
section Thinning
variable {d : ℕ} [NeZero d]
omit [NeZero d] in
lemma Q1_pos {t : ℝ} : 0 < (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) := Nat.succ_pos _
omit [NeZero d] in
lemma cls_lt {t : ℝ} {p : DirichletCharacter ℂ d × ℕ} : (((p : DirichletCharacter ℂ d × ℕ).2 / 2) % (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) : ℕ) < (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) :=
  Nat.mod_lt _ Q1_pos
omit [NeZero d] in
lemma log_add_one_le_Q1 {t : ℝ} : Real.log ((d : ℝ) * (t + 2)) + 1 ≤ (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) := by
  push_cast
  linarith [Nat.le_ceil (Real.log ((d : ℝ) * (t + 2)))]
omit [NeZero d] in
lemma Q1_le_two_mul {t : ℝ} (hL : 2 ≤ Real.log ((d : ℝ) * (t + 2))) :
    ((⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.log ((d : ℝ) * (t + 2)) := by
  push_cast
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.log ((d : ℝ) * (t + 2)))
  linarith
lemma two_mul_le_sub_of_cls_eq {Q a b : ℕ} (_hQ : 0 < Q) (hab : a < b) (hpar : a % 2 = b % 2)
    (hc : (a / 2) % Q = (b / 2) % Q) : 2 * Q ≤ b - a := by
  have h1 : a / 2 < b / 2 := by omega
  have hdvd : Q ∣ b / 2 - a / 2 := (Nat.modEq_iff_dvd' h1.le).mp hc
  have h2 : Q ≤ b / 2 - a / 2 := Nat.le_of_dvd (by omega) hdvd
  omega
lemma idx_add_le_imp {t : ℝ} (ht : 0 ≤ t) {ρ ρ' : ℂ} (hρ : |ρ.im| ≤ t) (hρ' : |ρ'.im| ≤ t)
    {k : ℕ} (h : (⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + k ≤ (⌊((ρ' : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ)) :
    ((k : ℝ) - 1) / Real.log ((d : ℝ) * (t + 2)) < ρ'.im - ρ.im := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := Representatives.log_scale_pos (d := d) ht
  obtain ⟨h1, h2⟩ := Representatives.idx_bounds (d := d) ht hρ
  obtain ⟨h3, h4⟩ := Representatives.idx_bounds (d := d) ht hρ'
  have hcast : ((⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) : ℝ) + k ≤ ((⌊((ρ' : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) : ℝ) := by exact_mod_cast h
  rw [div_lt_iff₀ h𝓛]
  nlinarith
lemma thin_spacing_lt {σ t : ℝ} (ht : 0 ≤ t) (hL : 1 ≤ Real.log ((d : ℝ) * (t + 2)))
    {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} {par : ℕ}
    {p q : DirichletCharacter ℂ d × ℕ}
    (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))) (hq : q ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ)))
    (hlt : p.2 < q.2) (hc : (((p : DirichletCharacter ℂ d × ℕ).2 / 2) % (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) : ℕ) = (((q : DirichletCharacter ℂ d × ℕ).2 / 2) % (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) : ℕ)) :
    1 ≤ ((if h₉ : (((((finite_LZerosBox (q.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (q.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)).im - ((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)).im := by
  have hp' := mem_repIndex.mp hp
  have hq' := mem_repIndex.mp hq
  have hpar : p.2 % 2 = q.2 % 2 := by rw [hp'.2.2.2, hq'.2.2.2]
  have h2Q := two_mul_le_sub_of_cls_eq (Q1_pos (d := d) (t := t)) hlt hpar hc
  have hidx : (⌊((((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)) : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 2 * (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) ≤ (⌊((((if h₉ : (((((finite_LZerosBox (q.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (q.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)) : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) := by
    rw [idx_rep hp, idx_rep hq]; omega
  have h := idx_add_le_imp ht (abs_im_rep_le hp) (abs_im_rep_le hq) hidx
  have hQ := log_add_one_le_Q1 (d := d) (t := t)
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := by linarith
  have h1 : (1 : ℝ) ≤ (((2 * (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) : ℕ) : ℝ) - 1) / Real.log ((d : ℝ) * (t + 2)) := by
    rw [le_div_iff₀ h𝓛]; push_cast at hQ ⊢; linarith
  linarith
theorem thin_spacing {σ t : ℝ} (ht : 0 ≤ t) (hL : 1 ≤ Real.log ((d : ℝ) * (t + 2)))
    {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} {par : ℕ}
    {p q : DirichletCharacter ℂ d × ℕ}
    (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))) (hq : q ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ)))
    (hχ : p.1 = q.1) (hne : p ≠ q) (hc : (((p : DirichletCharacter ℂ d × ℕ).2 / 2) % (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) : ℕ) = (((q : DirichletCharacter ℂ d × ℕ).2 / 2) % (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) : ℕ)) :
    1 ≤ |((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)).im - ((if h₉ : (((((finite_LZerosBox (q.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (q.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)).im| := by
  have hm : p.2 ≠ q.2 := fun h => hne (Prod.ext hχ h)
  rcases lt_or_gt_of_ne hm with h | h
  · have := thin_spacing_lt ht hL hp hq h hc
    rw [abs_sub_comm]
    exact this.trans (le_abs_self _)
  · have := thin_spacing_lt ht hL hq hp h hc.symm
    exact this.trans (le_abs_self _)
theorem card_repIndex_eq_sum_cls {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)}
    {good : ℂ → Prop} {par : ℕ} :
    ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card
      = ∑ c ∈ Finset.range ((⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ)),
          (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).filter (fun p => (((p : DirichletCharacter ℂ d × ℕ).2 / 2) % (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) : ℕ) = c)).card :=
  Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_range.mpr cls_lt)
end Thinning
section ClassI
end ClassI
theorem family_card_le (Ct : ℝ) (hCt : 1 ≤ Ct) (hDLV : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D σ : ℝ} (hD : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → Real.log D ≤ |ρ.im|) (hLρ : DirichletCharacter.LFunction χ ρ = 0), 1/4 ≤ ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) ((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ∨
    ∃ j < (⌈Real.log (D : ℝ)⌉₊ : ℕ), ∃ k ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ),
      1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) ≤
        ‖∑ n ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n : ℕ) : ℝ) ∧ ((n : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * χ n
            * Complex.exp ((-Real.log n * ρ.im : ℝ) * Complex.I)‖) (hSSE : ∀ {ι : Type} (d : ℕ) [NeZero d] {D t σ : ℝ} (hD : D = d * (t + 2)) (ht : 2 ≤ t) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (_hσ1 : σ ≤ 1) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, σ ≤ (ρ r).re ∧ (ρ r).re ≤ 1 ∧ |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|), ∑ r ∈ s, ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction ((chi r) : DirichletCharacter ℂ _) (((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ^ 2
      ≤ 10 ^ 22 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log D ^ 5 * D ^ ((151/50 : ℝ) * (1 - σ))) (hCI : ∀ {ι : Type} (d : ℕ) [NeZero d] {D σ t : ℝ} (hD1 : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hdt : (d : ℝ) * t ≤ D) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|) {j k : ℕ} (hj : j < (⌈Real.log (D : ℝ)⌉₊ : ℕ)) (hlarge : ∀ r ∈ s, (1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) : ℝ) ≤ ‖(∑ n₉ ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n₉ : ℕ) : ℝ) ∧ ((n₉ : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n₉ : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n₉ : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n₉ : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n₉ : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * ((chi r) : DirichletCharacter ℂ _) n₉ * Complex.exp ((-Real.log n₉ * ((ρ r).im : ℝ) : ℝ) * Complex.I) : ℂ)‖), (s.card : ℝ) ≤ 10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) (hLDS : ∀ (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hL : Real.log ((d : ℝ) * (t + 2)) < 40), ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14) {ι : Type} (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 2 ≤ t) (hL : 40 ≤ Real.log ((d : ℝ) * (t + 2)))
    (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ)
    (hρ : ∀ r ∈ s, σ ≤ (ρ r).re ∧ (ρ r).re ≤ 1 ∧ |(ρ r).im| ≤ t ∧
      DirichletCharacter.LFunction (chi r) (ρ r) = 0 ∧
      (chi r = 1 → Real.log ((d : ℝ) * (t + 2)) ≤ |(ρ r).im|))
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|) :
    (s.card : ℝ) ≤ 2 * 10 ^ 23 * Ct ^ 2 * (5184 : ℝ) ^ 2
      * Real.log ((d : ℝ) * (t + 2)) ^ 12 * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (d : ℝ) * (t + 2) := ⟨_, rfl⟩
  rw [← hD] at hL hρ ⊢
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hD1 : 1 < D := by rw [hD]; linarith [four_le_scale (d := d) ht]
  have hD0 : 0 < D := by linarith
  have hdt : (d : ℝ) * t ≤ D := by rw [hD]; exact mul_le_scale ht
  have hL1 : 1 ≤ Real.log D := by linarith
  have hL0 : 0 ≤ Real.log D := by linarith
  have hJ1 : 1 ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ) := one_le_Jpar hL1
  have hP0 : 0 < D ^ ((151/50 : ℝ) * (1 - σ)) := Real.rpow_pos_of_pos hD0 _
  have hCG1 : 1 ≤ (5184 : ℝ) := by rw [GammaStrip.CGamma_def]; norm_num
  have hCτ1 := hCt
  have hK : 1 ≤ Ct ^ 2 * (5184 : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCτ1) (one_le_pow₀ hCG1)
  set sII := s.filter (fun r => 1/4 ≤ ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction ((chi r) : DirichletCharacter ℂ _) (((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖) with hsII
  set sJK : ℕ → ℕ → Finset ι := fun j k =>
    s.filter (fun r => (1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) : ℝ) ≤ ‖(∑ n₉ ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n₉ : ℕ) : ℝ) ∧ ((n₉ : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n₉ : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n₉ : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n₉ : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n₉ : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * ((chi r) : DirichletCharacter ℂ _) n₉ * Complex.exp ((-Real.log n₉ * ((ρ r).im : ℝ) : ℝ) * Complex.I) : ℂ)‖) with hsJK
  have hcover : s ⊆ sII ∪ (Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ))).biUnion
      (fun j => (Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1)).biUnion (fun k => sJK j k)) := by
    intro r hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hρ r hr
    rcases hDLV (chi r) hD1 hL hσ hσ1 h1 h2 h5 h4 with h | ⟨j, hj, k, hk, h⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
          Finset.mem_filter.mpr ⟨hr, ?_⟩⟩⟩)
      exact h
  have hcardN : s.card ≤ sII.card + ∑ j ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ)),
      ∑ k ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1), (sJK j k).card := by
    calc s.card ≤ (sII ∪ (Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ))).biUnion
          (fun j => (Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1)).biUnion (fun k => sJK j k))).card :=
          Finset.card_le_card hcover
      _ ≤ sII.card + ((Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ))).biUnion
          (fun j => (Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1)).biUnion (fun k => sJK j k))).card :=
          Finset.card_union_le _ _
      _ ≤ sII.card + ∑ j ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ)),
            ((Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1)).biUnion (fun k => sJK j k)).card :=
          add_le_add le_rfl Finset.card_biUnion_le
      _ ≤ sII.card + ∑ j ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ)),
            ∑ k ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1), (sJK j k).card :=
          add_le_add le_rfl (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le)
  have hcardR : (s.card : ℝ) ≤ sII.card + ∑ j ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ)),
      ∑ k ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1), ((sJK j k).card : ℝ) := by exact_mod_cast hcardN
  have hII : (sII.card : ℝ) ≤ 16 * (10 ^ 22 * Ct ^ 2 * (5184 : ℝ) ^ 2
      * Real.log D ^ 5 * D ^ ((151/50 : ℝ) * (1 - σ))) := by
    have h1 : sII.card • (1/16 : ℝ) ≤ ∑ r ∈ sII, ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction ((chi r) : DirichletCharacter ℂ _) (((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ^ 2 := by
      refine Finset.card_nsmul_le_sum _ _ _ fun r hr => ?_
      have h := (Finset.mem_filter.mp hr).2
      calc (1/16 : ℝ) = (1/4) ^ 2 := by norm_num
        _ ≤ ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction ((chi r) : DirichletCharacter ℂ _) (((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    rw [nsmul_eq_mul] at h1
    have h2 := hSSE d hD ht hL hσ hσ1 sII chi ρ
      (fun r hr => by
        obtain ⟨a, b, c, -, -⟩ := hρ r (Finset.mem_filter.mp hr).1
        exact ⟨a, b, c⟩)
      (fun r hr r' hr' hne hc =>
        hsep r (Finset.mem_filter.mp hr).1 r' (Finset.mem_filter.mp hr').1 hne hc)
    linarith
  have hI : ∀ j ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ)), ∀ k ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1),
      ((sJK j k).card : ℝ) ≤ 10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ)) := by
    intro j hj k _
    exact hCI d hD1 hL hσ hσ1 ht hdt (sJK j k) chi ρ
      (fun r hr => (hρ r (Finset.mem_filter.mp hr).1).2.2.1)
      (fun r hr r' hr' hne hc =>
        hsep r (Finset.mem_filter.mp hr).1 r' (Finset.mem_filter.mp hr').1 hne hc)
      (Finset.mem_range.mp hj) (fun r hr => (Finset.mem_filter.mp hr).2)
  have hsum : (∑ j ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ)), ∑ k ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1), ((sJK j k).card : ℝ))
      ≤ ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)
        * (10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) := by
    calc (∑ j ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ)), ∑ k ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1), ((sJK j k).card : ℝ))
        ≤ ∑ j ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ)), ∑ k ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1),
            (10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hI j hj k hk
      _ = ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)
            * (10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
  have hJ2 : ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 * Real.log D := Jpar_le_two_mul hL1
  have hJ2' : ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1 ≤ 2 * Real.log D := by
    have := Jpar_le hL0; linarith
  have hJ0 : (0 : ℝ) ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ) := Nat.cast_nonneg _
  have hI' : (∑ j ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ)), ∑ k ∈ Finset.range ((⌈Real.log (D : ℝ)⌉₊ : ℕ) + 1), ((sJK j k).card : ℝ))
      ≤ 4 * 10 ^ 10 * (Ct ^ 2 * (5184 : ℝ) ^ 2
          * D ^ ((151/50 : ℝ) * (1 - σ))) * Real.log D ^ 12 := by
    calc _ ≤ ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)
          * (10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) := hsum
      _ ≤ (2 * Real.log D) * (2 * Real.log D)
          * (10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) := by
          gcongr
      _ = 4 * 10 ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ)) * Real.log D ^ 12 := by ring
      _ ≤ 4 * 10 ^ 10 * (Ct ^ 2 * (5184 : ℝ) ^ 2
            * D ^ ((151/50 : ℝ) * (1 - σ))) * Real.log D ^ 12 := by
          have : D ^ ((151/50 : ℝ) * (1 - σ)) ≤ Ct ^ 2 * (5184 : ℝ) ^ 2
              * D ^ ((151/50 : ℝ) * (1 - σ)) := le_mul_of_one_le_left hP0.le hK
          gcongr
  have hII' : (sII.card : ℝ) ≤ 16 * 10 ^ 22 * (Ct ^ 2 * (5184 : ℝ) ^ 2
      * D ^ ((151/50 : ℝ) * (1 - σ))) * Real.log D ^ 12 := by
    have hL512 : Real.log D ^ 5 ≤ Real.log D ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    calc (sII.card : ℝ) ≤ _ := hII
      _ = 16 * 10 ^ 22 * (Ct ^ 2 * (5184 : ℝ) ^ 2
            * D ^ ((151/50 : ℝ) * (1 - σ))) * Real.log D ^ 5 := by ring
      _ ≤ 16 * 10 ^ 22 * (Ct ^ 2 * (5184 : ℝ) ^ 2
            * D ^ ((151/50 : ℝ) * (1 - σ))) * Real.log D ^ 12 := by
          gcongr
  have hfin : 16 * 10 ^ 22 * (Ct ^ 2 * (5184 : ℝ) ^ 2
        * D ^ ((151/50 : ℝ) * (1 - σ))) * Real.log D ^ 12
      + 4 * 10 ^ 10 * (Ct ^ 2 * (5184 : ℝ) ^ 2
        * D ^ ((151/50 : ℝ) * (1 - σ))) * Real.log D ^ 12
      ≤ 2 * 10 ^ 23 * Ct ^ 2 * (5184 : ℝ) ^ 2
        * Real.log D ^ 12 * D ^ ((151/50 : ℝ) * (1 - σ)) := by
    have h0 : 0 ≤ Ct ^ 2 * (5184 : ℝ) ^ 2
        * D ^ ((151/50 : ℝ) * (1 - σ)) * Real.log D ^ 12 := by positivity
    nlinarith
  linarith
theorem card_repIndex_le (Ct : ℝ) (hCt : 1 ≤ Ct) (hDLV : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D σ : ℝ} (hD : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → Real.log D ≤ |ρ.im|) (hLρ : DirichletCharacter.LFunction χ ρ = 0), 1/4 ≤ ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) ((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ∨
    ∃ j < (⌈Real.log (D : ℝ)⌉₊ : ℕ), ∃ k ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ),
      1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) ≤
        ‖∑ n ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n : ℕ) : ℝ) ∧ ((n : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * χ n
            * Complex.exp ((-Real.log n * ρ.im : ℝ) * Complex.I)‖) (hSSE : ∀ {ι : Type} (d : ℕ) [NeZero d] {D t σ : ℝ} (hD : D = d * (t + 2)) (ht : 2 ≤ t) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (_hσ1 : σ ≤ 1) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, σ ≤ (ρ r).re ∧ (ρ r).re ≤ 1 ∧ |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|), ∑ r ∈ s, ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction ((chi r) : DirichletCharacter ℂ _) (((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ^ 2
      ≤ 10 ^ 22 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log D ^ 5 * D ^ ((151/50 : ℝ) * (1 - σ))) (hCI : ∀ {ι : Type} (d : ℕ) [NeZero d] {D σ t : ℝ} (hD1 : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hdt : (d : ℝ) * t ≤ D) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|) {j k : ℕ} (hj : j < (⌈Real.log (D : ℝ)⌉₊ : ℕ)) (hlarge : ∀ r ∈ s, (1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) : ℝ) ≤ ‖(∑ n₉ ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n₉ : ℕ) : ℝ) ∧ ((n₉ : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n₉ : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n₉ : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n₉ : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n₉ : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * ((chi r) : DirichletCharacter ℂ _) n₉ * Complex.exp ((-Real.log n₉ * ((ρ r).im : ℝ) : ℝ) * Complex.I) : ℂ)‖), (s.card : ℝ) ≤ 10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) (hLDS : ∀ (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hL : Real.log ((d : ℝ) * (t + 2)) < 40), ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14) (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 2 ≤ t) (hL : 40 ≤ Real.log ((d : ℝ) * (t + 2)))
    (𝒳 : Finset (DirichletCharacter ℂ d)) (good : ℂ → Prop) (par : ℕ)
    (hgood : ∀ p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ)), p.1 = 1 →
      Real.log ((d : ℝ) * (t + 2)) ≤ |((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)).im|) :
    (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ)
      ≤ 2 * Real.log ((d : ℝ) * (t + 2))
        * (2 * 10 ^ 23 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log ((d : ℝ) * (t + 2)) ^ 12
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))) := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hL1 : 1 ≤ Real.log ((d : ℝ) * (t + 2)) := by linarith
  rw [card_repIndex_eq_sum_cls]
  push_cast
  calc ∑ c ∈ Finset.range ((⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ)),
        ((((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).filter (fun p => (((p : DirichletCharacter ℂ d × ℕ).2 / 2) % (⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) : ℕ) = c)).card : ℝ)
      ≤ ∑ c ∈ Finset.range ((⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ)),
          (2 * 10 ^ 23 * Ct ^ 2 * (5184 : ℝ) ^ 2
            * Real.log ((d : ℝ) * (t + 2)) ^ 12
            * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))) := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine family_card_le Ct hCt hDLV hSSE hCI hLDS d hσ hσ1 ht hL _ Prod.fst (fun p => (if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ))
          (fun p hp => ?_) (fun p hp q hq hne hχ => ?_)
        · have hp' := (Finset.mem_filter.mp hp).1
          obtain ⟨h1, h2, h3, -, h5⟩ := mem_zeroFinset.mp (rep_mem_zeroFinset hp')
          exact ⟨h1, h2, h3, h5, hgood p hp'⟩
        · exact thin_spacing ht0 hL1 (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hχ
            hne ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
    _ = ((⌈Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌉₊ + 1 : ℕ) : ℝ) * (2 * 10 ^ 23 * Ct ^ 2 * (5184 : ℝ) ^ 2
            * Real.log ((d : ℝ) * (t + 2)) ^ 12
            * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 * Real.log ((d : ℝ) * (t + 2))
        * (2 * 10 ^ 23 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log ((d : ℝ) * (t + 2)) ^ 12
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))) := by
        have hD0 : (0 : ℝ) < (d : ℝ) * (t + 2) := by linarith [four_le_scale (d := d) ht]
        have hCG := GammaStrip.CGamma_pos
        have hCτ := (lt_of_lt_of_le one_pos hCt)
        exact mul_le_mul_of_nonneg_right (Q1_le_two_mul (by linarith)) (by positivity)
lemma low_zeta_count (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (ht : 2 ≤ t) :
    ((∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
        (fun ρ => ¬ (((Real.log ((d : ℝ) * (t + 2))) : ℝ) ≤ |(ρ : ℂ).im| : Prop)),
        analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) ρ : ℕ) : ℝ)
      ≤ 2240 * Real.log ((d : ℝ) * (t + 2)) ^ 2 := by
  have h𝓛 : 1 < Real.log ((d : ℝ) * (t + 2)) := one_lt_log_scale ht
  have hsub : (((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
        (fun ρ => ¬ (((Real.log ((d : ℝ) * (t + 2))) : ℝ) ≤ |(ρ : ℂ).im| : Prop))
      ⊆ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) ((1/2) : ℝ) ((Real.log ((d : ℝ) * (t + 2))) : ℝ)).toFinset : Finset ℂ) := by
    intro ρ hρ
    rw [Finset.mem_filter, mem_zeroFinset] at hρ
    obtain ⟨⟨h1, h2, -, h4, h5⟩, h6⟩ := hρ
    rw [mem_zeroFinset]
    refine ⟨by linarith, h2, ?_, h4, h5⟩
    push Not at h6
    exact h6.le
  calc _ ≤ (((fun (T : ℝ) => (∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _)) ρ₉ : ℕ))
        (Real.log ((d : ℝ) * (t + 2))) : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_le_sum_of_subset hsub
    _ ≤ 1120 * Real.log ((d : ℝ) * (t + 2)) * Real.log (Real.log ((d : ℝ) * (t + 2)) + 2) :=
        zeroCountBox_trivChar_le h𝓛.le
    _ ≤ 2240 * Real.log ((d : ℝ) * (t + 2)) ^ 2 := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log ((d : ℝ) * (t + 2)) + 2)
        nlinarith
set_option maxHeartbeats 1000000 in
theorem logged_density_large (Ct : ℝ) (hCt : 1 ≤ Ct) (hDLV : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D σ : ℝ} (hD : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → Real.log D ≤ |ρ.im|) (hLρ : DirichletCharacter.LFunction χ ρ = 0), 1/4 ≤ ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) ((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ∨
    ∃ j < (⌈Real.log (D : ℝ)⌉₊ : ℕ), ∃ k ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ),
      1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) ≤
        ‖∑ n ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n : ℕ) : ℝ) ∧ ((n : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * χ n
            * Complex.exp ((-Real.log n * ρ.im : ℝ) * Complex.I)‖) (hSSE : ∀ {ι : Type} (d : ℕ) [NeZero d] {D t σ : ℝ} (hD : D = d * (t + 2)) (ht : 2 ≤ t) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (_hσ1 : σ ≤ 1) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, σ ≤ (ρ r).re ∧ (ρ r).re ≤ 1 ∧ |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|), ∑ r ∈ s, ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction ((chi r) : DirichletCharacter ℂ _) (((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ^ 2
      ≤ 10 ^ 22 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log D ^ 5 * D ^ ((151/50 : ℝ) * (1 - σ))) (hCI : ∀ {ι : Type} (d : ℕ) [NeZero d] {D σ t : ℝ} (hD1 : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hdt : (d : ℝ) * t ≤ D) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|) {j k : ℕ} (hj : j < (⌈Real.log (D : ℝ)⌉₊ : ℕ)) (hlarge : ∀ r ∈ s, (1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) : ℝ) ≤ ‖(∑ n₉ ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n₉ : ℕ) : ℝ) ∧ ((n₉ : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n₉ : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n₉ : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n₉ : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n₉ : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * ((chi r) : DirichletCharacter ℂ _) n₉ * Complex.exp ((-Real.log n₉ * ((ρ r).im : ℝ) : ℝ) * Complex.I) : ℂ)‖), (s.card : ℝ) ≤ 10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) (hLDS : ∀ (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hL : Real.log ((d : ℝ) * (t + 2)) < 40), ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14) (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 2 ≤ t) (hL : 40 ≤ Real.log ((d : ℝ) * (t + 2))) :
    ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14 := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hD0 : (0 : ℝ) < (d : ℝ) * (t + 2) := by linarith [four_le_scale (d := d) ht]
  have hP0 : 0 < ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ)) := Real.rpow_pos_of_pos hD0 _
  have hCG1 : 1 ≤ (5184 : ℝ) := by rw [GammaStrip.CGamma_def]; norm_num
  have hCτ1 := hCt
  have hloc : ∀ χ : DirichletCharacter ℂ d, ∀ γ₀ : ℝ, |γ₀| ≤ t →
      ((∑ ρ₉ ∈ (((finite_LZerosBox ((χ : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ) ≤ 112 * Real.log ((d : ℝ) * (t + 2)) :=
    fun χ γ₀ hγ₀ => localCount_le_logged χ hσ hσ1 ht0 (by linarith) hγ₀
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * 10 ^ 23 * Ct ^ 2 * (5184 : ℝ) ^ 2
      * Real.log ((d : ℝ) * (t + 2)) ^ 12 * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ)) :=
    ⟨_, rfl⟩
  have h𝓛0 : 0 ≤ 112 * Real.log ((d : ℝ) * (t + 2)) := by linarith
  have hJ1 : ∀ par, ((((((Finset.univ.erase 1) : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => ((fun _ => True) : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ)
      ≤ 2 * Real.log ((d : ℝ) * (t + 2)) * B := fun par => by
    rw [hB]
    convert card_repIndex_le Ct hCt hDLV hSSE hCI hLDS d hσ hσ1 ht hL (Finset.univ.erase 1) (fun _ => True) par
      (fun p hp h1 => absurd h1 (Finset.ne_of_mem_erase (mem_repIndex.mp hp).1)) using 3 <;> simp
  have hsum1 := sum_good_le_of_localCount (d := d) (σ := σ) (t := t)
    (𝒳 := Finset.univ.erase 1) (good := fun _ => True) ht0 (fun χ _ γ₀ hγ₀ => hloc χ γ₀ hγ₀)
  simp only [Finset.filter_true, Nat.cast_sum] at hsum1
  have h1 : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 112 * Real.log ((d : ℝ) * (t + 2)) * (2 * (2 * Real.log ((d : ℝ) * (t + 2)) * B)) := by
    have hcast : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
        = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
      simp only [Nat.cast_sum]
    rw [hcast]
    refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ h𝓛0)
    have a0 := hJ1 0
    have a1 := hJ1 1
    try simp only [true_and] at a0 a1 ⊢
    linarith
  have hJ0 : ∀ par, ((((({1} : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (((fun (ρ : ℂ) => (((Real.log ((d : ℝ) * (t + 2))) : ℝ) ≤ |ρ.im| : Prop))) : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ)
      ≤ 2 * Real.log ((d : ℝ) * (t + 2)) * B := fun par => by
    rw [hB]
    exact card_repIndex_le Ct hCt hDLV hSSE hCI hLDS d hσ hσ1 ht hL _ _ par (fun p hp _ => good_rep hp)
  have hsum0 := sum_good_le_of_localCount (d := d) (σ := σ) (t := t)
    (𝒳 := {1}) (good := (fun (ρ : ℂ) => (((Real.log ((d : ℝ) * (t + 2))) : ℝ) ≤ |ρ.im| : Prop))) ht0
    (fun χ _ γ₀ hγ₀ => hloc χ γ₀ hγ₀)
  rw [Finset.sum_singleton] at hsum0
  have hlow := low_zeta_count d hσ ht
  have h0 : ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 112 * Real.log ((d : ℝ) * (t + 2)) * (2 * (2 * Real.log ((d : ℝ) * (t + 2)) * B))
        + 2240 * Real.log ((d : ℝ) * (t + 2)) ^ 2 := by
    have hsplit : ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
        = ((∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
              ((fun (ρ : ℂ) => (((Real.log ((d : ℝ) * (t + 2))) : ℝ) ≤ |ρ.im| : Prop))),
              analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) ρ
              : ℕ) : ℝ)
          + ((∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
              (fun ρ => ¬ (((Real.log ((d : ℝ) * (t + 2))) : ℝ) ≤ |(ρ : ℂ).im| : Prop)),
              analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) ρ
              : ℕ) : ℝ) := by
      rw [← Nat.cast_add, Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hJsum : (((fun (good : ℂ → Prop) (par : ℕ) => (((({1} : Finset (DirichletCharacter ℂ d)) : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = par) : Finset (DirichletCharacter ℂ _ × ℕ)))
          ((fun (ρ : ℂ) => (((Real.log ((d : ℝ) * (t + 2))) : ℝ) ≤ |ρ.im| : Prop))) 0).card : ℝ)
        + (((fun (good : ℂ → Prop) (par : ℕ) => (((({1} : Finset (DirichletCharacter ℂ d)) : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = par) : Finset (DirichletCharacter ℂ _ × ℕ)))
          ((fun (ρ : ℂ) => (((Real.log ((d : ℝ) * (t + 2))) : ℝ) ≤ |ρ.im| : Prop))) 1).card : ℝ)
        ≤ 2 * (2 * Real.log ((d : ℝ) * (t + 2)) * B) := by linarith [hJ0 0, hJ0 1]
    have hgoodpart := hsum0.trans (mul_le_mul_of_nonneg_left hJsum h𝓛0)
    linarith
  have htot : ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      = ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
        + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d), ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1)).symm
  rw [htot]
  have hB' : 896 * Real.log ((d : ℝ) * (t + 2)) ^ 2 * B
      = 1792 * 10 ^ 23 * (Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ 14) := by
    rw [hB]; ring
  have hK : 1 ≤ Ct ^ 2 * (5184 : ℝ) ^ 2
      * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ)) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCτ1) (one_le_pow₀ hCG1))
      (Real.one_le_rpow (by linarith [four_le_scale (d := d) ht]) (by nlinarith))
  have hL14 : Real.log ((d : ℝ) * (t + 2)) ^ 2 ≤ Real.log ((d : ℝ) * (t + 2)) ^ 14 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2240 : Real.log ((d : ℝ) * (t + 2)) ^ 2
      ≤ Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ 14 := by
    have := mul_le_mul hK hL14 (by positivity) (by linarith)
    linarith
  linarith
theorem logged_density (Ct : ℝ) (hCt : 1 ≤ Ct) (hDLV : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D σ : ℝ} (hD : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → Real.log D ≤ |ρ.im|) (hLρ : DirichletCharacter.LFunction χ ρ = 0), 1/4 ≤ ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) ((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ∨
    ∃ j < (⌈Real.log (D : ℝ)⌉₊ : ℕ), ∃ k ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ),
      1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) ≤
        ‖∑ n ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n : ℕ) : ℝ) ∧ ((n : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * χ n
            * Complex.exp ((-Real.log n * ρ.im : ℝ) * Complex.I)‖) (hSSE : ∀ {ι : Type} (d : ℕ) [NeZero d] {D t σ : ℝ} (hD : D = d * (t + 2)) (ht : 2 ≤ t) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (_hσ1 : σ ≤ 1) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, σ ≤ (ρ r).re ∧ (ρ r).re ≤ 1 ∧ |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|), ∑ r ∈ s, ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction ((chi r) : DirichletCharacter ℂ _) (((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ^ 2
      ≤ 10 ^ 22 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log D ^ 5 * D ^ ((151/50 : ℝ) * (1 - σ))) (hCI : ∀ {ι : Type} (d : ℕ) [NeZero d] {D σ t : ℝ} (hD1 : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hdt : (d : ℝ) * t ≤ D) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|) {j k : ℕ} (hj : j < (⌈Real.log (D : ℝ)⌉₊ : ℕ)) (hlarge : ∀ r ∈ s, (1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) : ℝ) ≤ ‖(∑ n₉ ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n₉ : ℕ) : ℝ) ∧ ((n₉ : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n₉ : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n₉ : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n₉ : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n₉ : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * ((chi r) : DirichletCharacter ℂ _) n₉ * Complex.exp ((-Real.log n₉ * ((ρ r).im : ℝ) : ℝ) * Complex.I) : ℂ)‖), (s.card : ℝ) ≤ 10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) (hLDS : ∀ (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hL : Real.log ((d : ℝ) * (t + 2)) < 40), ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14) (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 2 ≤ t) :
    ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14 := by
  rcases lt_or_ge (Real.log ((d : ℝ) * (t + 2))) 40 with h | h
  · exact hLDS d hσ hσ1 ht h
  · exact logged_density_large Ct hCt hDLV hSSE hCI hLDS d hσ hσ1 ht h
theorem logged_density_ledger (Ct : ℝ) (hCt : 1 ≤ Ct) (hDLV : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D σ : ℝ} (hD : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → Real.log D ≤ |ρ.im|) (hLρ : DirichletCharacter.LFunction χ ρ = 0), 1/4 ≤ ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) ((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ∨
    ∃ j < (⌈Real.log (D : ℝ)⌉₊ : ℕ), ∃ k ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ),
      1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) ≤
        ‖∑ n ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n : ℕ) : ℝ) ∧ ((n : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * χ n
            * Complex.exp ((-Real.log n * ρ.im : ℝ) * Complex.I)‖) (hSSE : ∀ {ι : Type} (d : ℕ) [NeZero d] {D t σ : ℝ} (hD : D = d * (t + 2)) (ht : 2 ≤ t) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (_hσ1 : σ ≤ 1) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, σ ≤ (ρ r).re ∧ (ρ r).re ≤ 1 ∧ |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|), ∑ r ∈ s, ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction ((chi r) : DirichletCharacter ℂ _) (((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ^ 2
      ≤ 10 ^ 22 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log D ^ 5 * D ^ ((151/50 : ℝ) * (1 - σ))) (hCI : ∀ {ι : Type} (d : ℕ) [NeZero d] {D σ t : ℝ} (hD1 : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hdt : (d : ℝ) * t ≤ D) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|) {j k : ℕ} (hj : j < (⌈Real.log (D : ℝ)⌉₊ : ℕ)) (hlarge : ∀ r ∈ s, (1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) : ℝ) ≤ ‖(∑ n₉ ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n₉ : ℕ) : ℝ) ∧ ((n₉ : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n₉ : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n₉ : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n₉ : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n₉ : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * ((chi r) : DirichletCharacter ℂ _) n₉ * Complex.exp ((-Real.log n₉ * ((ρ r).im : ℝ) : ℝ) * Complex.I) : ℂ)‖), (s.card : ℝ) ≤ 10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) (hLDS : ∀ (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hL : Real.log ((d : ℝ) * (t + 2)) < 40), ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14) (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 2 ≤ t) :
    ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 2 * 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * t) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14 := by
  have h := logged_density Ct hCt hDLV hSSE hCI hLDS d hσ hσ1 ht
  have hdt0 : 0 < (d : ℝ) * t := by have := one_le_d (d := d); nlinarith
  have hD0 : (0 : ℝ) < (d : ℝ) * (t + 2) := by linarith [four_le_scale (d := d) ht]
  have he0 : 0 ≤ (151/50 : ℝ) * (1 - σ) := by nlinarith
  have he1 : (151/50 : ℝ) * (1 - σ) ≤ 1 := by nlinarith
  have hpow : ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
      ≤ 2 * ((d : ℝ) * t) ^ ((151/50 : ℝ) * (1 - σ)) := by
    calc ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
        ≤ (2 * ((d : ℝ) * t)) ^ ((151/50 : ℝ) * (1 - σ)) :=
          Real.rpow_le_rpow hD0.le (scale_le_two_mul ht) he0
      _ = 2 ^ ((151/50 : ℝ) * (1 - σ)) * ((d : ℝ) * t) ^ ((151/50 : ℝ) * (1 - σ)) :=
          Real.mul_rpow (by norm_num) hdt0.le
      _ ≤ 2 * ((d : ℝ) * t) ^ ((151/50 : ℝ) * (1 - σ)) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) he1)
            (Real.rpow_nonneg hdt0.le _)
  have hc : 0 ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
      * Real.log ((d : ℝ) * (t + 2)) ^ 14 := by
    have := (lt_of_lt_of_le one_pos hCt)
    have := GammaStrip.CGamma_pos
    positivity
  calc ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) ≤ _ := h
    _ = (10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log ((d : ℝ) * (t + 2)) ^ 14)
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ)) := by ring
    _ ≤ (10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log ((d : ℝ) * (t + 2)) ^ 14)
          * (2 * ((d : ℝ) * t) ^ ((151/50 : ℝ) * (1 - σ))) :=
        mul_le_mul_of_nonneg_left hpow hc
    _ = _ := by ring
theorem loggedDensity (Ct : ℝ) (hCt : 1 ≤ Ct) (hDLV : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D σ : ℝ} (hD : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → Real.log D ≤ |ρ.im|) (hLρ : DirichletCharacter.LFunction χ ρ = 0), 1/4 ≤ ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) ((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ∨
    ∃ j < (⌈Real.log (D : ℝ)⌉₊ : ℕ), ∃ k ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ),
      1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) ≤
        ‖∑ n ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n : ℕ) : ℝ) ∧ ((n : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * χ n
            * Complex.exp ((-Real.log n * ρ.im : ℝ) * Complex.I)‖) (hSSE : ∀ {ι : Type} (d : ℕ) [NeZero d] {D t σ : ℝ} (hD : D = d * (t + 2)) (ht : 2 ≤ t) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (_hσ1 : σ ≤ 1) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, σ ≤ (ρ r).re ∧ (ρ r).re ≤ 1 ∧ |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|), ∑ r ∈ s, ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction ((chi r) : DirichletCharacter ℂ _) (((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ^ 2
      ≤ 10 ^ 22 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log D ^ 5 * D ^ ((151/50 : ℝ) * (1 - σ))) (hCI : ∀ {ι : Type} (d : ℕ) [NeZero d] {D σ t : ℝ} (hD1 : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hdt : (d : ℝ) * t ≤ D) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|) {j k : ℕ} (hj : j < (⌈Real.log (D : ℝ)⌉₊ : ℕ)) (hlarge : ∀ r ∈ s, (1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) : ℝ) ≤ ‖(∑ n₉ ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n₉ : ℕ) : ℝ) ∧ ((n₉ : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n₉ : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n₉ : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n₉ : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n₉ : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * ((chi r) : DirichletCharacter ℂ _) n₉ * Complex.exp ((-Real.log n₉ * ((ρ r).im : ℝ) : ℝ) * Complex.I) : ℂ)‖), (s.card : ℝ) ≤ 10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) (hLDS : ∀ (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hL : Real.log ((d : ℝ) * (t + 2)) < 40), ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14) : (∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 → ∑ χ₉ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ₉ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ₉ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K : Prop) := by
  refine ⟨2 * 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2, 151/50, 1, 14,
    ?_, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
  · have hCG1 : 1 ≤ (5184 : ℝ) := by rw [GammaStrip.CGamma_def]; norm_num
    have hCτ1 := hCt
    have hK : 1 ≤ Ct ^ 2 * (5184 : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCτ1) (one_le_pow₀ hCG1)
    nlinarith
  · intro d _ t σ ht hσ hσ1
    rw [Real.rpow_one]
    exact logged_density_ledger Ct hCt hDLV hSSE hCI hLDS d hσ hσ1 ht
end
end LoggedDensity
end Carmichael
end
namespace Carmichael
open Classical in
lemma zcb_eq_finsumL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    (∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) = ∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
      DirichletCharacter.LFunction χ s = 0}, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
  have hfin : Set.Finite {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
      DirichletCharacter.LFunction χ s = 0} := finite_LZerosBox χ σ T
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  all_goals rfl
namespace LoggedDensity
open Complex Finset Metric
open LoggedDetector
open Representatives (mem_repIndex rep_mem_zeroFinset good_rep idx_rep abs_im_rep_le sum_good_le_of_localCount)
open scoped Classical
theorem logged_of (hDLV : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D σ : ℝ} (hD : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → Real.log D ≤ |ρ.im|) (hLρ : DirichletCharacter.LFunction χ ρ = 0), 1/4 ≤ ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) ((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-(((ρ : ℂ) + ((((1/2 - (ρ : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ∨
    ∃ j < (⌈Real.log (D : ℝ)⌉₊ : ℕ), ∃ k ≤ (⌈Real.log (D : ℝ)⌉₊ : ℕ),
      1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) ≤
        ‖∑ n ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n : ℕ) : ℝ) ∧ ((n : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * χ n
            * Complex.exp ((-Real.log n * ρ.im : ℝ) * Complex.I)‖) (hSL : ∃ Ct : ℝ, 1 ≤ Ct ∧ (∀ {ι : Type} (d : ℕ) [NeZero d] {D t σ : ℝ} (hD : D = d * (t + 2)) (ht : 2 ≤ t) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (_hσ1 : σ ≤ 1) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, σ ≤ (ρ r).re ∧ (ρ r).re ≤ 1 ∧ |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|), ∑ r ∈ s, ‖((((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ u₉ : ℝ, (Complex.Gamma ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * (((((D : ℝ) ^ (151/100 : ℝ) : ℝ)) : ℝ) : ℂ) ^ ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I) * DirichletCharacter.LFunction ((chi r) : DirichletCharacter ℂ _) (((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) * (∑ δ₉ ∈ Finset.Icc 1 ⌊((2 * (D : ℝ)) : ℝ)⌋₊, ((((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) * ((ArithmeticFunction.moebius ((Nat.gcd (1 : ℕ) δ₉) : ℕ) : ℝ) * (((Nat.gcd (1 : ℕ) δ₉) : ℕ).totient : ℝ) : ℝ) : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) δ₉ * (δ₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ)) * (∏ p₉ ∈ (((∏ p₉ ∈ (1 : ℕ).primeFactors.filter (fun p₉ => ¬ p₉ ∣ (δ₉ : ℕ)), p₉ : ℕ)) : ℕ).primeFactors, (1 + ((((ArithmeticFunction.moebius (p₉ : ℕ) : ℝ) * ((p₉ : ℕ).totient : ℝ) : ℝ) - 1 : ℝ) : ℂ) * ((chi r) : DirichletCharacter ℂ _) p₉ * (p₉ : ℂ) ^ (-((((ρ r) : ℂ) + ((((1/2 - ((ρ r) : ℂ).re) : ℝ) : ℂ) + ((u₉ : ℝ) : ℂ) * Complex.I)) : ℂ))) : ℂ) : ℂ) : ℂ) : ℂ)‖ ^ 2
      ≤ 10 ^ 22 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * Real.log D ^ 5 * D ^ ((151/50 : ℝ) * (1 - σ))) ∧ (∀ (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hL : Real.log ((d : ℝ) * (t + 2)) < 40), ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 10 ^ 27 * Ct ^ 2 * (5184 : ℝ) ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14)) (hCI : ∀ {ι : Type} (d : ℕ) [NeZero d] {D σ t : ℝ} (hD1 : 1 < D) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) (ht : 2 ≤ t) (hdt : (d : ℝ) * t ≤ D) (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ) (hρ : ∀ r ∈ s, |(ρ r).im| ≤ t) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|) {j k : ℕ} (hj : j < (⌈Real.log (D : ℝ)⌉₊ : ℕ)) (hlarge : ∀ r ∈ s, (1 / (8 * ((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) * (((⌈Real.log (D : ℝ)⌉₊ : ℕ) : ℝ) + 1)) : ℝ) ≤ ‖(∑ n₉ ∈ (Finset.Icc 1 ⌈2 ^ ((j : ℕ) + 1) * (D : ℝ)⌉₊ : Finset ℕ), (if 2 ^ (j : ℕ) * (D : ℝ) < ((n₉ : ℕ) : ℝ) ∧ ((n₉ : ℕ) : ℝ) ≤ 2 ^ ((j : ℕ) + 1) * (D : ℝ) ∧ (n₉ : ℕ) ≤ (⌈8 * ((D : ℝ) ^ (151/100 : ℝ) : ℝ) * Real.log (D : ℝ)⌉₊ : ℕ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((2 * (D : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog ((D : ℝ) / (δ₉ : ℕ))) / Real.log (((2 * (D : ℝ)) : ℝ) / (D : ℝ)) : ℝ) : ℝ) * Real.exp (-((n₉ : ℕ) : ℝ) / ((D : ℝ) ^ (151/100 : ℝ) : ℝ)) * (-(Real.log (((n₉ : ℕ) : ℝ) / (2 ^ (j : ℕ) * (D : ℝ))))) ^ (k : ℕ) * ((n₉ : ℕ) : ℝ) ^ (-(σ : ℝ)) : ℝ) : ℂ) else 0 : ℂ) * ((chi r) : DirichletCharacter ℂ _) n₉ * Complex.exp ((-Real.log n₉ * ((ρ r).im : ℝ) : ℝ) * Complex.I) : ℂ)‖), (s.card : ℝ) ≤ 10 ^ 10 * Real.log D ^ 10 * D ^ ((151/50 : ℝ) * (1 - σ))) : ∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧
    ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d,
          ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
        ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K := by
  obtain ⟨Ct, hCt, hSSE, hLDS⟩ := hSL
  obtain ⟨CH, P, c₀, K, h1, h2, h3, h4, h5, h⟩ := loggedDensity Ct hCt hDLV hSSE hCI hLDS
  refine ⟨CH, P, c₀, K, h1, h2, h3, h4, h5, fun d _ t σ ht hσ hσ1 => ?_⟩
  simpa only [zcb_eq_finsumL] using h d t σ ht hσ hσ1
end LoggedDensity
end Carmichael

theorem main : H1 → H2 → H3 → OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1.H1 :=
  fun h1 h2 h3 => Carmichael.LoggedDensity.logged_of h1
    (by
      obtain ⟨Ct, hCt, hSSE, hLDS⟩ := h2
      exact ⟨Ct, hCt, hSSE, fun d _ {σ t} hσ hσ1 ht hL => by
        simpa only [Carmichael.zcb_eq_finsumL] using hLDS d hσ hσ1 ht hL⟩) h3

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1
