import OMAStatements.S_oeis_a359504

-- Credit: @Cameron-Lyons
/-!
# Joel Brennan's conjecture on the first subset product in OEIS A359504

Source https://oeis.org/A359504. Statement formalized by Sudharsan Rajendiran.
This file proves the conjecture for **every finite list** of previous terms.

## Proof outline

Let q be the smallest prime missing from the list. Two distinct new prime
factors of P+1 force P+1 ≥ q(q+1). A single eligible product below q² is
therefore enough. For the primes below 11 we give direct choices, including two
cases for q = 5. For all other q we prove the following uniform bound.

*For every prime q ≥ 11 there is a squarefree v < q², divisible only by
primes below q, such that q divides v+1.* See `Brennan.uniform`.

1. For q ≥ 196000000 use ordered pairs 0 < x,y < q with xy ≡ −1 modulo q.
   We show that some xy is squarefree. Put H = ⌈2q/11⌉, W = q−H, R = √q.
   Weight each coordinate by the convolution of [1,H] and [0,W−1] divided
   by H. In particular the weight at x is at most min(1,x/H). The reference
   mass for a pair is W²/q. Discrete Fourier expansion, Cauchy–Schwarz and
   the Weil bound give discrepancy at most 2RW/H even after multiplying
   the weight by arbitrary linear phases in the two coordinates.
2. Expand the conditions 4 ∤ xy and 9 ∤ xy using centered divisibility
   indicators. This retains at least 0.364 of the reference mass. The
   remaining prime squares on either coordinate cost at most 0.0594 each.
   A common prime p ≤ 0.06R costs at most 0.1465 in total, using convolution
   majorants on short intervals and a sieve for primes in intervals.
3. For 0.06R < p ≤ 11R write x = pa, y = pb. The values n = ab lie in one
   residue class modulo q. For fixed n, assign its prime factors to the
   squarefree divisor a. Erasing one prime ≥ 11 from the assignment pairs
   up possibilities whose combined weight is at most one. A fifth-power
   divisor bound with explicit local factors, averaged over n, gives a
   total cost at most 0.08. For p > 11R count (a,b) first and use the
   opposite roots of p²ab ≡ −1 to bound the cost by 0.0125.
   The union costs at most 0.3578, leaving positive mass. See `Brennan.large`.
4. For 11 ≤ q < 196000000 certify representatives kq−1. Group candidates
   by their residue modulo 210. The grid uses bit sets, in blocks of 311112
   indices, to test small divisors and sieve out square factors through
   14000. A divisor d between k and 209 makes the cofactor smaller than q,
   so no larger prime square can occur. Further witnesses are certified
   by divisibility into a primorial. Every table is checked in the kernel.
   See `Brennan.Grid.bounded` and the final lemma `Brennan.safe`.

## Background and attribution

* The least-missing-prime criterion and small cases use the two host
  reductions by @Air-crypto and @vick33 (PRs #143255 and #167955).
  See also @vavo's notes on the small primes.
* Booker and Pomerance, https://arxiv.org/abs/1607.01557, and Munsch and
  Shparlinski, https://arxiv.org/abs/1710.04705, give general results on
  squarefree smooth representatives. Neither result is assumed here.
* The inverse-pair strategy builds on Kishan Bagaria's A359505 manuscript
  (PR #218369) and @vincentkoc's asymptotic A359504.R2.H2 proof (#268916).
  The quantitative weights, bounds and finite certificates here give an
  explicit overlap between the two ranges. The bit-sieve helpers draw on
  @vincentkoc's A359504.R2.H1 proof (#276993), as detailed below.
* The Kloosterman bound is included from @MK-Henry's proof of MO 290747
  (#211427) via LeanPool and Charlie Dorsey's Weil Bounds Toolkit.
  The original authors' notices and the details of adaptation follow.
-/

namespace Brennan
def Rep (q : ℕ) : Prop := ∃ v : ℕ, Squarefree v ∧ (∀ p ∈ v.primeFactors, p < q) ∧ q ∣ v+1 ∧ v < q^2
end Brennan

/-! ## Fourier discrepancy on the modular hyperbola -/

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

def KW (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ a b : ZMod q, a ≠ 0 ∨ b ≠ 0 →
    ‖∑ x : ZMod q, if x = 0 then (0 : ℂ) else ZMod.stdAddChar (b*x+a*x⁻¹)‖ ≤ 2*Real.sqrt q

def hyp (q : ℕ) [Fact q.Prime] : Finset (ZMod q × ZMod q) :=
  univ.filter fun t => t.1*t.2 = -1

lemma mem_hyp {t : ZMod q × ZMod q} : t ∈ hyp q ↔ t.1*t.2 = -1 := by simp [hyp]

lemma hyp_sum {A : Type} [AddCommMonoid A] (f : ZMod q × ZMod q → A) :
    ∑ t ∈ hyp q, f t =
      ∑ x : ZMod q, if x = 0 then 0 else f (x,-x⁻¹) := by
  rw [hyp, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx]
  have he (y : ZMod q) : x*y = -1 ↔ y = -x⁻¹ := by
    conv_rhs => rw [←mul_right_inj' hx, mul_neg, mul_inv_cancel₀ hx]
  simp [he, hx]

def discrepancy (q : ℕ) [Fact q.Prime] : (ZMod q × ZMod q → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∑ t ∈ hyp q, f t) - (q : ℂ)⁻¹ * ∑ t, f t
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib]; ring
  map_smul' k f := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum]; ring

lemma disc_def (f : ZMod q × ZMod q → ℂ) :
    discrepancy q f = (∑ t ∈ hyp q, f t) - (q : ℂ)⁻¹ * ∑ t, f t := rfl

def harmonic (a b : ZMod q) (t : ZMod q × ZMod q) : ℂ :=
  ZMod.stdAddChar (a*t.1) * ZMod.stdAddChar (b*t.2)

lemma orthog {n : ℕ} [NeZero n] (a : ZMod n) :
    ∑ x : ZMod n, ZMod.stdAddChar (a*x) = if a=0 then (n:ℂ) else 0 := by
  have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar n)
  simp only [ZMod.card, Nat.cast_ite, Nat.cast_zero] at h
  simpa only [mul_comm] using h

lemma disc_harmonic (hw : KW q) (a b : ZMod q) :
    ‖discrepancy q (harmonic a b)‖ ≤ 2*Real.sqrt q := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  rw [disc_def, hyp_sum, Fintype.sum_prod_type]
  have he : (∑ x : ZMod q, ∑ y : ZMod q, harmonic a b (x,y)) =
      (if a=0 then (q:ℂ) else 0) * (if b=0 then (q:ℂ) else 0) := by
    simp only [harmonic, ←mul_sum, ←sum_mul, orthog]
  rw [he]
  by_cases hh : a=0 ∧ b=0
  · obtain ⟨rfl,rfl⟩ := hh
    have hc : (∑ x : ZMod q, if x=0 then (0:ℂ) else 1) = (q:ℂ)-1 := by
      have hi (x : ZMod q) : (if x=0 then (0:ℂ) else 1) = 1-(if x=0 then 1 else 0) := by
        split <;> simp
      simp [hi, sum_sub_distrib,ZMod.card]
    simp only [harmonic,zero_mul,AddChar.map_zero_eq_one,mul_one,hc,ite_true,
      inv_mul_cancel_left₀ hq0,sub_right_comm,sub_self,zero_sub,norm_neg,norm_one]
    linarith [(Real.one_le_sqrt).mpr hq]
  · have hz : (if a=0 then (q:ℂ) else 0) * (if b=0 then (q:ℂ) else 0) = 0 := by
      split_ifs <;> simp; tauto
    rw [hz,mul_zero,sub_zero]
    have hh' : -b ≠ 0 ∨ a ≠ 0 := by simp only [ne_eq,neg_eq_zero]; tauto
    simpa only [harmonic, mul_neg, neg_mul, AddChar.map_add_eq_mul] using hw (-b) a hh'

def spec (f : ZMod q → ℂ) : ℝ := ∑ h, ‖ZMod.dft f h‖

lemma expand (f : ZMod q → ℂ) (x : ZMod q) :
    f x = (q:ℂ)⁻¹ * ∑ h, ZMod.stdAddChar (h*x)*ZMod.dft f h := by
  simpa only [ZMod.invDFT_apply,smul_eq_mul] using
    (congrFun (ZMod.dft.symm_apply_apply f) x).symm

lemma disc_tensor (hw : KW q) (f g : ZMod q → ℂ) :
    ‖discrepancy q (fun t => f t.1 * g t.2)‖ ≤
      2*Real.sqrt q * (spec f/q) * (spec g/q) := by
  have he : (fun t : ZMod q × ZMod q => f t.1 * g t.2) =
      (q:ℂ)⁻¹^2 • ∑ a : ZMod q, ∑ b : ZMod q,
        (ZMod.dft f a * ZMod.dft g b) • harmonic a b := by
    funext t
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, harmonic]
    rw [expand f t.1, expand g t.2, mul_mul_mul_comm, ←sq, sum_mul]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [he, map_smul, smul_eq_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  simp only [map_sum,map_smul,smul_eq_mul]
  calc
    _ ≤ (q:ℝ)⁻¹^2 * ∑ a : ZMod q, ∑ b : ZMod q,
        ‖ZMod.dft f a‖ * ‖ZMod.dft g b‖ * (2*Real.sqrt q) := by
      gcongr
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      rw [norm_mul,norm_mul]
      gcongr
      exact disc_harmonic hw a b
    _ = _ := by simp only [spec,←sum_mul,←mul_sum]; ring

end
end Brennan

/-
The KloostermanWeil sections below reproduce the part of @MK-Henry's
proofs/mo-290747.lean through the prime Weil bound. We omit the later
applications to exponential sums and add the interface lemma weil_bound.

This material is adapted from LeanPool/lean-pool, directory
LeanPool/KloostermanWeil, commit 6b508831f8e5ea6ded0883ba2b3198560d5b1335,
itself adapted from Charlie Dorsey's Weil Bounds Toolkit
(https://github.com/charliedorsey/weil-bounds-toolkit).
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). Released under the Apache 2.0 license.
The prior OMA adaptation removed module system lines, joined the files,
dropped the Chinese remainder part and adapted some proofs to Lean 4.33.1
and the pinned Mathlib.
-/

-- ===== KloostermanWeil: Carlitz.FormalAlgebra =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Formal generating-series algebra

Formal power-series and coefficient identities underlying the Carlitz (1969)
generating method. The particular identities are derived in Lean.
-/


namespace KloostermanWeil.Carlitz

open PowerSeries

/-- The formal series with positive-degree coefficients `K n / n` and constant term zero. -/
noncomputable def KSeries (K : ℕ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else K n / (n : ℂ)

/-- The quadratic formal series `1 + K1 * X + q * X²`. -/
noncomputable def quadraticL (K1 q : ℂ) : ℂ⟦X⟧ :=
  1 + C K1 * X + C q * X ^ 2

@[simp] theorem constantCoeff_quadraticL (K1 q : ℂ) :
    constantCoeff (quadraticL K1 q) = 1 := by
  simp [quadraticL]

theorem derivative_log_mul_one_add_X_C :
    d⁄dX ℂ (log ℂ) * (1 + X) = 1 := by
  rw [deriv_log]
  ext n
  rw [mul_add, mul_one, map_add]
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_mul_X, pow_succ]

theorem derivative_logOf_mul_self
    {f : ℂ⟦X⟧} (hf : constantCoeff f = 1) :
    d⁄dX ℂ (logOf f) * f = d⁄dX ℂ f := by
  have hg0 : constantCoeff (f - 1) = 0 := by
    simp [hf]
  have hg : HasSubst (f - 1) :=
    HasSubst.of_constantCoeff_zero' hg0
  rw [logOf_eq, derivative_subst hg]
  have hlog :=
    congrArg (fun s : ℂ⟦X⟧ => substAlgHom hg s)
      derivative_log_mul_one_add_X_C
  simp only [map_mul, map_add, map_one, substAlgHom_X] at hlog
  have hlog' :
      ((d⁄dX ℂ (log ℂ)).subst (f - 1)) * f = 1 := by
    simpa [← coe_substAlgHom hg] using hlog
  rw [Derivation.map_sub, derivative_one, sub_zero]
  calc
    ((d⁄dX ℂ (log ℂ)).subst (f - 1) * d⁄dX ℂ f) * f =
        d⁄dX ℂ f * (((d⁄dX ℂ (log ℂ)).subst (f - 1)) * f) := by
          ring
    _ = d⁄dX ℂ f := by rw [hlog', mul_one]

@[simp] theorem coeff_KSeries_succ (K : ℕ → ℂ) (n : ℕ) :
    coeff (n + 1) (KSeries K) = K (n + 1) / ((n + 1 : ℕ) : ℂ) := by
  simp [KSeries]

theorem coeff_derivative_KSeries (K : ℕ → ℂ) (n : ℕ) :
    coeff n (d⁄dX ℂ (KSeries K)) = K (n + 1) := by
  rw [coeff_derivative, coeff_KSeries_succ]
  have hcast : (((n + 1 : ℕ) : ℂ)) = (n : ℂ) + 1 := by
    norm_num
  rw [hcast]
  field_simp

theorem coeff_quadraticL_of_three_le
    (K1 q : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    coeff n (quadraticL K1 q) = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp [quadraticL, coeff_X, coeff_X_pow, hn0, hn1, hn2]

theorem coeff_mul_quadraticL
    (D : ℂ⟦X⟧) (K1 q : ℂ) (r : ℕ) :
    coeff (r + 2) (D * quadraticL K1 q) =
      coeff (r + 2) D +
        K1 * coeff (r + 1) D +
        q * coeff r D := by
  have h1 :
      coeff (r + 2) (D * (C K1 * X)) =
        coeff (r + 1) D * K1 := by
    rw [← mul_assoc]
    rw [show (X : ℂ⟦X⟧) = X ^ 1 by simp]
    rw [show r + 2 = (r + 1) + 1 by omega]
    simp [coeff_mul_C]
  have h2 :
      coeff (r + 2) (D * (C q * X ^ 2)) =
        coeff r D * q := by
    rw [← mul_assoc]
    rw [coeff_mul_X_pow]
    simp [coeff_mul_C]
  rw [quadraticL, mul_add, mul_add, map_add, map_add]
  rw [h1, h2]
  simp
  ring

theorem recurrence_shifted_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∀ r : ℕ,
      K (r + 3) + K 1 * K (r + 2) + q * K (r + 1) = 0 := by
  intro r
  have hder :
      d⁄dX ℂ (KSeries K) * quadraticL (K 1) q =
        d⁄dX ℂ (quadraticL (K 1) q) := by
    rw [hgen]
    exact derivative_logOf_mul_self
      (constantCoeff_quadraticL (K 1) q)
  have hc := congrArg (coeff (r + 2)) hder
  rw [coeff_mul_quadraticL] at hc
  rw [coeff_derivative_KSeries, coeff_derivative_KSeries,
    coeff_derivative_KSeries] at hc
  rw [coeff_derivative, coeff_quadraticL_of_three_le (K 1) q (by omega)] at hc
  simp at hc
  simpa [mul_comm, mul_left_comm, mul_assoc,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

theorem recurrence_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∀ n : ℕ, 1 ≤ n →
      K (n + 2) + K 1 * K (n + 1) + q * K n = 0 := by
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    recurrence_shifted_of_generating_identity K q hgen r


open PowerSeries

theorem coeff_one_mul_quadraticL
    (D : ℂ⟦X⟧) (K1 q : ℂ) :
    coeff 1 (D * quadraticL K1 q) =
      coeff 1 D + K1 * coeff 0 D := by
  have h1 :
      coeff 1 (D * (C K1 * X)) =
        coeff 0 D * K1 := by
    rw [← mul_assoc]
    rw [show (X : ℂ⟦X⟧) = X ^ 1 by simp]
    simp [coeff_mul_C]
  have h2 :
      coeff 1 (D * (C q * X ^ 2)) = 0 := by
    rw [← mul_assoc]
    rw [coeff_mul_X_pow']
    simp
  rw [quadraticL, mul_add, mul_add, map_add, map_add]
  rw [h1, h2]
  simp
  ring

theorem K_two_eq_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    K 2 = 2 * q - K 1 ^ 2 := by
  have hder :
      d⁄dX ℂ (KSeries K) * quadraticL (K 1) q =
        d⁄dX ℂ (quadraticL (K 1) q) := by
    rw [hgen]
    exact derivative_logOf_mul_self
      (constantCoeff_quadraticL (K 1) q)
  have hc := congrArg (coeff 1) hder
  rw [coeff_one_mul_quadraticL] at hc
  rw [coeff_derivative_KSeries, coeff_derivative_KSeries] at hc
  rw [coeff_derivative] at hc
  have hq2 : coeff 2 (quadraticL (K 1) q) = q := by
    simp [quadraticL]
  rw [hq2] at hc
  norm_num at hc ⊢
  linear_combination hc


open Polynomial PowerSeries

/-- The quadratic polynomial whose two roots encode the extension-sum recurrence. -/
noncomputable def spectralPoly (K1 q : ℂ) : ℂ[X] :=
  Polynomial.X ^ 2 +
    (Polynomial.C K1 * Polynomial.X +
      Polynomial.C q)

theorem spectralPoly_degree (K1 q : ℂ) :
    (spectralPoly K1 q).degree = 2 := by
  unfold spectralPoly
  rw [degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow 2
  · apply (degree_add_le _ _).trans_lt
    apply max_lt
    · exact (degree_C_mul_X_le K1).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)

theorem exists_spectral_roots_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∃ α β : ℂ,
      α + β = -K 1 ∧
      α * β = q ∧
      ∀ n : ℕ, 1 ≤ n →
        K n = -(α ^ n + β ^ n) := by
  have hdeg : 0 < (spectralPoly (K 1) q).degree := by
    rw [spectralPoly_degree]
    norm_num
  obtain ⟨α, hαroot⟩ := Complex.exists_root hdeg
  have hα' :
      α ^ 2 + (K 1 * α + q) = 0 := by
    simpa [spectralPoly, Polynomial.IsRoot] using hαroot
  have hα :
      α ^ 2 + K 1 * α + q = 0 := by
    linear_combination hα'
  let β : ℂ := -K 1 - α
  have hsum : α + β = -K 1 := by
    dsimp [β]
    ring
  have hprod : α * β = q := by
    dsimp [β]
    linear_combination -hα
  have hβ :
      β ^ 2 + K 1 * β + q = 0 := by
    dsimp [β]
    linear_combination hα
  have hK2 := K_two_eq_of_generating_identity K q hgen
  have hrec := recurrence_of_generating_identity K q hgen
  have hSrec :
      ∀ n : ℕ,
        (-(α ^ (n + 2) + β ^ (n + 2))) +
            K 1 * (-(α ^ (n + 1) + β ^ (n + 1))) +
            q * (-(α ^ n + β ^ n)) = 0 := by
    intro n
    rw [show n + 2 = n + 2 by rfl, show n + 1 = n + 1 by rfl]
    rw [pow_add, pow_add, pow_add, pow_add]
    norm_num
    linear_combination
      -(α ^ n) * hα - (β ^ n) * hβ
  have hshift :
      ∀ r : ℕ,
        K (r + 1) = -(α ^ (r + 1) + β ^ (r + 1)) := by
    intro r
    induction r using Nat.twoStepInduction with
    | zero =>
        simp [hsum]
    | one =>
        rw [hK2]
        have hsquare :
            α ^ 2 + β ^ 2 = (K 1) ^ 2 - 2 * q := by
          calc
            α ^ 2 + β ^ 2 =
                (α + β) ^ 2 - 2 * (α * β) := by ring
            _ = (K 1) ^ 2 - 2 * q := by rw [hsum, hprod]; ring
        rw [hsquare]
        ring
    | more n ih0 ih1 =>
        have hk :=
          hrec (n + 1) (by omega)
        have hs := hSrec (n + 1)
        rw [ih1, ih0] at hk
        linear_combination hk - hs
  refine ⟨α, β, hsum, hprod, ?_⟩
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hshift r


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.DicksonFiniteAlgebra =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Finite-field and Dickson-polynomial algebra

The finite-field notation, elementary Kloosterman sums and Dickson-polynomial
identities used in the Carlitz recurrence. See Carlitz (1969) for the method.
-/


namespace KloostermanWeil.Dickson

open Polynomial

/-- The prime residue ring used as the base field when `p` is prime. -/
abbrev Fp (p : ℕ) := ZMod p
/-- Polynomials over the prime residue ring. -/
abbrev FpPoly (p : ℕ) := Polynomial (Fp p)

/-- Base-field one-parameter Kloosterman sum in the source-normalized sign convention. -/
noncomputable def baseKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℂ :=
  ∑ x : Fp p,
    if x = 0 then 0 else
      ZMod.stdAddChar (x + t * x⁻¹)

/-- Carlitz's multiplicative polynomial weight, specialized to K(1,t).
It is only used on monic polynomials; the zero-constant case is extended by zero. -/
noncomputable def etaPoly
    (p : ℕ) [Fact p.Prime] (t : Fp p) (f : FpPoly p) : ℂ :=
  if f.coeff 0 = 0 then 0
  else ZMod.stdAddChar
    (-f.nextCoeff - t * (f.coeff 1 / f.coeff 0))

lemma etaPoly_one
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    etaPoly p t 1 = 1 := by
  have h0 : (1 : FpPoly p).coeff 0 = 1 := by
    rw [Polynomial.coeff_one]
    norm_num
  have h1 : (1 : FpPoly p).coeff 1 = 0 := by
    rw [Polynomial.coeff_one]
    norm_num
  have hn : (1 : FpPoly p).nextCoeff = 0 := by
    simp [Polynomial.nextCoeff]
  rw [etaPoly, if_neg (by simp [h0])]
  rw [hn, h1, h0]
  simp

lemma etaPoly_mul_of_monic
    (p : ℕ) [Fact p.Prime] (t : Fp p)
    {f g : FpPoly p} (hf : f.Monic) (hg : g.Monic) :
    etaPoly p t (f * g) = etaPoly p t f * etaPoly p t g := by
  by_cases hf0 : f.coeff 0 = 0
  · have hfg0 : (f * g).coeff 0 = 0 := by
      rw [mul_coeff_zero, hf0, zero_mul]
    simp [etaPoly, hf0, hfg0]
  · by_cases hg0 : g.coeff 0 = 0
    · have hfg0 : (f * g).coeff 0 = 0 := by
        rw [mul_coeff_zero, hg0, mul_zero]
      simp [etaPoly, hg0, hfg0]
    · have hfg0 : (f * g).coeff 0 ≠ 0 := by
        rw [mul_coeff_zero]
        exact mul_ne_zero hf0 hg0
      rw [etaPoly, if_neg hfg0,
        etaPoly, if_neg hf0,
        etaPoly, if_neg hg0]
      have harg :
          -(f * g).nextCoeff -
              t * ((f * g).coeff 1 / (f * g).coeff 0) =
            (-f.nextCoeff - t * (f.coeff 1 / f.coeff 0)) +
            (-g.nextCoeff - t * (g.coeff 1 / g.coeff 0)) := by
        rw [hf.nextCoeff_mul hg, mul_coeff_zero, mul_coeff_one]
        field_simp [hf0, hg0]
        ring
      rw [harg, AddChar.map_add_eq_mul]

/-- Canonical monic polynomial with prescribed lower coefficients. -/
noncomputable def monicFromCoeffs
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) : FpPoly p :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

lemma monicFromCoeffs_monic
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).Monic := by
  unfold monicFromCoeffs
  apply (monic_X_pow n).add_of_left
  simpa [degree_X_pow] using
    (degree_sum_fin_lt (fun i : Fin n => a i))

/-- The degree-n coefficient sum in the Carlitz L-polynomial. -/
noncomputable def A
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) : ℂ :=
  ∑ a : Fin n → Fp p, etaPoly p t (monicFromCoeffs p n a)

/-- Degree one coefficient is the base Kloosterman sum. -/
theorem A_one_eq_K
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    A p t 1 = baseKloosterman p t := by
  unfold A baseKloosterman monicFromCoeffs
  simp only [Fin.sum_univ_one]
  let e1 : (Fin 1 → Fp p) ≃ Fp p := Equiv.funUnique (Fin 1) (Fp p)
  let e : (Fin 1 → Fp p) ≃ Fp p := e1.trans (Equiv.neg (Fp p))
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  change etaPoly p t (X ^ 1 + C (a 0) * X ^ 0) =
    if e a = 0 then 0 else ZMod.stdAddChar (e a + t * (e a)⁻¹)
  simp only [pow_one, pow_zero, mul_one]
  change etaPoly p t (X + C (a 0)) =
    if -a 0 = 0 then 0 else ZMod.stdAddChar (-a 0 + t * (-a 0)⁻¹)
  by_cases ha : a 0 = 0
  · simp [etaPoly, ha]
  · have hna : -a 0 ≠ 0 := neg_ne_zero.mpr ha
    simp [etaPoly, ha, hna, Polynomial.nextCoeff]
    congr 2
    field_simp [ha]
    ring

end KloostermanWeil.Dickson


namespace KloostermanWeil.Dickson

open Polynomial

theorem A_zero_eq_one
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    A p t 0 = 1 := by
  unfold A monicFromCoeffs
  simp [etaPoly_one]

/-- The monic quadratic with linear coefficient `b` and constant coefficient `c`. -/
noncomputable def monicQuadratic
    {p : ℕ} [Fact p.Prime] (b c : Fp p) : FpPoly p :=
  X ^ 2 + C b * X + C c

lemma monicQuadratic_monic
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).Monic := by
  unfold monicQuadratic
  rw [add_assoc]
  apply (monic_X_pow 2).add_of_left
  apply (degree_add_le _ _).trans_lt
  apply max_lt
  · exact (degree_C_mul_X_le b).trans_lt (by norm_num)
  · exact degree_C_le.trans_lt (by norm_num)

lemma monicQuadratic_coeff_zero
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).coeff 0 = c := by
  simp [monicQuadratic]

lemma monicQuadratic_coeff_one
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).coeff 1 = b := by
  simp [monicQuadratic]

lemma monicQuadratic_nextCoeff
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).nextCoeff = b := by
  have hdegD : (monicQuadratic b c).degree = (2 : WithBot ℕ) := by
    unfold monicQuadratic
    rw [add_assoc, degree_add_eq_left_of_degree_lt]
    · exact degree_X_pow 2
    · apply (degree_add_le _ _).trans_lt
      apply max_lt
      · exact (degree_C_mul_X_le b).trans_lt (by norm_num)
      · exact degree_C_le.trans_lt (by norm_num)
  have hdeg : (monicQuadratic b c).natDegree = 2 :=
    natDegree_eq_of_degree_eq_some hdegD
  simp [Polynomial.nextCoeff, hdeg, monicQuadratic_coeff_one]

lemma etaPoly_monicQuadratic
    (p : ℕ) [Fact p.Prime] (t b c : Fp p) :
    etaPoly p t (monicQuadratic b c) =
      if c = 0 then 0
      else ZMod.stdAddChar (-(1 + t / c) * b) := by
  rw [etaPoly]
  rw [monicQuadratic_coeff_zero, monicQuadratic_coeff_one,
    monicQuadratic_nextCoeff]
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc]
    congr 2
    field_simp [hc]
    ring

lemma sum_etaPoly_monicQuadratic
    (p : ℕ) [Fact p.Prime] {t c : Fp p} (ht : t ≠ 0) :
    (∑ b : Fp p, etaPoly p t (monicQuadratic b c)) =
      if c = -t then (p : ℂ) else 0 := by
  by_cases hc0 : c = 0
  · have hcnt : c ≠ -t := by
      intro h
      apply ht
      exact neg_eq_zero.mp (h.symm.trans hc0)
    rw [if_neg hcnt]
    simp [etaPoly_monicQuadratic, hc0]
  · rw [show (∑ b : Fp p, etaPoly p t (monicQuadratic b c)) =
      ∑ b : Fp p, ZMod.stdAddChar (-(1 + t / c) * b) by
        apply Fintype.sum_congr
        intro b
        rw [etaPoly_monicQuadratic]
        simp [hc0]]
    by_cases hct : c = -t
    · subst c
      have ht0 : (-t : Fp p) ≠ 0 := neg_ne_zero.mpr ht
      have hcoef : -(1 + t / (-t)) = (0 : Fp p) := by
        have hdiv : t / (-t) = (-1 : Fp p) := by
          field_simp [ht]
        rw [hdiv]
        ring
      simp [hcoef, ZMod.card]
    · have hcoef : -(1 + t / c) ≠ (0 : Fp p) := by
        intro hz
        have hz' : 1 + t / c = 0 := neg_eq_zero.mp hz
        have : c = -t := by
          field_simp [hc0] at hz'
          linear_combination hz'
        exact hct this
      have hnontriv :
          ZMod.stdAddChar.mulShift (-(1 + t / c)) ≠ 1 :=
        ZMod.isPrimitive_stdAddChar p hcoef
      have hsum :=
        AddChar.sum_eq_zero_of_ne_one
          (R := Fp p) (R' := ℂ) hnontriv
      rw [if_neg hct]
      simpa [AddChar.mulShift_apply] using hsum

end KloostermanWeil.Dickson


namespace KloostermanWeil.Dickson

/-- Identify a two-entry coefficient vector with an ordered pair. -/
noncomputable def finTwoCoeffEquiv
    (p : ℕ) :
    (Fin 2 → Fp p) ≃ (Fp p × Fp p) :=
  (Fin.consEquiv (fun _ : Fin 2 => Fp p)).symm |>.trans
    (Equiv.prodCongr (Equiv.refl (Fp p)) (Equiv.funUnique (Fin 1) (Fp p)))

lemma finTwoCoeffEquiv_apply
    (p : ℕ) (a : Fin 2 → Fp p) :
    finTwoCoeffEquiv p a = (a 0, a 1) := by
  rfl

lemma monicFromCoeffs_two
    (p : ℕ) [Fact p.Prime] (a : Fin 2 → Fp p) :
    monicFromCoeffs p 2 a = monicQuadratic (a 1) (a 0) := by
  unfold monicFromCoeffs monicQuadratic
  rw [Fin.sum_univ_two]
  norm_num
  ring

theorem A_two_eq_card
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    A p t 2 = (p : ℂ) := by
  unfold A
  let e := finTwoCoeffEquiv p
  calc
    (∑ a : Fin 2 → Fp p, etaPoly p t (monicFromCoeffs p 2 a)) =
        ∑ z : Fp p × Fp p, etaPoly p t (monicQuadratic z.2 z.1) := by
          apply Fintype.sum_equiv e
          intro a
          rw [monicFromCoeffs_two, finTwoCoeffEquiv_apply]
    _ = ∑ c : Fp p, ∑ b : Fp p, etaPoly p t (monicQuadratic b c) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ c : Fp p, if c = -t then (p : ℂ) else 0 := by
          apply Fintype.sum_congr
          intro c
          exact sum_etaPoly_monicQuadratic p ht
    _ = (p : ℂ) := by
          simp

end KloostermanWeil.Dickson


namespace KloostermanWeil.Dickson

open Polynomial

lemma coeff_fintype_sum
    {R ι : Type*} [Semiring R] [Fintype ι]
    (f : ι → Polynomial R) (j : ℕ) :
    (∑ i : ι, f i).coeff j = ∑ i : ι, (f i).coeff j := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

lemma monicFromCoeffs_degree
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).degree = n := by
  unfold monicFromCoeffs
  rw [degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow n
  · rw [degree_X_pow]
    exact degree_sum_fin_lt a

lemma monicFromCoeffs_coeff_lt
    (p n j : ℕ) [Fact p.Prime] (hj : j < n)
    (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).coeff j = a ⟨j, hj⟩ := by
  unfold monicFromCoeffs
  rw [coeff_add, coeff_X_pow]
  rw [if_neg (Nat.ne_of_lt hj)]
  rw [zero_add, coeff_fintype_sum]
  simp_rw [coeff_C_mul_X_pow]
  let idx : Fin n := ⟨j, hj⟩
  calc
    (∑ x : Fin n, if j = (x : ℕ) then a x else 0) =
        ∑ x : Fin n, if x = idx then a x else 0 := by
          apply Fintype.sum_congr
          intro x
          by_cases h : x = idx
          · subst x
            simp [idx]
          · have hv : j ≠ (x : ℕ) := by
              intro heq
              apply h
              apply Fin.ext
              exact heq.symm
            simp [h, hv]
    _ = a idx := Fintype.sum_ite_eq' idx a
    _ = a ⟨j, hj⟩ := rfl

/-- The index of the final lower coefficient of a positive-degree monic polynomial. -/
noncomputable def lastIndex (n : ℕ) (hn : 0 < n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn (by norm_num)⟩

lemma monicFromCoeffs_nextCoeff
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).nextCoeff = a (lastIndex n hn) := by
  have hd : (monicFromCoeffs p n a).natDegree = n :=
    natDegree_eq_of_degree_eq_some (monicFromCoeffs_degree p n a)
  rw [Polynomial.nextCoeff, hd, if_neg hn.ne']
  exact monicFromCoeffs_coeff_lt p n (n - 1)
    (Nat.sub_lt hn (by norm_num)) a

end KloostermanWeil.Dickson


namespace KloostermanWeil.Dickson

/-- Translate the final lower coefficient by `u`, keeping the other coefficients fixed. -/
noncomputable def shiftLastEquiv
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (u : Fp p) :
    (Fin n → Fp p) ≃ (Fin n → Fp p) where
  toFun a i :=
    if i = lastIndex n hn then a i + u else a i
  invFun a i :=
    if i = lastIndex n hn then a i - u else a i
  left_inv a := by
    funext i
    by_cases hi : i = lastIndex n hn
    · simp [hi]
    · simp [hi]
  right_inv a := by
    funext i
    by_cases hi : i = lastIndex n hn
    · simp [hi]
    · simp [hi]

lemma shiftLastEquiv_at_last
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n hn u a (lastIndex n hn) =
      a (lastIndex n hn) + u := by
  simp [shiftLastEquiv]

lemma shiftLastEquiv_at_zero
    (p n : ℕ) [Fact p.Prime] (hn2 : 2 ≤ n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn2) u a
        ⟨0, lt_of_lt_of_le (by norm_num) hn2⟩ =
      a ⟨0, lt_of_lt_of_le (by norm_num) hn2⟩ := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn2
  have hne :
      (⟨0, hn⟩ : Fin n) ≠ lastIndex n hn := by
    intro h
    have hv := congrArg Fin.val h
    simp [lastIndex] at hv
    omega
  simp [shiftLastEquiv, hne]

lemma shiftLastEquiv_at_one
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn3) u a
        ⟨1, lt_of_lt_of_le (by norm_num) hn3⟩ =
      a ⟨1, lt_of_lt_of_le (by norm_num) hn3⟩ := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  have hne :
      (⟨1, by omega⟩ : Fin n) ≠ lastIndex n hn := by
    intro h
    have hv := congrArg Fin.val h
    simp [lastIndex] at hv
    omega
  simp [shiftLastEquiv, hne]

lemma etaPoly_shiftLast
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n)
    (t u : Fp p) (a : Fin n → Fp p) :
    etaPoly p t
        (monicFromCoeffs p n
          (shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn3) u a)) =
      ZMod.stdAddChar (-u) * etaPoly p t (monicFromCoeffs p n a) := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  let sh := shiftLastEquiv p n hn u a
  have h0lt : 0 < n := hn
  have h1lt : 1 < n := by omega
  have hsh0 : sh ⟨0, h0lt⟩ = a ⟨0, h0lt⟩ := by
    dsimp [sh]
    exact shiftLastEquiv_at_zero p n (by omega) u a
  have hsh1 : sh ⟨1, h1lt⟩ = a ⟨1, h1lt⟩ := by
    dsimp [sh]
    exact shiftLastEquiv_at_one p n hn3 u a
  have hshL :
      sh (lastIndex n hn) = a (lastIndex n hn) + u := by
    dsimp [sh]
    exact shiftLastEquiv_at_last p n hn u a
  have hc0 :
      (monicFromCoeffs p n sh).coeff 0 =
        (monicFromCoeffs p n a).coeff 0 := by
    rw [monicFromCoeffs_coeff_lt p n 0 h0lt,
      monicFromCoeffs_coeff_lt p n 0 h0lt, hsh0]
  have hc1 :
      (monicFromCoeffs p n sh).coeff 1 =
        (monicFromCoeffs p n a).coeff 1 := by
    rw [monicFromCoeffs_coeff_lt p n 1 h1lt,
      monicFromCoeffs_coeff_lt p n 1 h1lt, hsh1]
  have hnxt :
      (monicFromCoeffs p n sh).nextCoeff =
        (monicFromCoeffs p n a).nextCoeff + u := by
    rw [monicFromCoeffs_nextCoeff p n hn sh,
      monicFromCoeffs_nextCoeff p n hn a, hshL]
  change etaPoly p t (monicFromCoeffs p n sh) =
    ZMod.stdAddChar (-u) * etaPoly p t (monicFromCoeffs p n a)
  by_cases hzero : (monicFromCoeffs p n a).coeff 0 = 0
  · have hzero' : (monicFromCoeffs p n sh).coeff 0 = 0 := by
      rwa [hc0]
    simp [etaPoly, hzero, hzero']
  · have hzero' : (monicFromCoeffs p n sh).coeff 0 ≠ 0 := by
      rwa [hc0]
    rw [etaPoly, if_neg hzero', etaPoly, if_neg hzero]
    rw [hnxt, hc1, hc0]
    have harg :
        (-( (monicFromCoeffs p n a).nextCoeff + u) -
            t * ((monicFromCoeffs p n a).coeff 1 /
              (monicFromCoeffs p n a).coeff 0)) =
          -u +
            (-(monicFromCoeffs p n a).nextCoeff -
              t * ((monicFromCoeffs p n a).coeff 1 /
                (monicFromCoeffs p n a).coeff 0)) := by
      ring
    rw [harg, AddChar.map_add_eq_mul]

theorem A_eq_zero_of_three_le
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (t : Fp p) :
    A p t n = 0 := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  let e := shiftLastEquiv p n hn (1 : Fp p)
  let S : ℂ := A p t n
  have hperm :
      (∑ a : Fin n → Fp p,
        etaPoly p t (monicFromCoeffs p n (e a))) = S := by
    unfold S A
    exact Equiv.sum_comp e
      (fun a : Fin n → Fp p => etaPoly p t (monicFromCoeffs p n a))
  have hphase :
      S = ZMod.stdAddChar (-1 : Fp p) * S := by
    calc
      S = ∑ a : Fin n → Fp p,
          etaPoly p t (monicFromCoeffs p n (e a)) := hperm.symm
      _ = ∑ a : Fin n → Fp p,
          ZMod.stdAddChar (-1 : Fp p) *
            etaPoly p t (monicFromCoeffs p n a) := by
            apply Fintype.sum_congr
            intro a
            exact etaPoly_shiftLast p n hn3 t 1 a
      _ = ZMod.stdAddChar (-1 : Fp p) *
          (∑ a : Fin n → Fp p,
            etaPoly p t (monicFromCoeffs p n a)) := by
            rw [Finset.mul_sum]
      _ = ZMod.stdAddChar (-1 : Fp p) * S := rfl
  have hne : ZMod.stdAddChar (-1 : Fp p) ≠ 1 := by
    intro h
    have hz :
        (-1 : Fp p) = 0 :=
      ((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p (-1)).mp h
    simp at hz
  have hzero :
      (ZMod.stdAddChar (-1 : Fp p) - 1) * S = 0 := by
    calc
      (ZMod.stdAddChar (-1 : Fp p) - 1) * S =
          ZMod.stdAddChar (-1 : Fp p) * S - S := by ring
      _ = 0 := by rw [← hphase, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

end KloostermanWeil.Dickson


namespace KloostermanWeil.Dickson

open Polynomial

theorem dickson_one_eval_add_of_mul
    {R : Type*} [CommRing R] (x y a : R) (hxy : x * y = a) :
    ∀ n : ℕ, (Polynomial.dickson 1 a n).eval (x + y) = x ^ n + y ^ n
  | 0 => by norm_num [Polynomial.dickson_zero]
  | 1 => by simp [Polynomial.dickson_one]
  | n + 2 => by
      rw [Polynomial.dickson_add_two, eval_sub, eval_mul, eval_X]
      simp only [eval_mul, eval_C]
      rw [dickson_one_eval_add_of_mul x y a hxy (n + 1),
        dickson_one_eval_add_of_mul x y a hxy n]
      rw [← hxy]
      simp only [pow_succ]
      ring

end KloostermanWeil.Dickson

end

-- ===== KloostermanWeil: Carlitz.FactorData =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Monic factorization data

Encodes monic polynomial factorizations as finite data for Carlitz-type generating
identities (Carlitz 1969).
-/


namespace KloostermanWeil.Carlitz

open Polynomial
open UniqueFactorizationMonoid

/-- Polynomials over the prime residue ring. -/
abbrev FpPoly (p : ℕ) := Polynomial (ZMod p)

/-- Monic polynomials of the specified natural degree. -/
def MonicDeg (p n : ℕ) :=
  {f : FpPoly p // f.Monic ∧ f.natDegree = n}

/-- Multisets of monic irreducibles whose degrees sum to the specified total degree. -/
def FactorData (p n : ℕ) :=
  {s : Multiset (FpPoly p) //
    (∀ q ∈ s, Irreducible q ∧ q.Monic) ∧
    (s.map Polynomial.natDegree).sum = n}

/-- The normalized irreducible factor multiset of a monic polynomial. -/
noncomputable def factorDataOf
    (p n : ℕ) [Fact p.Prime] :
    MonicDeg p n → FactorData p n := by
  intro f
  let s := normalizedFactors f.1
  have hfac : ∀ q ∈ s, Irreducible q ∧ q.Monic := by
    intro q hq
    refine ⟨irreducible_of_normalized_factor q hq, ?_⟩
    have hnorm := normalize_normalized_factor q hq
    exact (normalize_eq_self_iff_monic
      (ne_zero_of_mem_normalizedFactors hq)).mp hnorm
  refine ⟨s, hfac, ?_⟩
  have hprod :
      s.prod = f.1 := by
    dsimp [s]
    rw [prod_normalizedFactors_eq f.2.1.ne_zero,
      f.2.1.normalize_eq_self]
  calc
    (s.map Polynomial.natDegree).sum =
        s.prod.natDegree := by
          symm
          exact natDegree_multiset_prod_of_monic s
            (fun q hq => (hfac q hq).2)
    _ = f.1.natDegree := by rw [hprod]
    _ = n := f.2.2

/-- Reconstruct a monic polynomial by multiplying its irreducible factor data. -/
noncomputable def monicDegOfFactorData
    (p n : ℕ) [Fact p.Prime] :
    FactorData p n → MonicDeg p n := by
  intro s
  have hmonic : ∀ q ∈ s.1, q.Monic :=
    fun q hq => (s.2.1 q hq).2
  refine ⟨s.1.prod, ?_, ?_⟩
  · simpa using
      (monic_multiset_prod_of_monic s.1 (fun q => q) hmonic)
  · rw [natDegree_multiset_prod_of_monic s.1 hmonic]
    exact s.2.2

theorem factorData_left_inv
    (p n : ℕ) [Fact p.Prime] (f : MonicDeg p n) :
    monicDegOfFactorData p n (factorDataOf p n f) = f := by
  apply Subtype.ext
  change (normalizedFactors f.1).prod = f.1
  rw [prod_normalizedFactors_eq f.2.1.ne_zero,
    f.2.1.normalize_eq_self]

theorem factorData_right_inv
    (p n : ℕ) [Fact p.Prime] (s : FactorData p n) :
    factorDataOf p n (monicDegOfFactorData p n s) = s := by
  apply Subtype.ext
  change normalizedFactors s.1.prod = s.1
  rw [normalizedFactors_prod_eq s.1 (fun q hq => (s.2.1 q hq).1)]
  calc
    s.1.map normalize = s.1.map id := by
      apply Multiset.map_congr rfl
      intro q hq
      exact (s.2.1 q hq).2.normalize_eq_self
    _ = s.1 := Multiset.map_id _

/-- Unique factorization as an equivalence between monic polynomials and factor data. -/
noncomputable def monicFactorEquiv
    (p n : ℕ) [Fact p.Prime] :
    MonicDeg p n ≃ FactorData p n where
  toFun := factorDataOf p n
  invFun := monicDegOfFactorData p n
  left_inv := factorData_left_inv p n
  right_inv := factorData_right_inv p n


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.CoefficientEquivalence =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Coefficients of monic polynomials

Equivalences between coefficient vectors and monic polynomials used in the Carlitz
factorization. The coefficient algebra is proved here.
-/


namespace KloostermanWeil.Carlitz

open Polynomial
open KloostermanWeil.Dickson

/-- Adjoin a leading coefficient of one to a vector of lower coefficients. -/
noncomputable def coeffVectorToMonic
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) → MonicDeg p n := by
  intro a
  refine ⟨monicFromCoeffs p n a, monicFromCoeffs_monic p n a, ?_⟩
  exact natDegree_eq_of_degree_eq_some
    (monicFromCoeffs_degree p n a)

/-- Extract the coefficients below the leading term of a monic polynomial. -/
noncomputable def monicToCoeffVector
    (p n : ℕ) :
    MonicDeg p n → (Fin n → ZMod p) :=
  fun f i => f.1.coeff i

theorem coeffVector_left_inv
    (p n : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) :
    monicToCoeffVector p n (coeffVectorToMonic p n a) = a := by
  funext i
  exact monicFromCoeffs_coeff_lt p n i.1 i.2 a

theorem coeffVector_right_inv
    (p n : ℕ) [Fact p.Prime] (f : MonicDeg p n) :
    coeffVectorToMonic p n (monicToCoeffVector p n f) = f := by
  apply Subtype.ext
  let g := monicFromCoeffs p n (monicToCoeffVector p n f)
  have hgMonic : g.Monic := monicFromCoeffs_monic p n _
  have hgDeg : g.natDegree = n :=
    natDegree_eq_of_degree_eq_some
      (monicFromCoeffs_degree p n (monicToCoeffVector p n f))
  change g = f.1
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · change g.coeff k = f.1.coeff k
    simpa [g, monicToCoeffVector] using
      (monicFromCoeffs_coeff_lt p n k hk (monicToCoeffVector p n f))
  · have hnk : n ≤ k := Nat.le_of_not_gt hk
    by_cases hEq : k = n
    · subst k
      have hfTop : f.1.coeff n = 1 := by
        calc
          f.1.coeff n = f.1.leadingCoeff := by
            rw [Polynomial.leadingCoeff, f.2.2]
          _ = 1 := f.2.1
      have hgTop : g.coeff n = 1 := by
        calc
          g.coeff n = g.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hgDeg]
          _ = 1 := hgMonic
      exact hgTop.trans hfTop.symm
    · have hlt : n < k := lt_of_le_of_ne hnk (Ne.symm hEq)
      have hf0 : f.1.coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simpa [f.2.2] using hlt)
      have hg0 : g.coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simpa [hgDeg] using hlt)
      exact hg0.trans hf0.symm

/-- Monic degree-`n` polynomials parametrized by their `n` lower coefficients. -/
noncomputable def coeffVectorEquivMonicDeg
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) ≃ MonicDeg p n where
  toFun := coeffVectorToMonic p n
  invFun := monicToCoeffVector p n
  left_inv := coeffVector_left_inv p n
  right_inv := coeffVector_right_inv p n


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.FactorWeight =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Multiplicative polynomial weights

Relates multiplicative polynomial weights to factorization data in the Carlitz (1969)
extension-sum construction.
-/


namespace KloostermanWeil.Carlitz

open Polynomial
open KloostermanWeil.Dickson

theorem etaPoly_multiset_prod_of_monic
    (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (s : Multiset (Polynomial (ZMod p)))
    (hs : ∀ f ∈ s, f.Monic) :
    etaPoly p t s.prod =
      (s.map (etaPoly p t)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
      simp [etaPoly_one]
  | @cons f s ih =>
      have hf : f.Monic := hs f (Multiset.mem_cons_self _ _)
      have hs' : ∀ g ∈ s, g.Monic :=
        fun g hg => hs g (Multiset.mem_cons_of_mem hg)
      have hprod : s.prod.Monic := by
        simpa using
          (monic_multiset_prod_of_monic s (fun g => g) hs')
      rw [Multiset.prod_cons, etaPoly_mul_of_monic p t hf hprod,
        Multiset.map_cons, Multiset.prod_cons, ih hs']

/-- The product of the additive-character weights of the irreducible factors. -/
noncomputable def factorWeight
    (p : ℕ) [Fact p.Prime] (t : ZMod p) {n : ℕ}
    (s : FactorData p n) : ℂ :=
  (s.1.map (etaPoly p t)).prod

theorem etaPoly_eq_factorWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (f : MonicDeg p n) :
    etaPoly p t f.1 =
      factorWeight p t (factorDataOf p n f) := by
  let s := UniqueFactorizationMonoid.normalizedFactors f.1
  have hmonic : ∀ q ∈ s, q.Monic := by
    intro q hq
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hq
    exact (normalize_eq_self_iff_monic
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq)).mp hnorm
  have hprod : s.prod = f.1 := by
    dsimp [s]
    rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq f.2.1.ne_zero,
      f.2.1.normalize_eq_self]
  unfold factorWeight
  have hval :
      (factorDataOf p n f).1 =
        UniqueFactorizationMonoid.normalizedFactors f.1 := by
    rfl
  rw [hval]
  change etaPoly p t f.1 =
    ((UniqueFactorizationMonoid.normalizedFactors f.1).map
      (etaPoly p t)).prod
  calc
    etaPoly p t f.1 = etaPoly p t s.prod := by
      exact congrArg (etaPoly p t) hprod.symm
    _ = (s.map (etaPoly p t)).prod :=
      etaPoly_multiset_prod_of_monic p t s hmonic
    _ = ((UniqueFactorizationMonoid.normalizedFactors f.1).map
          (etaPoly p t)).prod := by
      rfl

/-- Parametrize irreducible factor data by the lower coefficients of its product. -/
noncomputable def coeffFactorEquiv
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) ≃ FactorData p n :=
  (coeffVectorEquivMonicDeg p n).trans (monicFactorEquiv p n)

theorem A_eq_factorData_sum
    (p : ℕ) [Fact p.Prime] (t : ZMod p) (n : ℕ) :
    A p t n =
      letI : Fintype (FactorData p n) :=
        Fintype.ofEquiv (Fin n → ZMod p) (coeffFactorEquiv p n)
      ∑ s : FactorData p n, factorWeight p t s := by
  classical
  let e := coeffFactorEquiv p n
  let : Fintype (FactorData p n) :=
    Fintype.ofEquiv (Fin n → ZMod p) e
  unfold A
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  change etaPoly p t (monicFromCoeffs p n a) =
    factorWeight p t
      (factorDataOf p n (coeffVectorToMonic p n a))
  exact etaPoly_eq_factorWeight p n t
    (coeffVectorToMonic p n a)


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Weil.PrimeFoundation =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Prime Kloosterman sums and normalization

Additive-character conventions and elementary identities for the classical prime sums.
References: Weil (1948); Harcos (2015), equation (1).
-/


namespace KloostermanWeil

/-- The prime-modulus sum of the additive phase `b*x + a/x` over nonzero residues. -/
noncomputable def kloostermanSumPrime (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) : ℂ :=
  ∑ x : ZMod p, if x = 0 then 0 else ZMod.stdAddChar (b * x + a * x⁻¹)

/-- Inversion as an involutive permutation of a prime residue field, including zero. -/
noncomputable def zmodInvEquiv (p : ℕ) [Fact p.Prime] : ZMod p ≃ ZMod p where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv

lemma kloostermanSumPrime_zero_left (p : ℕ) [Fact p.Prime]
    (b : ZMod p) (hb : b ≠ 0) :
    kloostermanSumPrime p 0 b = -1 := by
  unfold kloostermanSumPrime
  rw [← gaussSum_one_left (ψ := (ZMod.stdAddChar (N := p)).mulShift b)]
  · rw [gaussSum]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h0 : x = 0
    · subst x
      simp [MulChar.map_zero]
    · have hxunit : IsUnit x := isUnit_iff_ne_zero.mpr h0
      simp [h0, AddChar.mulShift_apply, MulChar.one_apply hxunit]
  · intro h
    have hp : (ZMod.stdAddChar (N := p)).IsPrimitive :=
      ZMod.isPrimitive_stdAddChar p
    exact hp hb h

lemma kloostermanSumPrime_comm (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) :
    kloostermanSumPrime p a b = kloostermanSumPrime p b a := by
  unfold kloostermanSumPrime
  apply Fintype.sum_equiv (zmodInvEquiv p)
  intro x
  by_cases h0 : x = 0
  · subst x
    simp [zmodInvEquiv]
  · have hinv0 : x⁻¹ ≠ 0 := inv_ne_zero h0
    simp [zmodInvEquiv, h0, hinv0, add_comm]

lemma kloostermanSumPrime_zero_right (p : ℕ) [Fact p.Prime]
    (a : ZMod p) (ha : a ≠ 0) :
    kloostermanSumPrime p a 0 = -1 := by
  rw [kloostermanSumPrime_comm]
  exact kloostermanSumPrime_zero_left p a ha

lemma kloostermanSumPrime_zero_zero (p : ℕ) [Fact p.Prime] :
    kloostermanSumPrime p 0 0 = (p : ℂ) - 1 := by
  unfold kloostermanSumPrime
  simp only [zero_mul, add_zero, AddChar.map_zero_eq_one]
  have hone :
      (∑ x : ZMod p, if x = 0 then (1 : ℂ) else 0) = 1 := by
    exact Fintype.sum_ite_eq' 0 (fun _ : ZMod p => (1 : ℂ))
  calc
    (∑ x : ZMod p, if x = 0 then 0 else (1 : ℂ)) =
        ∑ x : ZMod p, ((1 : ℂ) - if x = 0 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h0 : x = 0 <;> simp [h0]
    _ = (∑ _x : ZMod p, (1 : ℂ)) -
        (∑ x : ZMod p, if x = 0 then (1 : ℂ) else 0) := by
          rw [Finset.sum_sub_distrib]
    _ = (p : ℂ) - 1 := by
          rw [hone]
          simp

/-- The prime Kloosterman bound with both coefficients nonzero, proved by `prime_bound`. -/
def PrimeNondegenerateWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
    a ≠ 0 → b ≠ 0 →
      ‖kloostermanSumPrime p a b‖ ≤ 2 * Real.sqrt p


/-- Classical prime Kloosterman sum in conventional coefficient order:
    S(m,n;p) = ∑_{x mod p, x ≠ 0} e_p(m x + n x⁻¹).
This matches Weil (1948), up to the standard additive-character notation. -/
noncomputable def weilKloostermanPrime
    (p : ℕ) [Fact p.Prime] (m n : ZMod p) : ℂ :=
  ∑ x : ZMod p,
    if x = 0 then 0 else ZMod.stdAddChar (m * x + n * x⁻¹)

/-- Exact normalization bridge: the prime sum agrees with the classical
Kloosterman sum with the two coefficients named in the opposite order. -/
theorem kloostermanSumPrime_eq_weilKloostermanPrime
    (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    kloostermanSumPrime p a b = weilKloostermanPrime p b a := by
  rfl

/-- Classical prime Kloosterman–Weil bound in conventional coefficient order.
This proposition is proved in `LeanPool.KloostermanWeil.Weil.PrimeKloosterman` using a
Carlitz recurrence and a Stepanov point-count estimate.

Source: André Weil, "On Some Exponential Sums",
Proc. Natl. Acad. Sci. U.S.A. 34 (1948), 204-207,
DOI 10.1073/pnas.34.5.204. -/
def Weil1948PrimeKloostermanBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m n : ZMod p),
    m ≠ 0 → n ≠ 0 →
      ‖weilKloostermanPrime p m n‖ ≤ 2 * Real.sqrt p

/-- The nondegenerate formulation and the classical Weil statement are exactly
equivalent; there is no remaining normalization or convention gap. -/
theorem primeNondegenerateWeil_iff_weil1948 :
    PrimeNondegenerateWeil ↔ Weil1948PrimeKloostermanBound := by
  constructor
  · intro h p _ m n hm hn
    rw [← kloostermanSumPrime_eq_weilKloostermanPrime p n m]
    exact h p n m hn hm
  · intro h p _ a b ha hb
    rw [kloostermanSumPrime_eq_weilKloostermanPrime]
    exact h p b a hb ha


/-- Elementary nonzero scaling reduction:
for nonzero m,n mod p, K_p(n,m) = K_p(m*n,1), equivalently in the
source-normalized order S(m,n;p) = S(1,m*n;p). -/
theorem weilKloostermanPrime_scaling
    (p : ℕ) [Fact p.Prime] (m n : ZMod p)
    (hm : m ≠ 0) :
    weilKloostermanPrime p m n =
      weilKloostermanPrime p 1 (m * n) := by
  unfold weilKloostermanPrime
  let e : ZMod p ≃ ZMod p :=
    Equiv.mulLeft₀ m hm
  apply Fintype.sum_equiv e
  intro x
  by_cases hx : x = 0
  · subst x
    simp [e, Equiv.mulLeft₀]
  · have hmx : m * x ≠ 0 := mul_ne_zero hm hx
    have hminv : m * m⁻¹ = (1 : ZMod p) := mul_inv_cancel₀ hm
    change
      (if x = 0 then 0 else ZMod.stdAddChar (m * x + n * x⁻¹)) =
      (if m * x = 0 then 0
       else ZMod.stdAddChar (1 * (m * x) + (m * n) * (m * x)⁻¹))
    rw [if_neg hx, if_neg hmx, one_mul, mul_inv_rev]
    congr 2
    calc
      n * x⁻¹ = (n * x⁻¹) * 1 := by rw [mul_one]
      _ = (n * x⁻¹) * (m * m⁻¹) := by rw [hminv]
      _ = m * n * (x⁻¹ * m⁻¹) := by ac_rfl

theorem kloostermanSumPrime_scaling
    (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hb : b ≠ 0) :
    kloostermanSumPrime p a b =
      kloostermanSumPrime p (b * a) 1 := by
  rw [kloostermanSumPrime_eq_weilKloostermanPrime]
  rw [weilKloostermanPrime_scaling p b a hb]
  rfl

/-- The prime Kloosterman bound after normalizing the linear coefficient to one. -/
def OneParameterPrimeWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p),
    a ≠ 0 →
      ‖kloostermanSumPrime p a 1‖ ≤ 2 * Real.sqrt p

theorem primeNondegenerateWeil_iff_oneParameter :
    PrimeNondegenerateWeil ↔ OneParameterPrimeWeil := by
  constructor
  · intro h p _ a ha
    exact h p a 1 ha one_ne_zero
  · intro h p _ a b ha hb
    rw [kloostermanSumPrime_scaling p a b hb]
    exact h p (b * a) (mul_ne_zero hb ha)

end KloostermanWeil

end

-- ===== KloostermanWeil: Carlitz.ExtensionDefinitions =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Extension-field Kloosterman sums

Defines additive characters, trace maps and sums over finite extensions. Compare
Carlitz (1969), equations (2.8)–(2.13); the exact Lean normalization is specified by
the definitions below.
-/


namespace KloostermanWeil.Carlitz

/-- The prime residue ring used as the base field when `p` is prime. -/
abbrev Fp (p : ℕ) := ZMod p
/-- The chosen finite Galois extension of the prime field. -/
abbrev Ext (p n : ℕ) [Fact p.Prime] := GaloisField p n

/-- Canonical additive character on the chosen degree-n extension:
the base standard additive character composed with algebra trace. -/
noncomputable def psiExt
    (p n : ℕ) [Fact p.Prime] :
    AddChar (Ext p n) ℂ where
  toFun x := ZMod.stdAddChar (Algebra.trace (Fp p) (Ext p n) x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, AddChar.map_add_eq_mul]

/-- Carlitz extension-field Kloosterman sum in prime-modulus argument/sign convention. -/
noncomputable def Kext
    (p n : ℕ) [Fact p.Prime] (t : Fp p) : ℂ := by
  classical
  letI := Fintype.ofFinite (Ext p n)
  exact ∑ x : Ext p n,
    if x = 0 then 0
    else psiExt p n
      (x + algebraMap (Fp p) (Ext p n) t * x⁻¹)

/-- Canonical degree-one change of variables from the base field. -/
noncomputable def degreeOneEquiv
    (p : ℕ) [Fact p.Prime] :
    Fp p ≃ₐ[Fp p] Ext p 1 :=
  (GaloisField.equivZmodP p).symm

lemma trace_degreeOneEquiv
    (p : ℕ) [Fact p.Prime] (x : Fp p) :
    Algebra.trace (Fp p) (Ext p 1) (degreeOneEquiv p x) = x := by
  rw [Algebra.trace_eq_of_algEquiv (degreeOneEquiv p) x]
  exact Algebra.trace_self_apply x

lemma psiExt_degreeOneEquiv
    (p : ℕ) [Fact p.Prime] (x : Fp p) :
    psiExt p 1 (degreeOneEquiv p x) = ZMod.stdAddChar x := by
  simp [psiExt, trace_degreeOneEquiv]

theorem Kext_one_eq_kloostermanSumPrime
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kext p 1 t = KloostermanWeil.kloostermanSumPrime p t 1 := by
  classical
  let := Fintype.ofFinite (Ext p 1)
  let e := degreeOneEquiv p
  unfold Kext KloostermanWeil.kloostermanSumPrime
  symm
  refine Fintype.sum_equiv e.toEquiv
    (fun x : Fp p =>
      if x = 0 then (0 : ℂ) else
        ZMod.stdAddChar (1 * x + t * x⁻¹))
    (fun y : Ext p 1 =>
      if y = 0 then (0 : ℂ) else
        psiExt p 1 (y + algebraMap (Fp p) (Ext p 1) t * y⁻¹)) ?_
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [e, degreeOneEquiv]
  · have hex : e.toEquiv x ≠ 0 := by
      simpa using ((map_ne_zero e).2 hx)
    simp only [if_neg hx, if_neg hex]
    change ZMod.stdAddChar (1 * x + t * x⁻¹) =
      psiExt p 1
        (e x + algebraMap (Fp p) (Ext p 1) t * (e x)⁻¹)
    have het :
        e t = algebraMap (Fp p) (Ext p 1) t := by
      simpa using e.commutes t
    have harg :
        e (x + t * x⁻¹) =
          e x + algebraMap (Fp p) (Ext p 1) t * (e x)⁻¹ := by
      rw [map_add, map_mul, map_inv₀, het]
    rw [← harg, psiExt_degreeOneEquiv]
    simp


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.MinimalPolynomialInverse =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Minimal polynomials and inverse sums

Minimal-polynomial identities used to express inverse terms in extension-field
Kloosterman sums (Carlitz 1969).
-/


namespace KloostermanWeil.Carlitz

open Polynomial

lemma minpoly_coeff_zero_ne_zero_of_ne_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (minpoly K x).coeff 0 ≠ 0 := by
  intro h0
  have hXd : (X : Polynomial K) ∣ minpoly K x :=
    Polynomial.X_dvd_iff.mpr h0
  have hminIrred : Irreducible (minpoly K x) :=
    minpoly.irreducible (IsIntegral.of_finite K x)
  have hrev : minpoly K x ∣ (X : Polynomial K) :=
    (irreducible_X : Irreducible (X : Polynomial K)).dvd_symm hminIrred hXd
  obtain ⟨g, hg⟩ := hrev
  have heval := congrArg (fun f : Polynomial K => Polynomial.aeval x f) hg
  simp only [map_mul, aeval_X, minpoly.aeval, zero_mul] at heval
  exact hx heval

lemma adjoin_inv_eq_adjoin
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} :
    IntermediateField.adjoin K ({x⁻¹} : Set L) =
      IntermediateField.adjoin K ({x} : Set L) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    exact (IntermediateField.adjoin K ({x} : Set L)).inv_mem
      (IntermediateField.mem_adjoin_simple_self K x)
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    have hxin :
        x⁻¹ ∈ IntermediateField.adjoin K ({x⁻¹} : Set L) :=
      IntermediateField.mem_adjoin_simple_self K x⁻¹
    have hinv :=
      (IntermediateField.adjoin K ({x⁻¹} : Set L)).inv_mem hxin
    simpa only [inv_inv, SetLike.mem_coe] using hinv

lemma minpoly_inv_natDegree_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} :
    (minpoly K x⁻¹).natDegree = (minpoly K x).natDegree := by
  have hxint : IsIntegral K x := IsIntegral.of_finite K x
  have hxinvint : IsIntegral K x⁻¹ := IsIntegral.of_finite K x⁻¹
  calc
    (minpoly K x⁻¹).natDegree =
        Module.finrank K
          (IntermediateField.adjoin K ({x⁻¹} : Set L)) := by
      symm
      exact IntermediateField.adjoin.finrank hxinvint
    _ =
        Module.finrank K
          (IntermediateField.adjoin K ({x} : Set L)) := by
      rw [adjoin_inv_eq_adjoin]
    _ = (minpoly K x).natDegree :=
      IntermediateField.adjoin.finrank hxint

/-- The reciprocal minimal polynomial normalized using its constant coefficient. -/
noncomputable def invMinpolyCandidate
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (x : L) : Polynomial K :=
  C ((minpoly K x).coeff 0)⁻¹ * (minpoly K x).reverse

lemma invMinpolyCandidate_monic
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (invMinpolyCandidate K L x).Monic := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 := by
    exact minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have htrail : P.trailingCoeff = P.coeff 0 :=
    Polynomial.trailingCoeff_eq_coeff_zero hc
  unfold invMinpolyCandidate
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.reverse_leadingCoeff, htrail]
  exact inv_mul_cancel₀ hc

lemma invMinpolyCandidate_aeval_inv
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx : x ≠ 0) :
    Polynomial.aeval x⁻¹ (invMinpolyCandidate K L x) = 0 := by
  let : Invertible x := invertibleOfNonzero hx
  unfold invMinpolyCandidate
  rw [Polynomial.aeval_mul, Polynomial.aeval_C]
  apply mul_eq_zero_of_right
  change Polynomial.eval₂ (algebraMap K L) x⁻¹ (minpoly K x).reverse = 0
  have h :=
    (Polynomial.eval₂_reverse_eq_zero_iff
      (algebraMap K L) x (minpoly K x)).2
      (by simpa [Polynomial.aeval_def] using minpoly.aeval K x)
  simpa using h

lemma invMinpolyCandidate_natDegree
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (invMinpolyCandidate K L x).natDegree =
      (minpoly K x).natDegree := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have hrevdeg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree,
      (Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc))]
    omega
  unfold invMinpolyCandidate
  rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]
  exact hrevdeg

theorem minpoly_inv_eq_normalized_reverse
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    minpoly K x⁻¹ =
      invMinpolyCandidate K L x := by
  symm
  apply minpoly.unique_of_degree_le_degree_minpoly
  · exact invMinpolyCandidate_monic hx
  · exact invMinpolyCandidate_aeval_inv hx
  · rw [Polynomial.degree_eq_natDegree
          (invMinpolyCandidate_monic hx).ne_zero,
      invMinpolyCandidate_natDegree hx,
      Polynomial.degree_eq_natDegree
        (minpoly.monic (IsIntegral.of_finite K x⁻¹)).ne_zero,
      minpoly_inv_natDegree_eq]


lemma reverse_nextCoeff_eq_coeff_one
    {K : Type*} [Field K] {P : Polynomial K}
    (hdeg : 0 < P.natDegree) (hc : P.coeff 0 ≠ 0) :
    P.reverse.nextCoeff = P.coeff 1 := by
  have hrevdeg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree,
      (Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc))]
    omega
  rw [Polynomial.nextCoeff_of_natDegree_pos
    (by simpa [hrevdeg] using hdeg)]
  rw [hrevdeg, Polynomial.coeff_reverse]
  rw [Polynomial.revAt_le (Nat.sub_le _ _)]
  have hcalc : P.natDegree - (P.natDegree - 1) = 1 := by omega
  rw [hcalc]

theorem minpoly_inv_nextCoeff_eq_coeff_one_div_coeff_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (minpoly K x⁻¹).nextCoeff =
      (minpoly K x).coeff 1 / (minpoly K x).coeff 0 := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have hdeg : 0 < P.natDegree :=
    minpoly.natDegree_pos (IsIntegral.of_finite K x)
  rw [minpoly_inv_eq_normalized_reverse hx]
  unfold invMinpolyCandidate
  rw [Polynomial.nextCoeff_C_mul,
    reverse_nextCoeff_eq_coeff_one hdeg hc]
  simp [P, div_eq_mul_inv, mul_comm]


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.ClassValue =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Trace characters of polynomial classes

Relates extension-field trace characters to values on polynomial classes. The
underlying construction follows Carlitz (1969).
-/


namespace KloostermanWeil.Carlitz

open Polynomial

lemma trace_carlitz_arg
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (t : K) {x : L} (hx : x ≠ 0) :
    Algebra.trace K L
        (x + algebraMap K L t * x⁻¹) =
      (Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L : K) *
        (-(minpoly K x).nextCoeff -
          t * ((minpoly K x).coeff 1 / (minpoly K x).coeff 0)) := by
  have hxtrace :=
    trace_eq_finrank_mul_minpoly_nextCoeff (K := K) x
  have hinvtrace :=
    trace_eq_finrank_mul_minpoly_nextCoeff (K := K) x⁻¹
  have hfin :
      Module.finrank (IntermediateField.adjoin K ({x⁻¹} : Set L)) L =
        Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L := by
    rw [adjoin_inv_eq_adjoin]
  have hnext :=
    minpoly_inv_nextCoeff_eq_coeff_one_div_coeff_zero
      (K := K) (L := L) hx
  rw [map_add]
  rw [show algebraMap K L t * x⁻¹ = t • x⁻¹ by
    rw [Algebra.smul_def]]
  rw [map_smul]
  rw [hxtrace, hinvtrace, hfin, hnext]
  ring


theorem psiExt_carlitz_arg_eq_etaPoly_pow
    (p n : ℕ) [Fact p.Prime]
    (t : Fp p) {x : Ext p n} (hx : x ≠ 0) :
    psiExt p n
        (x + algebraMap (Fp p) (Ext p n) t * x⁻¹) =
      KloostermanWeil.Dickson.etaPoly p t (minpoly (Fp p) x) ^
        Module.finrank
          (IntermediateField.adjoin (Fp p) ({x} : Set (Ext p n)))
          (Ext p n) := by
  have hc :
      (minpoly (Fp p) x).coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  rw [show psiExt p n
      (x + algebraMap (Fp p) (Ext p n) t * x⁻¹) =
      ZMod.stdAddChar
        (Algebra.trace (Fp p) (Ext p n)
          (x + algebraMap (Fp p) (Ext p n) t * x⁻¹)) by rfl]
  rw [trace_carlitz_arg t hx]
  unfold KloostermanWeil.Dickson.etaPoly
  rw [if_neg hc]
  simpa [nsmul_eq_mul] using
    (AddChar.map_nsmul_eq_pow
      ZMod.stdAddChar
      (Module.finrank
        (IntermediateField.adjoin (Fp p) ({x} : Set (Ext p n)))
        (Ext p n))
      (-(minpoly (Fp p) x).nextCoeff -
        t * ((minpoly (Fp p) x).coeff 1 /
          (minpoly (Fp p) x).coeff 0)))


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.ConjugateDecomposition =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Conjugate decomposition

Decomposes sums into Frobenius-conjugate classes in the extension-field argument of
Carlitz (1969).
-/


namespace KloostermanWeil.Carlitz

open Polynomial

/-- Partition an algebra extension into its conjugacy classes over the base field. -/
noncomputable def conjSigmaEquiv
    (F L : Type*) [Field F] [Field L] [Algebra F L] :
    (Σ c : ConjRootClass F L, c.carrier) ≃ L where
  toFun z := z.2.1
  invFun x := ⟨ConjRootClass.mk F x, ⟨x, rfl⟩⟩
  left_inv z := by
    rcases z with ⟨c, ⟨x, hx⟩⟩
    have hc : ConjRootClass.mk F x = c :=
      ConjRootClass.mem_carrier.mp hx
    subst c
    rfl
  right_inv x := rfl

theorem sum_eq_sum_conjRootClass
    {F L M : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype L] [Fintype (ConjRootClass F L)]
    [∀ c : ConjRootClass F L, Fintype c.carrier]
    [AddCommMonoid M] (f : L → M) :
    (∑ x : L, f x) =
      ∑ c : ConjRootClass F L, ∑ x : c.carrier, f x.1 := by
  classical
  symm
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (conjSigmaEquiv F L)
    (fun z => f z.2.1) f (fun _ => rfl)


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.ClassGhost =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Conjugacy-class ghost sums

Conjugate polynomial classes and ghost sums used in the Carlitz recurrence. The
extension-sum method is from Carlitz (1969); the class decomposition is formalized
here.
-/


namespace KloostermanWeil.Carlitz

open Polynomial

lemma conjCarrier_card_eq_minpoly_natDegree
    (p n : ℕ) [Fact p.Prime]
    (c : ConjRootClass (Fp p) (Ext p n))
    [Fintype c.carrier] :
    Fintype.card c.carrier = c.minpoly.natDegree := by
  let e : c.carrier ≃ c.minpoly.rootSet (Ext p n) := {
    toFun x := ⟨x.1, by
      rw [c.rootSet_minpoly_eq_carrier]
      exact x.2⟩
    invFun x := ⟨x.1, by
      rw [← c.rootSet_minpoly_eq_carrier]
      exact x.2⟩
    left_inv x := by apply Subtype.ext; rfl
    right_inv x := by apply Subtype.ext; rfl
  }
  calc
    Fintype.card c.carrier =
        Fintype.card (c.minpoly.rootSet (Ext p n)) :=
      Fintype.card_congr e
    _ = c.minpoly.natDegree :=
      Polynomial.card_rootSet_eq_natDegree
        c.separable_minpoly c.splits_minpoly

lemma minpoly_eq_class_minpoly
    (p n : ℕ) [Fact p.Prime]
    {c : ConjRootClass (Fp p) (Ext p n)}
    (y : c.carrier) :
    minpoly (Fp p) (y : Ext p n) = c.minpoly := by
  have hy : ConjRootClass.mk (Fp p) (y : Ext p n) = c :=
    ConjRootClass.mem_carrier.mp y.2
  calc
    minpoly (Fp p) (y : Ext p n) =
        (ConjRootClass.mk (Fp p) (y : Ext p n)).minpoly := by
      symm
      exact ConjRootClass.minpoly_mk (K := Fp p) (y : Ext p n)
    _ = c.minpoly := congrArg ConjRootClass.minpoly hy

lemma relative_finrank_eq_total_div_classDegree
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    {c : ConjRootClass (Fp p) (Ext p n)}
    (y : c.carrier) :
    Module.finrank
        (IntermediateField.adjoin (Fp p) ({(y : Ext p n)} : Set (Ext p n)))
        (Ext p n) =
      n / c.minpoly.natDegree := by
  let M :=
    IntermediateField.adjoin (Fp p) ({(y : Ext p n)} : Set (Ext p n))
  have hyint : IsIntegral (Fp p) (y : Ext p n) :=
    IsIntegral.of_finite (Fp p) (y : Ext p n)
  have hbase :
      Module.finrank (Fp p) M = c.minpoly.natDegree := by
    calc
      Module.finrank (Fp p) M =
          (minpoly (Fp p) (y : Ext p n)).natDegree :=
        IntermediateField.adjoin.finrank hyint
      _ = c.minpoly.natDegree := by
        rw [minpoly_eq_class_minpoly p n y]
  have htotal :
      Module.finrank (Fp p) (Ext p n) = n :=
    GaloisField.finrank p (NeZero.ne n)
  have hdegpos : 0 < c.minpoly.natDegree := by
    rw [← minpoly_eq_class_minpoly p n y]
    exact minpoly.natDegree_pos hyint
  have hbase0 : Module.finrank (Fp p) M ≠ 0 := by
    rw [hbase]
    exact hdegpos.ne'
  have hcancel :=
    Module.finrank_div_finrank_cancel_left
      (Fp p) M (Ext p n) hbase0
  calc
    Module.finrank M (Ext p n) =
        Module.finrank (Fp p) (Ext p n) /
          Module.finrank (Fp p) M := hcancel.symm
    _ = n / c.minpoly.natDegree := by
      rw [htotal, hbase]


/-- The conjugacy-class expansion of the extension sum, weighted by class cardinality. -/
noncomputable def classGhost
    (p n : ℕ) [Fact p.Prime] (t : Fp p) : ℂ := by
  classical
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  exact ∑ c : ConjRootClass (Fp p) (Ext p n),
    if c = 0 then 0
    else (c.minpoly.natDegree : ℂ) *
      KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
        (n / c.minpoly.natDegree)

theorem Kext_eq_classGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    Kext p n t = classGhost p n t := by
  classical
  let := Fintype.ofFinite (Ext p n)
  let : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  let := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  unfold Kext classGhost
  rw [sum_eq_sum_conjRootClass
    (F := Fp p) (L := Ext p n) (M := ℂ)]
  apply Fintype.sum_congr
  intro c
  by_cases hc : c = 0
  · subst c
    rw [if_pos rfl]
    apply Fintype.sum_eq_zero
    intro y
    have hy0 : (y : Ext p n) = 0 :=
      (ConjRootClass.mk_eq_zero_iff (K := Fp p) (y : Ext p n)).mp y.2
    simp [hy0]
  · rw [if_neg hc]
    calc
      (∑ y : c.carrier,
          if (y : Ext p n) = 0 then 0
          else psiExt p n
            ((y : Ext p n) +
              algebraMap (Fp p) (Ext p n) t * (y : Ext p n)⁻¹)) =
        ∑ _y : c.carrier,
          KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
            (n / c.minpoly.natDegree) := by
          apply Fintype.sum_congr
          intro y
          have hyne : (y : Ext p n) ≠ 0 := by
            intro hy0
            have hyc :
                ConjRootClass.mk (Fp p) (y : Ext p n) = c :=
              ConjRootClass.mem_carrier.mp y.2
            rw [hy0, ConjRootClass.mk_zero] at hyc
            exact hc hyc.symm
          rw [if_neg hyne]
          rw [psiExt_carlitz_arg_eq_etaPoly_pow p n t hyne]
          rw [minpoly_eq_class_minpoly p n y]
          rw [relative_finrank_eq_total_div_classDegree p n y]
      _ =
        (c.minpoly.natDegree : ℂ) *
          KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
            (n / c.minpoly.natDegree) := by
          rw [← conjCarrier_card_eq_minpoly_natDegree p n c]
          simp [nsmul_eq_mul]


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.RelevantIrreducibles =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Irreducibles in the generating identity

Organizes the irreducible polynomial factors that contribute to the Carlitz (1969)
generating-series construction.
-/


namespace KloostermanWeil.Carlitz

open Polynomial

/-- Monic irreducibles whose degree divides the extension degree. -/
def RelevantIrred
    (p n : ℕ) [Fact p.Prime] :=
  {P : Polynomial (Fp p) //
    P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n}

/-- Associate to a conjugacy class its monic irreducible minimal polynomial. -/
noncomputable def classToRelevant
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : ConjRootClass (Fp p) (Ext p n)) :
    RelevantIrred p n := by
  refine ⟨c.minpoly, c.monic_minpoly, c.irreducible_minpoly, ?_⟩
  have hd :
      c.minpoly.natDegree ∣
        Module.finrank (Fp p) (Ext p n) := by
    induction c with
    | h x =>
        simpa [ConjRootClass.minpoly_mk] using
          (minpoly.degree_dvd (IsIntegral.of_finite (Fp p) x))
  rw [GaloisField.finrank p (NeZero.ne n)] at hd
  exact hd

lemma classToRelevant_injective
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Function.Injective (classToRelevant p n) := by
  intro c d h
  apply ConjRootClass.minpoly_injective
  exact congrArg Subtype.val h

lemma classToRelevant_surjective
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Function.Surjective (classToRelevant p n) := by
  intro P
  rcases P with ⟨P, hmonic, hirr, hdeg⟩
  let : Fact (Irreducible P) := ⟨hirr⟩
  let KP := AdjoinRoot P
  have hfinK :
      Module.finrank (Fp p) KP = P.natDegree := by
    exact finrank_quotient_span_eq_natDegree
  have hfinL :
      Module.finrank (Fp p) (Ext p n) = n :=
    GaloisField.finrank p (NeZero.ne n)
  have hdvd :
      Module.finrank (Fp p) KP ∣
        Module.finrank (Fp p) (Ext p n) := by
    rw [hfinK, hfinL]
    exact hdeg
  obtain ⟨phi⟩ :=
    FiniteField.nonempty_algHom_of_finrank_dvd
      (F := Fp p) (K := KP) (L := Ext p n) hdvd
  let x : Ext p n := phi (AdjoinRoot.root P)
  have hx : Polynomial.aeval x P = 0 := by
    have htransport :=
      Polynomial.hom_eval₂
        P (AdjoinRoot.of P) phi.toRingHom (AdjoinRoot.root P)
    rw [AdjoinRoot.eval₂_root, map_zero] at htransport
    have hcomp :
        phi.toRingHom.comp (AdjoinRoot.of P) =
          algebraMap (Fp p) (Ext p n) := by
      ext a
      exact phi.commutes a
    rw [hcomp] at htransport
    exact htransport.symm
  let c := ConjRootClass.mk (Fp p) x
  refine ⟨c, ?_⟩
  apply Subtype.ext
  change c.minpoly = P
  rw [ConjRootClass.minpoly_mk]
  exact (minpoly.eq_of_irreducible_of_monic hirr hx hmonic).symm

/-- Conjugacy classes in a finite extension parametrized by relevant irreducibles. -/
noncomputable def classRelevantEquiv
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    ConjRootClass (Fp p) (Ext p n) ≃ RelevantIrred p n :=
  Equiv.ofBijective (classToRelevant p n)
    ⟨classToRelevant_injective p n,
     classToRelevant_surjective p n⟩


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.IrreducibleGhost =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Irreducible-class ghost sums

Expresses the extension sum using irreducible polynomial classes, in the Carlitz
(1969) recurrence framework.
-/


namespace KloostermanWeil.Carlitz

open Polynomial

/-- The extension-sum ghost component indexed by relevant irreducible polynomials. -/
noncomputable def irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) : ℂ := by
  classical
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  letI : Fintype (RelevantIrred p n) :=
    Fintype.ofEquiv
      (ConjRootClass (Fp p) (Ext p n))
      (classRelevantEquiv p n)
  exact ∑ P : RelevantIrred p n,
    (P.1.natDegree : ℂ) *
      KloostermanWeil.Dickson.etaPoly p t P.1 ^
        (n / P.1.natDegree)

lemma minpoly_zero_class_eq_X
    (p n : ℕ) [Fact p.Prime] :
    (0 : ConjRootClass (Fp p) (Ext p n)).minpoly =
      (X : Polynomial (Fp p)) := by
  change minpoly (Fp p) (0 : Ext p n) = X
  simp

theorem classGhost_eq_irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    classGhost p n t = irredGhost p n t := by
  classical
  let : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  let := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  let e := classRelevantEquiv p n
  let : Fintype (RelevantIrred p n) :=
    Fintype.ofEquiv
      (ConjRootClass (Fp p) (Ext p n)) e
  unfold classGhost irredGhost
  refine Fintype.sum_equiv e
    (fun c : ConjRootClass (Fp p) (Ext p n) =>
      if c = 0 then (0 : ℂ)
      else (c.minpoly.natDegree : ℂ) *
        KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree))
    (fun P : RelevantIrred p n =>
      (P.1.natDegree : ℂ) *
        KloostermanWeil.Dickson.etaPoly p t P.1 ^
          (n / P.1.natDegree)) ?_
  intro c
  change
    (if c = 0 then (0 : ℂ)
      else (c.minpoly.natDegree : ℂ) *
        KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree)) =
      (c.minpoly.natDegree : ℂ) *
        KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree)
  by_cases hc : c = 0
  · subst c
    rw [if_pos rfl, minpoly_zero_class_eq_X p n]
    simp [KloostermanWeil.Dickson.etaPoly, NeZero.ne n]
  · rw [if_neg hc]

theorem Kext_eq_irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    Kext p n t = irredGhost p n t := by
  rw [Kext_eq_classGhost, classGhost_eq_irredGhost]


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.NewtonIndex =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Indexing Newton sums

Finite indexing and coefficient identities for the Newton-sum recurrence associated
with Carlitz (1969).
-/


namespace KloostermanWeil.Carlitz

open Polynomial
open KloostermanWeil.Dickson

theorem prod_heq_of_heq
    {α α' β β' : Type}
    {a : α} {a' : α'} {b : β} {b' : β'}
    (ha : a ≍ a') (hb : b ≍ b') :
    (a,b) ≍ (a',b') := by
  cases ha
  cases hb
  rfl

theorem nested_sigma_heq
    {α : Type}
    {γ : α → Type}
    {δ : (a : α) → γ a → Type}
    {a a' : α} (ha : a = a')
    {q : γ a} {q' : γ a'}
    (hq : q ≍ q')
    {k : δ a q} {k' : δ a' q'}
    (hk : k ≍ k') :
    (Sigma.mk q k : Σ z : γ a, δ a z) ≍
      (Sigma.mk q' k' : Σ z : γ a', δ a' z) := by
  subst a'
  have hqe : q = q' := eq_of_heq hq
  subst q'
  have hke : k = k' := eq_of_heq hk
  subst k'
  rfl

noncomputable instance factorDataFintype
    (p n : ℕ) [Fact p.Prime] :
    Fintype (FactorData p n) :=
  Fintype.ofEquiv (Fin n → ZMod p) (coeffFactorEquiv p n)

noncomputable instance relevantIrredFintype
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Fintype (RelevantIrred p n) := by
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  exact Fintype.ofEquiv
    (ConjRootClass (Fp p) (Ext p n))
    (classRelevantEquiv p n)

/-- Factor data with a chosen irreducible factor and one occurrence of that factor. -/
abbrev PointedFactorData
    (p n : ℕ) [Fact p.Prime] :=
  Σ s : FactorData p n,
    Σ q : {q : Polynomial (ZMod p) // q ∈ s.1.toFinset},
      Fin (s.1.count q.1)

/-- An irreducible prime-power contribution together with complementary factor data. -/
abbrev PrimePowerDecomp
    (p n : ℕ) [Fact p.Prime] :=
  Σ j : Fin n,
    RelevantIrred p (j.1 + 1) ×
      FactorData p (n - (j.1 + 1))

/-- Insert the indicated irreducible power and mark its final occurrence. -/
noncomputable def primePowerToPointed
    (p n : ℕ) [Fact p.Prime] :
    PrimePowerDecomp p n → PointedFactorData p n := by
  rintro ⟨j, P, u⟩
  let d := P.1.natDegree
  have hdpos : 0 < d := P.2.2.1.natDegree_pos
  have hdvd : d ∣ j.1 + 1 := P.2.2.2
  let r := (j.1 + 1) / d
  have hrpos : 0 < r := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) hdvd
    · exact hdpos
  have hrne : r ≠ 0 := Nat.ne_of_gt hrpos
  have hrd : r * d = j.1 + 1 := by
    dsimp [r]
    exact Nat.div_mul_cancel hdvd
  let sm : Multiset (Polynomial (ZMod p)) :=
    Multiset.replicate r P.1 + u.1
  have hfac :
      ∀ q ∈ sm, Irreducible q ∧ q.Monic := by
    intro q hq
    rcases Multiset.mem_add.mp hq with hq | hq
    · have hqp : q = P.1 :=
        (Multiset.mem_replicate.mp hq).2
      subst q
      exact ⟨P.2.2.1, P.2.1⟩
    · exact u.2.1 q hq
  have hdeg :
      (sm.map Polynomial.natDegree).sum = n := by
    dsimp [sm]
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate]
    rw [Nat.nsmul_eq_mul, u.2.2, hrd]
    have hjle : j.1 + 1 ≤ n := by omega
    omega
  let s : FactorData p n := ⟨sm, hfac, hdeg⟩
  have hmem : P.1 ∈ s.1.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_add.mpr
    exact Or.inl (Multiset.mem_replicate.mpr ⟨hrne, rfl⟩)
  let qsub : {q : Polynomial (ZMod p) // q ∈ s.1.toFinset} :=
    ⟨P.1, hmem⟩
  have hcount : r - 1 < s.1.count P.1 := by
    dsimp [s, sm]
    rw [Multiset.count_add, Multiset.count_replicate_self]
    omega
  exact ⟨s, qsub, ⟨r - 1, hcount⟩⟩

/-- Remove the irreducible power ending at the marked occurrence. -/
noncomputable def pointedToPrimePower
    (p n : ℕ) [Fact p.Prime] :
    PointedFactorData p n → PrimePowerDecomp p n := by
  rintro ⟨s, qsub, k⟩
  let q := qsub.1
  have hq : q ∈ s.1 := by
    exact Multiset.mem_toFinset.mp qsub.2
  have hqfac := s.2.1 q hq
  have hdpos : 0 < q.natDegree := hqfac.1.natDegree_pos
  let r := k.1 + 1
  have hrcount : r ≤ s.1.count q := by
    simp [r, q]
  have hrep : Multiset.replicate r q ≤ s.1 :=
    Multiset.le_count_iff_replicate_le.mp hrcount
  let um : Multiset (Polynomial (ZMod p)) :=
    s.1 - Multiset.replicate r q
  have hadd : Multiset.replicate r q + um = s.1 := by
    dsimp [um]
    exact add_tsub_cancel_of_le hrep
  have hjle : r * q.natDegree ≤ n := by
    have hsdeg := s.2.2
    rw [← hadd] at hsdeg
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul] at hsdeg
    omega
  have hjpos : 0 < r * q.natDegree := Nat.mul_pos (by
    dsimp [r]; omega) hdpos
  let jval := r * q.natDegree
  let j : Fin n := ⟨jval - 1, by
    dsimp [jval]
    omega⟩
  have hj1 : j.1 + 1 = jval := by
    dsimp [j, jval]
    omega
  let P : RelevantIrred p (j.1 + 1) := by
    refine ⟨q, hqfac.2, hqfac.1, ?_⟩
    rw [hj1]
    exact dvd_mul_left q.natDegree r
  have hufac :
      ∀ a ∈ um, Irreducible a ∧ a.Monic := by
    intro a ha
    have ha' : a ∈ s.1 := by
      rw [← hadd]
      exact Multiset.mem_add.mpr (Or.inr ha)
    exact s.2.1 a ha'
  have hudeg :
      (um.map Polynomial.natDegree).sum =
        n - (j.1 + 1) := by
    have hsdeg := s.2.2
    rw [← hadd] at hsdeg
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul] at hsdeg
    rw [hj1]
    omega
  let u : FactorData p (n - (j.1 + 1)) :=
    ⟨um, hufac, hudeg⟩
  exact ⟨j, P, u⟩


theorem pointed_primePower_left
    (p n : ℕ) [Fact p.Prime]
    (z : PrimePowerDecomp p n) :
    pointedToPrimePower p n (primePowerToPointed p n z) = z := by
  rcases z with ⟨j, P, u⟩
  let out :=
    pointedToPrimePower p n
      (primePowerToPointed p n ⟨j, (P, u)⟩)
  have hdpos : 0 < P.1.natDegree := P.2.2.1.natDegree_pos
  have hdvd : P.1.natDegree ∣ j.1 + 1 := P.2.2.2
  have hqpos : 0 < (j.1 + 1) / P.1.natDegree := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) hdvd
    · exact hdpos
  have hqone : 1 ≤ (j.1 + 1) / P.1.natDegree := by omega
  have hmul :
      ((j.1 + 1) / P.1.natDegree) * P.1.natDegree = j.1 + 1 :=
    Nat.div_mul_cancel hdvd
  have hidx :
      (((j.1 + 1) / P.1.natDegree - 1 + 1) *
          P.1.natDegree) - 1 = j.1 := by
    rw [Nat.sub_add_cancel hqone, hmul]
    omega
  have hidx1 :
      ((((j.1 + 1) / P.1.natDegree - 1 + 1) *
          P.1.natDegree) - 1) + 1 = j.1 + 1 := by
    rw [hidx]
  have hres :
      (Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 + u.1) -
          Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 = u.1 := by
    exact add_tsub_cancel_left _ _
  have hrepQ :
      Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 =
        P.1 ::ₘ Multiset.replicate
          ((j.1 + 1) / P.1.natDegree - 1) P.1 := by
    calc
      Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 =
          Multiset.replicate
            (((j.1 + 1) / P.1.natDegree - 1) + 1) P.1 := by
              rw [Nat.sub_add_cancel hqone]
      _ = _ := Multiset.replicate_succ _ _
  have hres' :
      (Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 + u.1).erase P.1 -
          Multiset.replicate ((j.1 + 1) / P.1.natDegree - 1) P.1 = u.1 := by
    simp [hrepQ]
  have hj : out.1 = j := by
    apply Fin.ext
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul]
  have hPval : out.2.1.1 = P.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower]
  have hUval : out.2.2.1 = u.1 := by
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul, hidx, hidx1] using hres'
  have hjval : out.1.1 = j.1 := congrArg Fin.val hj
  have hpPred :
      ∀ Q : Polynomial (ZMod p),
        (Q.Monic ∧ Irreducible Q ∧ Q.natDegree ∣ out.1.1 + 1) ↔
        (Q.Monic ∧ Irreducible Q ∧ Q.natDegree ∣ j.1 + 1) := by
    intro Q
    rw [hjval]
  have huPred :
      ∀ sm : Multiset (Polynomial (ZMod p)),
        ((∀ q ∈ sm, Irreducible q ∧ q.Monic) ∧
          (sm.map Polynomial.natDegree).sum = n - (out.1.1 + 1)) ↔
        ((∀ q ∈ sm, Irreducible q ∧ q.Monic) ∧
          (sm.map Polynomial.natDegree).sum = n - (j.1 + 1)) := by
    intro sm
    rw [hjval]
  have hP : out.2.1 ≍ P := by
    exact (Subtype.heq_iff_coe_eq hpPred).2 hPval
  have hU : out.2.2 ≍ u := by
    exact (Subtype.heq_iff_coe_eq huPred).2 hUval
  have hsnd : out.2 ≍ (P, u) :=
    prod_heq_of_heq hP hU
  exact Sigma.ext hj hsnd

theorem primePower_pointed_left
    (p n : ℕ) [Fact p.Prime]
    (z : PointedFactorData p n) :
    primePowerToPointed p n (pointedToPrimePower p n z) = z := by
  rcases z with ⟨s, q, k⟩
  let out :=
    primePowerToPointed p n
      (pointedToPrimePower p n ⟨s, ⟨q, k⟩⟩)
  have hqmem : q.1 ∈ s.1 :=
    Multiset.mem_toFinset.mp q.2
  have hdpos : 0 < q.1.natDegree :=
    (s.2.1 q.1 hqmem).1.natDegree_pos
  have hrcount : k.1 + 1 ≤ s.1.count q.1 :=
    Nat.succ_le_of_lt k.2
  have hrep : Multiset.replicate (k.1 + 1) q.1 ≤ s.1 :=
    Multiset.le_count_iff_replicate_le.mp hrcount
  have hcancel :
      Multiset.replicate (k.1 + 1) q.1 +
          (s.1 - Multiset.replicate (k.1 + 1) q.1) = s.1 :=
    add_tsub_cancel_of_le hrep
  have hprodpos : 0 < (k.1 + 1) * q.1.natDegree :=
    Nat.mul_pos (by omega) hdpos
  have hsubadd :
      (k.1 + 1) * q.1.natDegree - 1 + 1 =
        (k.1 + 1) * q.1.natDegree :=
    Nat.sub_add_cancel (by omega)
  have hdiv :
      ((k.1 + 1) * q.1.natDegree) / q.1.natDegree =
        k.1 + 1 := by
    simpa [Nat.mul_comm] using Nat.mul_div_right (k.1 + 1) hdpos
  have hidx :
      (((k.1 + 1) * q.1.natDegree - 1 + 1) /
          q.1.natDegree) - 1 = k.1 := by
    rw [hsubadd, hdiv]
    omega
  have hsval :
      Multiset.replicate
          (((k.1 + 1) * q.1.natDegree - 1 + 1) /
            q.1.natDegree) q.1 +
        (s.1 - q.1 ::ₘ Multiset.replicate k.1 q.1) = s.1 := by
    rw [hsubadd, hdiv]
    simpa [Multiset.replicate_succ] using hcancel
  have hs : out.1 = s := by
    apply Subtype.ext
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      hsubadd, hdiv, hidx] using hsval
  have hqval : out.2.1.1 = q.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower, hsubadd, hdiv]
  have hkval : out.2.2.1 = k.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower, hsubadd, hdiv]
  have hsvalFD : out.1.1 = s.1 := congrArg Subtype.val hs
  have hqPred :
      ∀ a : Polynomial (ZMod p),
        a ∈ out.1.1.toFinset ↔ a ∈ s.1.toFinset := by
    intro a
    rw [hsvalFD]
  have hQ : out.2.1 ≍ q := by
    exact (Subtype.heq_iff_coe_eq hqPred).2 hqval
  have hcount :
      out.1.1.count out.2.1.1 = s.1.count q.1 := by
    rw [hqval, hsvalFD]
  have hkPred :
      ∀ i : ℕ,
        i < out.1.1.count out.2.1.1 ↔
          i < s.1.count q.1 := by
    intro i
    rw [hcount]
  have hK : out.2.2 ≍ k := by
    exact (Fin.heq_ext_iff hcount).2 hkval
  have hsnd : out.2 ≍
      (⟨q, k⟩ :
        Σ q' : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q'.1)) :=
    @nested_sigma_heq
      (FactorData p n)
      (fun ss => {a : Polynomial (ZMod p) // a ∈ ss.1.toFinset})
      (fun ss qq => Fin (ss.1.count qq.1))
      out.1 s hs
      out.2.1 q hQ
      out.2.2 k hK
  exact Sigma.ext hs hsnd

/-- Reindex prime-power contributions as factor multisets with a marked occurrence. -/
noncomputable def primePowerPointedEquiv
    (p n : ℕ) [Fact p.Prime] :
    PrimePowerDecomp p n ≃ PointedFactorData p n where
  toFun := primePowerToPointed p n
  invFun := pointedToPrimePower p n
  left_inv := pointed_primePower_left p n
  right_inv := primePower_pointed_left p n


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.NewtonSum =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Newton sums for the recurrence

Newton identities connecting polynomial coefficients and power sums. The algebra is
standard; its indexing here serves the Carlitz (1969) construction.
-/


namespace KloostermanWeil.Carlitz

open Polynomial
open KloostermanWeil.Dickson

/-- The degree-weighted character contribution of an irreducible prime power. -/
noncomputable def primePowerWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PrimePowerDecomp p n) : ℂ :=
  let j := z.1
  let P := z.2.1
  let u := z.2.2
  (P.1.natDegree : ℂ) *
    etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
      factorWeight p t u

/-- The factor weight multiplied by the degree of the marked irreducible. -/
noncomputable def pointedWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PointedFactorData p n) : ℂ :=
  (z.2.1.1.natDegree : ℂ) * factorWeight p t z.1

theorem pointedWeight_primePowerToPointed
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PrimePowerDecomp p n) :
    pointedWeight p n t (primePowerToPointed p n z) =
      primePowerWeight p n t z := by
  rcases z with ⟨j, P, u⟩
  unfold pointedWeight primePowerWeight
  simp [primePowerToPointed, factorWeight,
    Multiset.map_add, Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_replicate,
    mul_assoc]


open Polynomial
open KloostermanWeil.Dickson

theorem sum_count_natDegree
    {p : ℕ} (s : Multiset (Polynomial (ZMod p))) :
    ∑ q ∈ s.toFinset, s.count q * q.natDegree =
      (s.map Polynomial.natDegree).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      by_cases ha : a ∈ s
      · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
          ext q
          simp [ha]
        rw [hfin]
        calc
          ∑ q ∈ s.toFinset, (a ::ₘ s).count q * q.natDegree =
              ∑ q ∈ s.toFinset,
                (s.count q + if q = a then 1 else 0) * q.natDegree := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  rw [Multiset.count_cons]
          _ = (∑ q ∈ s.toFinset, s.count q * q.natDegree) +
                a.natDegree := by
                  simp only [add_mul]
                  rw [Finset.sum_add_distrib]
                  have hamem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
                  simp [hamem]
          _ = (s.map Polynomial.natDegree).sum + a.natDegree := by
                  rw [ih]
          _ = ((a ::ₘ s).map Polynomial.natDegree).sum := by
                  simp [add_comm]
      · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by
          ext q
          simp
        rw [hfin, Finset.sum_insert]
        · have hsum :
              ∑ x ∈ s.toFinset, (a ::ₘ s).count x * x.natDegree =
                ∑ x ∈ s.toFinset, s.count x * x.natDegree := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxa : x ≠ a := by
              intro h
              subst x
              exact ha (Multiset.mem_toFinset.mp hx)
            simp [hxa]
          rw [hsum, ih]
          simp [ha, add_comm]
        · simpa using ha

theorem pointedFiber_sum
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (s : FactorData p n) :
    (∑ z :
        (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q.1)),
      (z.1.1.natDegree : ℂ) * factorWeight p t s) =
      (n : ℂ) * factorWeight p t s := by
  classical
  have hsplit :
      (∑ z :
          (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
            Fin (s.1.count q.1)),
        (z.1.1.natDegree : ℂ) * factorWeight p t s) =
        ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          ∑ _k : Fin (s.1.count q.1),
            (q.1.natDegree : ℂ) * factorWeight p t s := by
    simpa using
      (Fintype.sum_sigma'
        (fun (q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset})
          (_k : Fin (s.1.count q.1)) =>
            (q.1.natDegree : ℂ) * factorWeight p t s))
  have hqsum :
      (∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        (s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) = (n : ℂ) := by
    let S := s.1.toFinset
    let f : Polynomial (ZMod p) → ℂ :=
      fun q => (s.1.count q : ℂ) * (q.natDegree : ℂ)
    change (∑ q : S, f q.1) = (n : ℂ)
    rw [show (Finset.univ : Finset S) = S.attach from Finset.univ_eq_attach S]
    rw [Finset.sum_attach]
    dsimp [S, f]
    have hdeg := sum_count_natDegree s.1
    rw [s.2.2] at hdeg
    exact_mod_cast hdeg
  calc
    (∑ z :
        (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q.1)),
      (z.1.1.natDegree : ℂ) * factorWeight p t s) =
      ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        ∑ _k : Fin (s.1.count q.1),
          (q.1.natDegree : ℂ) * factorWeight p t s := hsplit
    _ =
      ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        ((s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) *
          factorWeight p t s := by
            apply Fintype.sum_congr
            intro q
            simp [nsmul_eq_mul]
            ring
    _ = (∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          (s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) *
        factorWeight p t s := by
          rw [Finset.sum_mul]
    _ = (n : ℂ) * factorWeight p t s := by rw [hqsum]


open Polynomial
open KloostermanWeil.Dickson

theorem sum_primePowerWeight_eq_sum_pointedWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
      ∑ z : PointedFactorData p n, pointedWeight p n t z := by
  classical
  exact Fintype.sum_equiv
    (primePowerPointedEquiv p n)
    (primePowerWeight p n t)
    (pointedWeight p n t)
    (fun z => (pointedWeight_primePowerToPointed p n t z).symm)

theorem sum_pointedWeight_eq_n_mul_A
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PointedFactorData p n, pointedWeight p n t z) =
      (n : ℂ) * A p t n := by
  classical
  have hsplit :
      (∑ z : PointedFactorData p n, pointedWeight p n t z) =
        ∑ s : FactorData p n,
          ∑ z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1)),
            (z.1.1.natDegree : ℂ) * factorWeight p t s := by
    simpa [pointedWeight] using
      (Fintype.sum_sigma'
        (fun (s : FactorData p n)
          (z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1))) =>
            (z.1.1.natDegree : ℂ) * factorWeight p t s))
  calc
    (∑ z : PointedFactorData p n, pointedWeight p n t z) =
        ∑ s : FactorData p n,
          ∑ z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1)),
            (z.1.1.natDegree : ℂ) * factorWeight p t s := hsplit
    _ = ∑ s : FactorData p n,
          (n : ℂ) * factorWeight p t s := by
          apply Fintype.sum_congr
          intro s
          exact pointedFiber_sum p n t s
    _ = (n : ℂ) *
          (∑ s : FactorData p n, factorWeight p t s) := by
          rw [Finset.mul_sum]
    _ = (n : ℂ) * A p t n := by
          rw [A_eq_factorData_sum]

theorem sum_primePowerWeight_eq_ghost_convolution
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
      ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  classical
  have hsplit :
      (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
        ∑ j : Fin n,
          ∑ pu :
            RelevantIrred p (j.1 + 1) ×
              FactorData p (n - (j.1 + 1)),
            primePowerWeight p n t ⟨j, pu⟩ := by
    simpa using
      (Fintype.sum_sigma'
        (fun (j : Fin n)
          (pu :
            RelevantIrred p (j.1 + 1) ×
              FactorData p (n - (j.1 + 1))) =>
            primePowerWeight p n t ⟨j, pu⟩))
  rw [hsplit]
  apply Fintype.sum_congr
  intro j
  rw [Fintype.sum_prod_type]
  change
    (∑ P : RelevantIrred p (j.1 + 1),
      ∑ u : FactorData p (n - (j.1 + 1)),
        (P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
            factorWeight p t u) =
      irredGhost p (j.1 + 1) t *
        A p t (n - (j.1 + 1))
  calc
    (∑ P : RelevantIrred p (j.1 + 1),
      ∑ u : FactorData p (n - (j.1 + 1)),
        (P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
            factorWeight p t u) =
      ∑ P : RelevantIrred p (j.1 + 1),
        ((P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree)) *
          (∑ u : FactorData p (n - (j.1 + 1)),
            factorWeight p t u) := by
              apply Fintype.sum_congr
              intro P
              rw [Finset.mul_sum]
    _ = (∑ P : RelevantIrred p (j.1 + 1),
          (P.1.natDegree : ℂ) *
            etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree)) *
        (∑ u : FactorData p (n - (j.1 + 1)),
          factorWeight p t u) := by
            rw [Finset.sum_mul]
    _ = irredGhost p (j.1 + 1) t *
        A p t (n - (j.1 + 1)) := by
          rw [A_eq_factorData_sum]
          rfl


open Polynomial
open KloostermanWeil.Dickson

theorem newton_irredGhost
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (n : ℂ) * A p t n =
      ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  calc
    (n : ℂ) * A p t n =
        ∑ z : PointedFactorData p n, pointedWeight p n t z :=
      (sum_pointedWeight_eq_n_mul_A p n t).symm
    _ = ∑ z : PrimePowerDecomp p n, primePowerWeight p n t z :=
      (sum_primePowerWeight_eq_sum_pointedWeight p n t).symm
    _ = ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) :=
      sum_primePowerWeight_eq_ghost_convolution p n t

theorem newton_Kext
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (n : ℂ) * A p t n =
      ∑ j : Fin n,
        Kext p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  rw [newton_irredGhost p n t]
  apply Fintype.sum_congr
  intro j
  rw [Kext_eq_irredGhost]


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.GeneratingIdentity =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Extension-field generating identity

Derives the generating-series identity from the formal algebra and Newton sums,
following Carlitz (1969). The exact sign and trace normalization has not yet been
compared equation by equation with the original article.
-/


namespace KloostermanWeil.Carlitz

open PowerSeries
open KloostermanWeil.Dickson

/-- Total sequence wrapper: Carlitz sums live only in positive extension degree. -/
noncomputable def Kseq
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℕ → ℂ
  | 0 => 0
  | n + 1 =>
      letI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      Kext p (n + 1) t

@[simp] theorem Kseq_zero
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 0 = 0 := rfl

@[simp] theorem Kseq_succ
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) :
    Kseq p t (n + 1) = Kext p (n + 1) t := by
  rfl

/-- The formal generating series of the weighted monic-polynomial sums `A`. -/
noncomputable def LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => A p t n

@[simp] theorem coeff_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) :
    coeff n (LSeriesA p t) = A p t n := by
  simp [LSeriesA]

@[simp] theorem constantCoeff_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    constantCoeff (LSeriesA p t) = 1 := by
  change A p t 0 = 1
  exact A_zero_eq_one p t

theorem Kseq_one_eq_baseKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 1 = baseKloosterman p t := by
  rw [Kseq_succ]
  rw [Kext_one_eq_kloostermanSumPrime]
  simp [baseKloosterman, KloostermanWeil.kloostermanSumPrime]

theorem coeff_two_quadraticL_aux (K1 q : ℂ) :
    coeff 2 (quadraticL K1 q) = q := by
  have h := coeff_mul_quadraticL 1 K1 q 0
  simpa [coeff_one] using h

theorem LSeriesA_eq_quadratic
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    LSeriesA p t =
      quadraticL (Kseq p t 1) (p : ℂ) := by
  ext n
  rcases n with _ | _ | n
  · simp [LSeriesA, quadraticL, A_zero_eq_one]
  · rw [coeff_LSeriesA, A_one_eq_K]
    simp only [quadraticL, map_add, coeff_one, coeff_C_mul,
      coeff_X, coeff_X_pow]
    simpa using (Kseq_one_eq_baseKloosterman p t).symm
  · rcases n with _ | n
    · show coeff 2 (LSeriesA p t) = coeff 2 (quadraticL (Kseq p t 1) (p : ℂ))
      rw [coeff_LSeriesA, A_two_eq_card p ht, coeff_two_quadraticL_aux]
    · have hn3 : 3 ≤ n + 3 := by omega
      rw [show n + 1 + 1 + 1 = n + 3 by omega]
      rw [coeff_LSeriesA, A_eq_zero_of_three_le p (n + 3) hn3 t]
      rw [coeff_quadraticL_of_three_le _ _ hn3]

theorem derivative_KSeries_mul_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    d⁄dX ℂ (KSeries (Kseq p t)) * LSeriesA p t =
      d⁄dX ℂ (LSeriesA p t) := by
  ext n
  rw [coeff_mul]
  calc
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff ij.1 (d⁄dX ℂ (KSeries (Kseq p t))) *
        coeff ij.2 (LSeriesA p t)) =
      ∑ k ∈ Finset.range n.succ,
        coeff k (d⁄dX ℂ (KSeries (Kseq p t))) *
          coeff (n - k) (LSeriesA p t) := by
            exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j =>
                coeff i (d⁄dX ℂ (KSeries (Kseq p t))) *
                  coeff j (LSeriesA p t)) n
    _ = coeff n (d⁄dX ℂ (LSeriesA p t)) := by
      simp only [coeff_derivative_KSeries, coeff_LSeriesA]
      rw [coeff_derivative, coeff_LSeriesA]
      have hnewton := newton_Kext p (n + 1) t
      rw [← Fin.sum_univ_eq_sum_range]
      simpa [Kseq_succ, Nat.succ_eq_add_one, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm, mul_comm] using hnewton.symm

theorem generating_identity_with_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    KSeries (Kseq p t) = logOf (LSeriesA p t) := by
  have hK :=
    derivative_KSeries_mul_LSeriesA p t
  have hlog :
      d⁄dX ℂ (logOf (LSeriesA p t)) * LSeriesA p t =
        d⁄dX ℂ (LSeriesA p t) :=
    derivative_logOf_mul_self (constantCoeff_LSeriesA p t)
  have hunit : IsUnit (LSeriesA p t) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  have hder :
      d⁄dX ℂ (KSeries (Kseq p t)) =
        d⁄dX ℂ (logOf (LSeriesA p t)) :=
    hunit.mul_right_cancel (hK.trans hlog.symm)
  ext n
  rcases n with _ | n
  · simp [KSeries, constantCoeff_logOf (constantCoeff_LSeriesA p t)]
  · have hc := congrArg (coeff n) hder
    rw [coeff_derivative, coeff_derivative] at hc
    have hn0 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hn : (n : ℂ) + 1 ≠ 0 := by
      simpa using hn0
    exact mul_right_cancel₀ hn hc

/-- Carlitz generating-series identity in the exact prime-modulus Kloosterman
normalization. -/
theorem carlitz_generating_identity
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    KSeries (Kseq p t) =
      logOf (quadraticL (Kseq p t 1) (p : ℂ)) := by
  rw [generating_identity_with_LSeriesA p t,
    LSeriesA_eq_quadratic p ht]


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.RecurrencePackage =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# The Carlitz spectral recurrence

Derives the quadratic recurrence and its first terms. See Carlitz (1969) and the
two-root formulation in Harcos (2015), introduction (2).
-/


namespace KloostermanWeil.Carlitz

open PowerSeries
open KloostermanWeil.Dickson

/-- Normalization of the degree-one Carlitz sum. -/
theorem carlitzK1_eq_primeKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 1 = KloostermanWeil.kloostermanSumPrime p t 1 := by
  rw [Kseq_succ, Kext_one_eq_kloostermanSumPrime]

/-- Carlitz three-term recurrence in prime-modulus normalization. -/
theorem carlitz_recurrence
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∀ n : ℕ, 1 ≤ n →
      Kseq p t (n + 2) +
        Kseq p t 1 * Kseq p t (n + 1) +
        (p : ℂ) * Kseq p t n = 0 := by
  exact recurrence_of_generating_identity
    (Kseq p t) (p : ℂ) (carlitz_generating_identity p ht)

/-- Spectral-root representation of the Carlitz recurrence. -/
theorem carlitz_spectral_roots
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∃ α β : ℂ,
      α + β = -Kseq p t 1 ∧
      α * β = (p : ℂ) ∧
      ∀ n : ℕ, 1 ≤ n →
        Kseq p t n = -(α ^ n + β ^ n) := by
  exact exists_spectral_roots_of_generating_identity
    (Kseq p t) (p : ℂ) (carlitz_generating_identity p ht)


/-- Recurrence expressed in strictly positive extension degrees. -/
theorem carlitz_recurrence_Kext
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) (r : ℕ) :
    Kext p (r + 3) t +
      Kext p 1 t * Kext p (r + 2) t +
      (p : ℂ) * Kext p (r + 1) t = 0 := by
  have h := carlitz_recurrence p ht (r + 1) (by omega)
  simpa [Kseq_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Spectral-root representation in positive extension degrees. -/
theorem carlitz_spectral_roots_Kext
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∃ α β : ℂ,
      α + β = -Kext p 1 t ∧
      α * β = (p : ℂ) ∧
      ∀ r : ℕ,
        Kext p (r + 1) t = -(α ^ (r + 1) + β ^ (r + 1)) := by
  obtain ⟨α, β, hsum, hprod, hpow⟩ :=
    carlitz_spectral_roots p ht
  refine ⟨α, β, ?_, hprod, ?_⟩
  · simpa [Kseq_succ] using hsum
  · intro r
    simpa [Kseq_succ] using hpow (r + 1) (by omega)


end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Stepanov.CarlitzRoots =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Carlitz spectral roots

Connects the two spectral roots of the Carlitz recurrence to the formulation in Harcos
(2015), equation (2).
-/


namespace KloostermanWeil.Stepanov

open KloostermanWeil.Carlitz

/-- A chosen first spectral root for nonzero `t`, extended by zero at `t = 0`. -/
noncomputable def carlitzAlpha
    (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℂ :=
  if ht : t = 0 then 0
  else Classical.choose (carlitz_spectral_roots_Kext p ht)

/-- The matching second spectral root, extended by zero at `t = 0`. -/
noncomputable def carlitzBeta
    (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℂ :=
  if ht : t = 0 then 0
  else Classical.choose (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))

theorem carlitzAlpha_add_beta
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) :
    carlitzAlpha p t + carlitzBeta p t = -Kext p 1 t := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).1

theorem carlitzAlpha_mul_beta
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) :
    carlitzAlpha p t * carlitzBeta p t = (p : ℂ) := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).2.1

theorem Kext_eq_neg_root_power_sum
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0)
    (r : ℕ) :
    Kext p (r + 1) t =
      -(carlitzAlpha p t ^ (r + 1) +
        carlitzBeta p t ^ (r + 1)) := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).2.2 r


theorem Kext_eq_neg_root_power_sum_pos
    (p n : ℕ) [Fact p.Prime] {t : ZMod p}
    (ht : t ≠ 0) (hn : n ≠ 0) :
    letI : NeZero n := ⟨hn⟩
    KloostermanWeil.Carlitz.Kext p n t =
      -(carlitzAlpha p t ^ n + carlitzBeta p t ^ n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simpa [Nat.succ_eq_add_one] using
    Kext_eq_neg_root_power_sum p ht r


end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.FiniteSum =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Finite spectral aggregates

Defines the finite sums linking spectral power sums and curve-point data. Reference:
Harcos (2015), equation (3).
-/


namespace KloostermanWeil.Stepanov

open scoped BigOperators
open KloostermanWeil.Carlitz

/-- Finite aggregate appearing in the Stepanov point-count argument.
For the specialized curve, this is identified with
`#C_n - p^n` exactly, with no asymptotic notation. -/
noncomputable def errorAggregate
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) : ℂ := by
  classical
  exact -1 +
    ∑ m : {m : ZMod p // m ≠ 0},
      Kseq p (m.1 ^ 2 * c) n


end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.ArtinSchreier =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Trace fibers for the Kloosterman curve

Proves that the map `x ↦ x^p-x` has the prime field as kernel and the trace-zero
hyperplane as image. Each trace-zero fiber has exactly `p` points. Compare Harcos
(2015), equation (3).
-/


open scoped BigOperators

namespace KloostermanWeil.Stepanov

/-- The linear map `x ↦ x^p - x` on the degree-`n` finite field. -/
noncomputable def artinSchreierLinear (p n : ℕ) [Fact p.Prime] :
    GaloisField p n →ₗ[ZMod p] GaloisField p n :=
  (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p n)).toLinearMap -
    LinearMap.id

theorem artinSchreierLinear_apply (p n : ℕ) [Fact p.Prime]
    (x : GaloisField p n) : artinSchreierLinear p n x = x ^ p - x := by
  simp [artinSchreierLinear]

theorem artin_trace_zero (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (x : GaloisField p n) :
    Algebra.trace (ZMod p) (GaloisField p n) (x ^ p - x) = 0 := by
  apply (FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n))
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow]
  rw [GaloisField.finrank p hn, Nat.card_zmod]
  have hterm (i : ℕ) :
      (x ^ p - x) ^ (p ^ i) =
        x ^ (p ^ (i + 1)) - x ^ (p ^ i) := by
    change iterateFrobenius (GaloisField p n) p i (x ^ p - x) = _
    rw [map_sub]
    simp only [iterateFrobenius_def]
    congr 1
    rw [← pow_mul]
    congr 1
    simp [pow_succ, mul_comm]
  have hxp : x ^ p ^ n = x := by
    have := Fintype.ofFinite (GaloisField p n)
    have hc : Fintype.card (GaloisField p n) = p ^ n := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p n hn
    rw [← hc]
    exact FiniteField.pow_card x
  simp_rw [hterm]
  calc
    (∑ i ∈ Finset.range n,
        (x ^ (p ^ (i + 1)) - x ^ (p ^ i))) =
        x ^ (p ^ n) - x ^ (p ^ 0) :=
      Finset.sum_range_sub (fun i => x ^ (p ^ i)) n
    _ = 0 := by rw [hxp]; simp

/-- The inclusion of the prime field into the kernel of `x ↦ x^p - x`. -/
noncomputable def artinKernelMap (p n : ℕ) [Fact p.Prime] :
    ZMod p →ₗ[ZMod p] (artinSchreierLinear p n).ker :=
  LinearMap.codRestrict (artinSchreierLinear p n).ker
    (Algebra.linearMap (ZMod p) (GaloisField p n)) (by
      intro r
      rw [LinearMap.mem_ker, artinSchreierLinear_apply,
        show (Algebra.linearMap (ZMod p) (GaloisField p n)) r =
          algebraMap (ZMod p) (GaloisField p n) r from rfl,
        ← (algebraMap (ZMod p) (GaloisField p n)).map_pow]
      simp)

theorem artinKernelMap_bijective (p n : ℕ) [Fact p.Prime] :
    Function.Bijective (artinKernelMap p n) := by
  constructor
  · intro a b hab
    apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
    exact congrArg Subtype.val hab
  · intro x
    have hxpow : (x : GaloisField p n) ^ p = x := by
      have hx := x.property
      rw [LinearMap.mem_ker, artinSchreierLinear_apply, sub_eq_zero] at hx
      exact hx
    have hxbot : (x : GaloisField p n) ∈ (⊥ : Subfield (GaloisField p n)) :=
      (Subfield.mem_bot_iff_pow_eq_self (GaloisField p n) p).mpr hxpow
    obtain ⟨z, hz⟩ := (mem_bot_iff_intCast p (GaloisField p n)).mp hxbot
    refine ⟨(z : ZMod p), ?_⟩
    apply Subtype.ext
    change algebraMap (ZMod p) (GaloisField p n) (z : ZMod p) = x
    simpa using hz

/-- The prime field is linearly equivalent to the Artin–Schreier kernel. -/
noncomputable def artinKernelEquiv (p n : ℕ) [Fact p.Prime] :
    ZMod p ≃ₗ[ZMod p] (artinSchreierLinear p n).ker :=
  LinearEquiv.ofBijective (artinKernelMap p n)
    (artinKernelMap_bijective p n)

theorem finrank_artin_ker (p n : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (artinSchreierLinear p n).ker = 1 := by
  rw [← (artinKernelEquiv p n).finrank_eq]
  exact Module.finrank_self (ZMod p)

theorem artin_range_eq_trace_ker (p n : ℕ) [Fact p.Prime]
    (hn : n ≠ 0) :
    (artinSchreierLinear p n).range =
      (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
  have hle : (artinSchreierLinear p n).range ≤
      (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, artinSchreierLinear_apply]
    exact artin_trace_zero p n hn x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hart := LinearMap.finrank_range_add_finrank_ker
    (artinSchreierLinear p n)
  rw [finrank_artin_ker, GaloisField.finrank p hn] at hart
  have htrange : (Algebra.trace (ZMod p) (GaloisField p n)).range = ⊤ :=
    LinearMap.range_eq_top.mpr
      (Algebra.trace_surjective (ZMod p) (GaloisField p n))
  have htr := LinearMap.finrank_range_add_finrank_ker
    (Algebra.trace (ZMod p) (GaloisField p n))
  rw [htrange, finrank_top, Module.finrank_self,
    GaloisField.finrank p hn] at htr
  omega

/-- The fiber of the Artin–Schreier linear map over `b`. -/
abbrev ArtinSchreierFiber (p n : ℕ) [Fact p.Prime]
    (b : GaloisField p n) :=
  {x : GaloisField p n // artinSchreierLinear p n x = b}

/-- Translation by a chosen preimage identifies a fiber with the kernel. -/
noncomputable def artinFiberEquivKernel (p n : ℕ) [Fact p.Prime]
    (b x₀ : GaloisField p n) (hx₀ : artinSchreierLinear p n x₀ = b) :
    (artinSchreierLinear p n).ker ≃ ArtinSchreierFiber p n b where
  toFun k := ⟨x₀ + k, by
    rw [map_add, hx₀, k.property, add_zero]⟩
  invFun y := ⟨y - x₀, by
    rw [LinearMap.mem_ker, map_sub, y.property, hx₀, sub_self]⟩
  left_inv k := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp

theorem card_artinSchreierFiber_of_trace_eq_zero
    (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (b : GaloisField p n)
    (hb : Algebra.trace (ZMod p) (GaloisField p n) b = 0) :
    Nat.card (ArtinSchreierFiber p n b) = p := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  rw [Nat.card_eq_fintype_card]
  have hmem : b ∈ (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
    exact (LinearMap.mem_ker).mpr hb
  rw [← artin_range_eq_trace_ker p n hn] at hmem
  obtain ⟨x₀, hx₀⟩ := hmem
  calc
    Fintype.card (ArtinSchreierFiber p n b) =
      Fintype.card (artinSchreierLinear p n).ker :=
      Fintype.card_congr (artinFiberEquivKernel p n b x₀ hx₀).symm
    _ = Fintype.card (ZMod p) :=
      Fintype.card_congr (artinKernelEquiv p n).toEquiv.symm
    _ = p := ZMod.card p

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.CurveCount =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Counting points on a hyperelliptic curve

Relates points on `y² = f(x)` to quadratic-character sums and square/nonsquare fibers.
Compare Harcos (2015), equations (11)–(12), and Stepanov (1972).
-/


open scoped BigOperators

namespace KloostermanWeil.Stepanov

open Polynomial

/-- The finite set of affine points on `y² = f(x)`. -/
noncomputable def hyperellipticAffinePointFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) : Finset (F × F) := by
  classical
  exact Finset.univ.filter fun z => z.2 ^ 2 = f.eval z.1

open Classical in
/-- Fiber decomposition of the affine point count. -/
theorem hyperellipticAffinePointFinset_card_fiber {F : Type*}
    [Field F] [Fintype F] (f : F[X]) :
    (hyperellipticAffinePointFinset f).card =
      ∑ x : F, (Finset.univ.filter fun y : F => y ^ 2 = f.eval x).card := by
  classical
  simp only [hyperellipticAffinePointFinset, Finset.card_filter,
    Fintype.sum_prod_type]

open Classical in
/-- The affine point count is `q + ∑ χ(f(x))`. -/
theorem hyperellipticAffinePoints_card {F : Type*}
    [Field F] [Fintype F] (hF : ringChar F ≠ 2) (f : F[X]) :
    ((hyperellipticAffinePointFinset f).card : ℤ) =
      (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (f.eval x) := by
  classical
  rw [hyperellipticAffinePointFinset_card_fiber]
  push_cast
  have hsqrt (x : F) :
      ((Finset.univ.filter fun y : F => y ^ 2 = f.eval x).card : ℤ) =
        quadraticChar F (f.eval x) + 1 := by
    simpa only [Set.toFinset_ofPred] using
      quadraticChar_card_sqrts hF (f.eval x)
  simp_rw [hsqrt]
  simp [Finset.sum_add_distrib, add_comm]

/-- Inputs on which the quadratic character has the specified integer value. -/
noncomputable def quadraticValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : ℤ) : Finset F := by
  classical
  exact Finset.univ.filter fun x => quadraticChar F (f.eval x) = a

open Classical in
/-- A quadratic-character sum is the number of square inputs minus the number
of nonsquare inputs. -/
theorem sum_quadraticChar_eq_card_one_sub_card_neg_one
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    ∑ x : F, quadraticChar F (f.eval x) =
      (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
  classical
  calc
    ∑ x : F, quadraticChar F (f.eval x) =
        ∑ x : F, (
          (if quadraticChar F (f.eval x) = 1 then (1 : ℤ) else 0) -
            (if quadraticChar F (f.eval x) = -1 then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro x _hx
      rcases quadraticChar_isQuadratic F (f.eval x) with hzero | hsquare
      · simp [hzero]
      · rcases hsquare with hone | hneg
        · simp [hone]
        · simp [hneg]
    _ = (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
      have hind (a : ℤ) :
          (∑ x : F, if quadraticChar F (f.eval x) = a then (1 : ℤ) else 0) =
            ((quadraticValueFinset f a).card : ℤ) := by
        simpa only [quadraticValueFinset] using
          (Finset.sum_boole (R := ℤ)
            (fun x : F => quadraticChar F (f.eval x) = a) Finset.univ)
      rw [Finset.sum_sub_distrib, hind 1, hind (-1)]

/-- Exact square-versus-nonsquare form of the affine point-count defect,
equation (12) in the Stepanov proof. -/
theorem hyperellipticAffinePoint_defect_eq
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (f : F[X]) :
    ((hyperellipticAffinePointFinset f).card : ℤ) - Fintype.card F =
      (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
  rw [hyperellipticAffinePoints_card hF f,
    sum_quadraticChar_eq_card_one_sub_card_neg_one f]
  ring

/-- Euler's criterion in the exact exponent convention used by the
Stepanov auxiliary polynomial. -/
theorem quadraticChar_eq_one_iff_pow_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (z : F) :
    quadraticChar F z = 1 ↔
      z ^ ((Fintype.card F - 1) / 2) = 1 := by
  have hqhalf : Fintype.card F / 2 =
      (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hqodd
    omega
  rw [← hqhalf]
  by_cases hz : z = 0
  · subst z
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have he : Fintype.card F / 2 ≠ 0 :=
      (Nat.div_pos hcard (by omega)).ne'
    simp [zero_pow he]
  · rw [quadraticChar_eq_pow_of_char_ne_two hF hz]
    by_cases hp : z ^ (Fintype.card F / 2) = 1
    · simp [hp]
    · simp [hp]

/-- The nonsquare half of Euler's criterion in the Stepanov exponent
convention. -/
theorem quadraticChar_eq_neg_one_iff_pow_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (z : F) :
    quadraticChar F z = -1 ↔
      z ^ ((Fintype.card F - 1) / 2) = -1 := by
  have hqhalf : Fintype.card F / 2 =
      (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hqodd
    omega
  rw [← hqhalf]
  by_cases hz : z = 0
  · subst z
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have he : Fintype.card F / 2 ≠ 0 :=
      (Nat.div_pos hcard (by omega)).ne'
    simp [zero_pow he]
  · rw [quadraticChar_eq_pow_of_char_ne_two hF hz]
    have hone : (1 : F) ≠ -1 :=
      (Ring.neg_one_ne_one_of_char_ne_two hF).symm
    by_cases hp : z ^ (Fintype.card F / 2) = 1
    · simp [hp, hone]
    · have hn := Or.resolve_left (FiniteField.pow_dichotomy hF hz) hp
      simp [hn, Ring.neg_one_ne_one_of_char_ne_two hF]

/-- The union of the zero-character fiber and one prescribed character
fiber, denoted `N₀ + Nₐ` in the source. -/
noncomputable def quadraticZeroOrValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : ℤ) : Finset F := by
  classical
  exact Finset.univ.filter fun x =>
    quadraticChar F (f.eval x) = 0 ∨ quadraticChar F (f.eval x) = a

/-- The same source fiber in the power-value convention consumed by the
Stepanov auxiliary polynomial. -/
noncomputable def stepanovValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : F) : Finset F := by
  classical
  exact Finset.univ.filter fun x =>
    f.eval x = 0 ∨ (f.eval x) ^ ((Fintype.card F - 1) / 2) = a

/-- The exact disjoint-cardinality decomposition `#(N₀ ∪ Nₐ)=N₀+Nₐ`. -/
theorem quadraticZeroOrValueFinset_card
    {F : Type*} [Field F] [Fintype F]
    (f : F[X]) {a : ℤ} (ha : a ≠ 0) :
    (quadraticZeroOrValueFinset f a).card =
      (quadraticValueFinset f 0).card +
        (quadraticValueFinset f a).card := by
  classical
  have hunion : quadraticZeroOrValueFinset f a =
      quadraticValueFinset f 0 ∪ quadraticValueFinset f a := by
    ext x
    simp only [quadraticZeroOrValueFinset, quadraticValueFinset,
      Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  rw [hunion, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  · intro x hx0 hxa
    simp only [quadraticValueFinset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx0 hxa
    exact ha (hxa.symm.trans hx0)

/-- Euler's criterion identifies the source `N₀+N₁` fiber with the
power-value set used in equation (14). -/
theorem quadraticZeroOrOne_eq_stepanovValueFinset
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (f : F[X]) :
    quadraticZeroOrValueFinset f 1 = stepanovValueFinset f 1 := by
  classical
  ext x
  simp only [quadraticZeroOrValueFinset, stepanovValueFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [quadraticChar_eq_zero_iff]
  exact or_congr Iff.rfl (quadraticChar_eq_one_iff_pow_half hF hqodd _)

/-- The analogous Euler-criterion bridge for the `N₀+N₋₁` fiber. -/
theorem quadraticZeroOrNegOne_eq_stepanovValueFinset
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (f : F[X]) :
    quadraticZeroOrValueFinset f (-1) = stepanovValueFinset f (-1) := by
  classical
  ext x
  simp only [quadraticZeroOrValueFinset, stepanovValueFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [quadraticChar_eq_zero_iff]
  exact or_congr Iff.rfl
    (quadraticChar_eq_neg_one_iff_pow_half hF hqodd _)

/-- The three quadratic-character fibers partition the finite field. -/
theorem quadraticValueFinset_card_partition
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    (quadraticValueFinset f 0).card +
      (quadraticValueFinset f 1).card +
        (quadraticValueFinset f (-1)).card = Fintype.card F := by
  classical
  let S0 := quadraticValueFinset f 0
  let S1 := quadraticValueFinset f 1
  let Sm := quadraticValueFinset f (-1)
  have h01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S0, S1, quadraticValueFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx0 hx1
    omega
  have h01m : Disjoint (S0 ∪ S1) Sm := by
    rw [Finset.disjoint_left]
    intro x hx01 hxm
    simp only [Finset.mem_union] at hx01
    simp only [S0, S1, Sm, quadraticValueFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx01 hxm
    rcases hx01 with hx0 | hx1 <;> omega
  have hall : S0 ∪ S1 ∪ Sm = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases quadraticChar_isQuadratic F (f.eval x) with h0 | hpm
    · left
      left
      simpa [S0, quadraticValueFinset] using h0
    · rcases hpm with h1 | hm
      · left
        right
        simpa [S1, quadraticValueFinset] using h1
      · right
        simpa [Sm, quadraticValueFinset] using hm
  rw [← Finset.card_univ, ← hall, Finset.card_union_of_disjoint h01m,
    Finset.card_union_of_disjoint h01]

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.Algebra =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Hasse derivatives and multiplicities

Proves the Hasse-derivative root criterion, multiplicity bounds, and degree control
for auxiliary-polynomial derivatives. Reference: Harcos (2015), §4, equations
(14)–(15) and Lemmas 8–10; Stepanov (1972).
-/


open scoped BigOperators

namespace KloostermanWeil.Stepanov

open Polynomial

/-- A point has multiplicity at least `l` exactly when its first `l` Hasse
derivatives vanish.  This is Stepanov's Hasse-derivative criterion. -/
theorem hasseRootMultiplicityCriterion {F : Type*} [Field F]
    (h : F[X]) (x : F) (l : ℕ) :
    (X - C x) ^ l ∣ h ↔
      ∀ k < l, (hasseDeriv k h).eval x = 0 := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  constructor
  · intro hd k hk
    have := hd k hk
    simpa only [← taylor_apply, taylor_coeff] using this
  · intro hd k hk
    simpa only [← taylor_apply, taylor_coeff] using hd k hk

/-- If every point in `S` is a root of multiplicity at least `l` of a
nonzero polynomial, then `l * #S` is at most its degree.  This is the exact
counting step in Stepanov inequality (14). -/
theorem card_mul_le_natDegree_of_uniform_rootMultiplicity
    {F : Type*} [Field F] (h : F[X]) (hh : h ≠ 0)
    (S : Finset F) {l : ℕ} (hl : 0 < l)
    (hS : ∀ x ∈ S, (X - C x) ^ l ∣ h) :
    l * S.card ≤ h.natDegree := by
  classical
  have hmult : ∀ x ∈ S, l ≤ h.roots.count x := by
    intro x hx
    rw [count_roots]
    exact (le_rootMultiplicity_iff hh).2 (hS x hx)
  have hsubset : S ⊆ h.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset]
    rw [← Multiset.count_pos]
    exact hl.trans_le (hmult x hx)
  calc
    l * S.card = ∑ _x ∈ S, l := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, h.roots.count x := by
      exact Finset.sum_le_sum fun x hx => hmult x hx
    _ ≤ ∑ x ∈ h.roots.toFinset, h.roots.count x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by omega)
    _ = h.roots.card := Multiset.toFinset_sum_count_eq h.roots
    _ ≤ h.natDegree := card_roots' h

/-- The `k`th Hasse derivative of `g * f^n` retains at least `n-k`
factors of `f`.  This is the divisibility part of Stepanov's Lemma 10. -/
theorem pow_sub_dvd_hasseDeriv_mul_pow {F : Type*} [Field F]
    (f g : F[X]) {n k : ℕ} (hk : k ≤ n) :
    f ^ (n - k) ∣ hasseDeriv k (g * f ^ n) := by
  induction n generalizing k g with
  | zero =>
      have hk0 : k = 0 := by omega
      subst k
      simp
  | succ n ih =>
      rw [show g * f ^ (n + 1) = (g * f ^ n) * f by ring]
      rw [hasseDeriv_mul]
      apply Finset.dvd_sum
      intro ij hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hi : ij.1 ≤ n
      · obtain ⟨u, hu⟩ := ih (g := g) hi
        rw [hu]
        by_cases hj : ij.2 = 0
        · simp only [hj, add_zero] at *
          simp only [hasseDeriv_zero']
          have hsub : n + 1 - ij.1 = (n - ij.1) + 1 := by omega
          rw [← hij]
          rw [hsub, pow_succ]
          refine ⟨u, ?_⟩
          ring
        · have hjpos : 0 < ij.2 := Nat.pos_of_ne_zero hj
          have hle : n + 1 - k ≤ n - ij.1 := by omega
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (pow_dvd_pow f hle) u)
            (hasseDeriv ij.2 f)
      · have hi' : ij.1 = n + 1 := by omega
        have hk' : k = n + 1 := by omega
        simp [hk']

/-- Cancellation-safe form of the degree conclusion in Stepanov's Lemma 10.
The displayed inequality is equivalent to
`deg u ≤ deg g + k * deg f - k`. -/
theorem hasseDeriv_mul_pow_factor_degree {F : Type*} [Field F]
    (f g : F[X]) (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {n k : ℕ} (hk : k ≤ n) :
    ∃ u : F[X],
      hasseDeriv k (g * f ^ n) = f ^ (n - k) * u ∧
        u.natDegree + k ≤ g.natDegree + k * f.natDegree := by
  by_cases hD : hasseDeriv k (g * f ^ n) = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [hD]
      simp
    simp only [natDegree_zero, zero_add]
    nlinarith
  · obtain ⟨u, hu⟩ := pow_sub_dvd_hasseDeriv_mul_pow f g hk
    have hu0 : u ≠ 0 := by
      intro hu0
      apply hD
      rw [hu, hu0, mul_zero]
    have hg0 : g ≠ 0 := by
      intro hg0
      apply hD
      simp [hg0]
    have hsource : k ≤ (g * f ^ n).natDegree := by
      by_contra hkn
      have hlt : (g * f ^ n).natDegree < k := Nat.lt_of_not_ge hkn
      exact hD (hasseDeriv_eq_zero_of_lt_natDegree _ _ hlt)
    have hdegree0 := natDegree_hasseDeriv_le (g * f ^ n) k
    have hdegree : (hasseDeriv k (g * f ^ n)).natDegree + k ≤
        (g * f ^ n).natDegree := by omega
    rw [hu, natDegree_mul (pow_ne_zero _ hf) hu0, natDegree_pow,
      natDegree_mul hg0 (pow_ne_zero _ hf), natDegree_pow] at hdegree
    have hn : n = (n - k) + k := by omega
    have hnmul : n * f.natDegree =
        (n - k) * f.natDegree + k * f.natDegree := by
      exact (congrArg (fun a : ℕ => a * f.natDegree) hn).trans
        (Nat.add_mul (n - k) k f.natDegree)
    rw [hnmul] at hdegree
    refine ⟨u, hu, ?_⟩
    omega

/-- Canonical quotient after removing the guaranteed factor `f^(n-k)` from
the Hasse derivative. -/
noncomputable def hassePowerQuotient {F : Type*} [Field F]
    (f : F[X]) {n k : ℕ} (hk : k ≤ n) (g : F[X]) : F[X] :=
  Classical.choose (pow_sub_dvd_hasseDeriv_mul_pow f g hk)

/-- Exact factorization defining `hassePowerQuotient`. -/
theorem hassePowerQuotient_spec {F : Type*} [Field F]
    (f : F[X]) {n k : ℕ} (hk : k ≤ n) (g : F[X]) :
    hasseDeriv k (g * f ^ n) =
      f ^ (n - k) * hassePowerQuotient f hk g :=
  Classical.choose_spec (pow_sub_dvd_hasseDeriv_mul_pow f g hk)

/-- For fixed `f`, `n`, and `k`, the quotient in Stepanov's Lemma 10 depends
linearly on `g`. -/
noncomputable def hassePowerQuotientLinearMap {F : Type*} [Field F]
    (f : F[X]) (hf : f ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    F[X] →ₗ[F] F[X] where
  toFun := hassePowerQuotient f hk
  map_add' g h := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk]
    rw [show (g + h) * f ^ n = g * f ^ n + h * f ^ n by ring]
    rw [map_add]
    rw [hassePowerQuotient_spec f hk,
      hassePowerQuotient_spec f hk]
    ring
  map_smul' c g := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk]
    rw [show (c • g) * f ^ n = c • (g * f ^ n) by
      simp [smul_eq_C_mul]
      ring]
    rw [map_smul]
    rw [hassePowerQuotient_spec f hk]
    simp only [smul_eq_C_mul]
    rw [RingHom.id_apply]
    ring

/-- Degree bound for the canonical quotient, in the cancellation-safe form
of Stepanov's inequality (16). -/
theorem hassePowerQuotient_natDegree {F : Type*} [Field F]
    (f g : F[X]) (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {n k : ℕ} (hk : k ≤ n) :
    (hassePowerQuotient f hk g).natDegree + k ≤
      g.natDegree + k * f.natDegree := by
  obtain ⟨u, hu, hdeg⟩ := hasseDeriv_mul_pow_factor_degree f g hf hfdeg hk
  have heq : hassePowerQuotient f hk g = u := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk, ← hu]
  simpa only [heq] using hdeg

/-- Lucas-theorem divisibility needed to show that the `k`th Hasse
derivative does not see an `X^(j*q)` block when `q` is a prime power and
`0 < k < q`. -/
theorem prime_dvd_choose_mul_prime_pow
    {p : ℕ} (hp : p.Prime) (n j k : ℕ)
    (hk0 : 0 < k) (hk : k < p ^ n) :
    p ∣ (j * p ^ n).choose k := by
  induction n generalizing j k with
  | zero => simp at hk; omega
  | succ n ih =>
      let : Fact p.Prime := ⟨hp⟩
      have hp0 : 0 < p := hp.pos
      have hmod := @Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (j * p ^ (n + 1)) k p inferInstance
      have hNmod : j * p ^ (n + 1) % p = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        rw [pow_succ]
        simpa [mul_assoc] using dvd_mul_left p (j * p ^ n)
      rw [hNmod] at hmod
      by_cases hkmod : k % p = 0
      · have hpk : p ∣ k := Nat.dvd_of_mod_eq_zero hkmod
        have hkdiv0 : 0 < k / p :=
          Nat.div_pos (Nat.le_of_dvd hk0 hpk) hp0
        have hkdiv : k / p < p ^ n := by
          apply (Nat.div_lt_iff_lt_mul hp0).2
          simpa [pow_succ] using hk
        have hNdiv : j * p ^ (n + 1) / p = j * p ^ n := by
          calc
            j * p ^ (n + 1) / p = (j * p ^ n) * p / p := by
              simp only [pow_succ, mul_assoc]
            _ = j * p ^ n := by
              rw [mul_comm]
              exact Nat.mul_div_cancel_left _ hp0
        have hd := ih (j := j) (k := k / p) hkdiv0 hkdiv
        rw [hkmod, Nat.choose_zero_right, one_mul, hNdiv] at hmod
        exact Nat.modEq_zero_iff_dvd.mp
          (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      · have hkmodpos : 0 < k % p := Nat.pos_of_ne_zero hkmod
        have hchoose : (0 : ℕ).choose (k % p) = 0 :=
          Nat.choose_eq_zero_of_lt hkmodpos
        rw [hchoose, zero_mul] at hmod
        exact Nat.modEq_zero_iff_dvd.mp hmod

/-- A positive Hasse derivative below `q=p^n` annihilates every Frobenius
block `X^(j*q)`. -/
theorem hasseDeriv_X_mul_prime_pow_eq_zero
    {F : Type*} [Field F] {p n j k : ℕ}
    [Fact p.Prime] [CharP F p] (hk0 : 0 < k) (hk : k < p ^ n) :
    hasseDeriv k (X ^ (j * p ^ n) : F[X]) = 0 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial]
  have hdvd : p ∣ (j * p ^ n).choose k :=
    prime_dvd_choose_mul_prime_pow Fact.out n j k hk0 hk
  have hcast : ((j * p ^ n).choose k : F) = 0 :=
    (CharP.cast_eq_zero_iff F p _).2 hdvd
  rw [hcast, zero_mul, monomial_zero_right]

/-- Below the prime-power block size, Hasse differentiation acts only on
the coefficient polynomial in `g * X^(j*q)`.  This is the exact identity
used to pass from equation (18) to equation (20). -/
theorem hasseDeriv_mul_X_mul_prime_pow
    {F : Type*} [Field F] {p n j k : ℕ}
    [Fact p.Prime] [CharP F p] (hk : k < p ^ n) (g : F[X]) :
    hasseDeriv k (g * X ^ (j * p ^ n)) =
      hasseDeriv k g * X ^ (j * p ^ n) := by
  rw [hasseDeriv_mul]
  rw [Finset.sum_eq_single (k, 0)]
  · simp
  · intro a ha hane
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    by_cases ha2 : a.2 = 0
    · exfalso
      apply hane
      ext <;> omega
    · have ha2pos : 0 < a.2 := Nat.pos_of_ne_zero ha2
      have ha2lt : a.2 < p ^ n := by omega
      rw [hasseDeriv_X_mul_prime_pow_eq_zero ha2pos ha2lt, mul_zero]
  · simp

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.Auxiliary =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Auxiliary-polynomial coefficient space

Constructs the coefficient space and base-`q` encoding of Harcos (2015), §5, equations
(18)–(22). The variable-versus-equation count yields a nonzero solution, and the
degree decomposition prevents cancellation; see also Stepanov (1972).
-/


open scoped BigOperators

namespace KloostermanWeil.Stepanov

open Module Polynomial

/-- A polynomial is a square after extension to an algebraic closure
exactly when it is a nonzero scalar times a square over the ground field.
This predicate is the form needed in Stepanov's
nonvanishing argument. -/
def IsScalarSquare {F : Type*} [Field F] (f : F[X]) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∃ g : F[X], f = C c * g ^ 2

/-- UFD cancellation used in the auxiliary-polynomial nonvanishing proof. -/
theorem isScalarSquare_of_sq_mul_eq_sq_mul_C
    {F : Type*} [Field F] {f r s : F[X]} {c : F}
    (hc : c ≠ 0) (hr : r ≠ 0)
    (heq : r ^ 2 * f = s ^ 2 * C c) :
    IsScalarSquare f := by
  have hu : IsUnit (C c : F[X]) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hd0 : r ^ 2 ∣ s ^ 2 * C c := ⟨f, heq.symm⟩
  have hd : r ^ 2 ∣ s ^ 2 := (hu.dvd_mul_right).mp hd0
  have hrs : r ∣ s :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (R := F[X]) (n := 2) (by norm_num)).mp hd
  obtain ⟨t, rfl⟩ := hrs
  refine ⟨c, hc, t, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  calc
    r ^ 2 * f = (r * t) ^ 2 * C c := heq
    _ = r ^ 2 * (C c * t ^ 2) := by ring

/-- The pairs of coefficient families `(r_j,s_j)` in Stepanov equation
(18), with every polynomial of degree strictly less than `d`. -/
abbrev StepanovCoefficientSpace (F : Type*) [Field F]
    (J d : ℕ) :=
  (Fin J → Polynomial.degreeLT F d) ×
    (Fin J → Polynomial.degreeLT F d)

/-- Exact number `2 J d` of scalar variables in the auxiliary-polynomial
coefficient space. -/
theorem finrank_stepanovCoefficientSpace {F : Type*} [Field F]
    (J d : ℕ) :
    finrank F (StepanovCoefficientSpace F J d) = 2 * J * d := by
  rw [Module.finrank_prod]
  simp only [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F d),
    Module.finrank_pi_fintype, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ]
  simp
  ring

/-- Exact number `l E` of scalar equations in an `l`-tuple of polynomial
constraints of degree below `E`. -/
theorem finrank_stepanovConstraintSpace {F : Type*} [Field F]
    (l E : ℕ) :
    finrank F (Fin l → Polynomial.degreeLT F E) = l * E := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F E),
    Fintype.card_fin, Finset.sum_const, Finset.card_univ]
  simp

/-- A homogeneous finite-dimensional linear system with fewer equations
than variables has a nonzero solution. -/
theorem exists_ne_zero_solution_of_finrank_lt
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (L : V →ₗ[F] W) (h : finrank F W < finrank F V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  rw [Submodule.ne_bot_iff] at hk
  obtain ⟨v, hv, hv0⟩ := hk
  exact ⟨v, hv0, hv⟩

/-- A base-`q` sum of polynomial blocks of degree below `q` has a unique
block expansion.  This is the exact algebra behind the first congruence in
the nonvanishing argument following equation (19). -/
theorem polynomial_block_sum_eq_zero_iff
    {F : Type*} [Field F] (P : ℕ → F[X]) (J q : ℕ)
    (hdeg : ∀ j < J, (P j).natDegree < q) :
    (∑ j ∈ Finset.range J, P j * X ^ (j * q) = 0) ↔
      ∀ j < J, P j = 0 := by
  constructor
  · intro hsum j hj
    ext n
    have hn : q ≤ n → (P j).coeff n = 0 := by
      intro hqn
      exact coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (hdeg j hj) hqn)
    by_cases hnq : n < q
    · have hc := congrArg (Polynomial.lcoeff F (n + j * q)) hsum
      simp only [map_sum, Polynomial.lcoeff_apply, coeff_zero] at hc
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)] at hc
      · simpa [coeff_mul_X_pow', Nat.le_add_left,
          Nat.add_sub_cancel_right] using hc
      · intro i hi hij
        simp only [Finset.mem_range] at hi
        by_cases hijlt : i < j
        · rw [coeff_mul_X_pow', if_pos]
          · apply coeff_eq_zero_of_natDegree_lt
            have hmul : (i + 1) * q ≤ j * q :=
              Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hijlt)
            have hadd : q + i * q ≤ n + j * q := by
              calc
                q + i * q = (i + 1) * q := by ring
                _ ≤ j * q := hmul
                _ ≤ n + j * q := Nat.le_add_left _ _
            have hdiff : q ≤ n + j * q - i * q :=
              Nat.le_sub_of_add_le hadd
            exact (hdeg i hi).trans_le hdiff
          · have hmul : i * q ≤ j * q :=
              Nat.mul_le_mul_right q (Nat.le_of_lt hijlt)
            exact hmul.trans (Nat.le_add_left _ _)
        · rw [coeff_mul_X_pow', if_neg]
          have hji : j < i :=
            lt_of_le_of_ne (Nat.le_of_not_gt hijlt) hij.symm
          have hmul : (j + 1) * q ≤ i * q :=
            Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hji)
          have hlt : n + j * q < i * q := by
            calc
              n + j * q < q + j * q := Nat.add_lt_add_right hnq _
              _ = (j + 1) * q := by ring
              _ ≤ i * q := hmul
          exact Nat.not_le_of_lt hlt
    · exact hn (Nat.le_of_not_gt hnq)
  · intro hzero
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Finset.mem_range.1 hj), zero_mul]

/-- In a finite base-`q` block sum, if all earlier blocks vanish, the
first remaining block is divisible by `X^q`. -/
theorem X_pow_dvd_first_fin_polynomial_block
    {F : Type*} [Field F]
    {J q : ℕ} (P : Fin J → F[X]) (i : Fin J)
    (hprev : ∀ j : Fin J, (j : ℕ) < i → P j = 0)
    (hsum : ∑ j : Fin J, P j * X ^ ((j : ℕ) * q) = 0) :
    X ^ q ∣ P i := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hc := congrArg (Polynomial.lcoeff F (n + (i : ℕ) * q)) hsum
  simp only [map_sum, Polynomial.lcoeff_apply, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa [coeff_mul_X_pow', Nat.le_add_left,
      Nat.add_sub_cancel_right] using hc
  · intro j _hj hji
    by_cases hji_lt : (j : ℕ) < i
    · rw [hprev j hji_lt, zero_mul, coeff_zero]
    · rw [coeff_mul_X_pow', if_neg]
      have hij : (i : ℕ) < j := lt_of_le_of_ne
        (Nat.le_of_not_gt hji_lt) (fun h ↦ hji (Fin.ext h.symm))
      have hmul : ((i : ℕ) + 1) * q ≤ (j : ℕ) * q :=
        Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hij)
      have hlt : n + (i : ℕ) * q < (j : ℕ) * q := by
        calc
          n + (i : ℕ) * q < q + (i : ℕ) * q :=
            Nat.add_lt_add_right hn _
          _ = ((i : ℕ) + 1) * q := by ring
          _ ≤ (j : ℕ) * q := hmul
      exact Nat.not_le_of_lt hlt
  · simp

/-- If every earlier block vanishes and a base-`q` block sum is zero, its
first remaining block is divisible by `X^q`.  Unlike block uniqueness, this
statement requires no degree bound and is the congruence actually used in
the source nonvanishing argument after equation (19). -/
theorem X_pow_dvd_first_nonzero_polynomial_block
    {F : Type*} [Field F] (P : ℕ → F[X]) (J q i : ℕ)
    (hi : i < J) (hprev : ∀ j < i, P j = 0)
    (hsum : ∑ j ∈ Finset.range J, P j * X ^ (j * q) = 0) :
    X ^ q ∣ P i := by
  exact X_pow_dvd_first_fin_polynomial_block
    (fun j : Fin J => P j) ⟨i, hi⟩ (fun j hj => hprev j hj)
    (by simpa only [Finset.sum_range] using hsum)

/-- Over a finite field, `f^q` is congruent to its constant coefficient
modulo `X^q`.  This is the Frobenius congruence used verbatim in the
nonvanishing argument following equation (19). -/
theorem X_card_pow_dvd_pow_card_sub_C_coeff_zero
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    X ^ Fintype.card F ∣ f ^ Fintype.card F - C (f.coeff 0) := by
  rw [← FiniteField.expand_card f]
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub, coeff_expand (Fintype.card_pos) f]
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hndvd : ¬ Fintype.card F ∣ n := by
      intro hdvd
      exact hn0 (Nat.eq_zero_of_dvd_of_lt hdvd hn)
    rw [if_neg hndvd, zero_sub, coeff_C]
    simp [hn0]

/-- Squaring the first-block congruence and applying finite-field
Frobenius gives the source congruence
`r² f ≡ s² f(0) (mod X^q)`. -/
theorem X_card_pow_dvd_sq_mul_sub_sq_mul_C
    {F : Type*} [Field F] [Fintype F]
    {f r s : F[X]} (hqodd : Odd (Fintype.card F))
    (hd : X ^ Fintype.card F ∣
      r + s * f ^ ((Fintype.card F - 1) / 2)) :
    X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * C (f.coeff 0) := by
  let q := Fintype.card F
  let e := (q - 1) / 2
  have he : 2 * e + 1 = q := by
    rcases hqodd with ⟨t, ht⟩
    dsimp [q, e]
    omega
  have h1 : X ^ q ∣ (r + s * f ^ e) * ((r - s * f ^ e) * f) :=
    dvd_mul_of_dvd_left hd _
  have h1' : X ^ q ∣ r ^ 2 * f - s ^ 2 * f ^ q := by
    convert h1 using 1
    rw [← he]
    ring
  have hfrob := X_card_pow_dvd_pow_card_sub_C_coeff_zero f
  have h2 : X ^ q ∣ s ^ 2 * (f ^ q - C (f.coeff 0)) :=
    dvd_mul_of_dvd_right hfrob _
  have htotal := dvd_add h1' h2
  convert htotal using 1
  ring

/-- A polynomial of degree below `q` divisible by `X^q` is zero. -/
theorem eq_zero_of_X_pow_dvd_of_natDegree_lt
    {F : Type*} [Field F] {P : F[X]} {q : ℕ}
    (hd : X ^ q ∣ P) (hdeg : P.natDegree < q) : P = 0 := by
  obtain ⟨u, rfl⟩ := hd
  by_cases hu : u = 0
  · simp [hu]
  have hx : (X ^ q : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [natDegree_mul hx hu, natDegree_X_pow] at hdeg
  omega

/-- Under the source degree restriction, the preceding congruence is an
actual polynomial identity. -/
theorem sq_mul_eq_sq_mul_C_of_X_card_pow_dvd
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (r s : Polynomial.degreeLT F d)
    (hdiv : X ^ Fintype.card F ∣
      (r : F[X]) ^ 2 * f - (s : F[X]) ^ 2 * C (f.coeff 0)) :
    (r : F[X]) ^ 2 * f = (s : F[X]) ^ 2 * C (f.coeff 0) := by
  have hrdeg : (r : F[X]).natDegree < d := by
    by_cases hr : (r : F[X]) = 0
    · simp [hr, hd]
    · exact (natDegree_lt_iff_degree_lt hr).2 (mem_degreeLT.1 r.2)
  have hsdeg : (s : F[X]).natDegree < d := by
    by_cases hs : (s : F[X]) = 0
    · simp [hs, hd]
    · exact (natDegree_lt_iff_degree_lt hs).2 (mem_degreeLT.1 s.2)
  have hleft : (((r : F[X]) ^ 2 * f).natDegree) < Fintype.card F := by
    calc
      _ ≤ 2 * (r : F[X]).natDegree + f.natDegree := by
        exact natDegree_mul_le.trans
          (Nat.add_le_add_right
            (natDegree_pow_le : ((r : F[X]) ^ 2).natDegree ≤
              2 * (r : F[X]).natDegree) _)
      _ ≤ 2 * (d - 1) + f.natDegree := by omega
      _ < _ := hsize
  have hright : (((s : F[X]) ^ 2 * C (f.coeff 0)).natDegree) <
      Fintype.card F := by
    calc
      _ ≤ 2 * (s : F[X]).natDegree := by
        calc
          _ = (C (f.coeff 0) * (s : F[X]) ^ 2).natDegree := by rw [mul_comm]
          _ ≤ ((s : F[X]) ^ 2).natDegree := natDegree_C_mul_le _ _
          _ ≤ 2 * (s : F[X]).natDegree := by exact natDegree_pow_le
      _ ≤ 2 * (d - 1) := by omega
      _ ≤ 2 * (d - 1) + f.natDegree := Nat.le_add_right _ _
      _ < _ := hsize
  have hdeg : (((r : F[X]) ^ 2 * f -
      (s : F[X]) ^ 2 * C (f.coeff 0)).natDegree) < Fintype.card F :=
    (natDegree_sub_le _ _).trans_lt (max_lt hleft hright)
  have hz : (r : F[X]) ^ 2 * f -
      (s : F[X]) ^ 2 * C (f.coeff 0) = 0 :=
    eq_zero_of_X_pow_dvd_of_natDegree_lt hdiv hdeg
  exact sub_eq_zero.mp hz

/-- One coefficient block in equation (18) is injective modulo `X^q`
under the source nonsquare and degree hypotheses. -/
theorem stepanovCoefficientPair_eq_zero_of_X_card_pow_dvd
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hqodd : Odd (Fintype.card F))
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (r s : Polynomial.degreeLT F d)
    (hdiv : X ^ Fintype.card F ∣
      (r : F[X]) + (s : F[X]) *
        f ^ ((Fintype.card F - 1) / 2)) :
    r = 0 ∧ s = 0 := by
  have hcong := X_card_pow_dvd_sq_mul_sub_sq_mul_C hqodd hdiv
  have heq := sq_mul_eq_sq_mul_C_of_X_card_pow_dvd hd hsize r s hcong
  have hr : (r : F[X]) = 0 := by
    by_contra hr
    exact hnsq (isScalarSquare_of_sq_mul_eq_sq_mul_C hf0 hr heq)
  have hs : (s : F[X]) = 0 := by
    rw [hr, zero_pow (by norm_num), zero_mul] at heq
    have hc : (C (f.coeff 0) : F[X]) ≠ 0 := C_ne_zero.mpr hf0
    exact eq_zero_of_pow_eq_zero
      (mul_eq_zero.mp heq.symm |>.resolve_right hc)
  exact ⟨Subtype.ext hr, Subtype.ext hs⟩

/-- The polynomial inside the leading factor `f^l` in Stepanov equation
(18). -/
noncomputable def stepanovAuxiliaryCore
    {F : Type*} [Field F] (f : F[X])
    (q J d : ℕ) (v : StepanovCoefficientSpace F J d) : F[X] :=
  ∑ j : Fin J,
    ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ ((q - 1) / 2)) *
      X ^ ((j : ℕ) * q)

/-- Stepanov's auxiliary polynomial `h_a`; the sign `a` enters the
homogeneous constraints rather than this defining expression. -/
noncomputable def stepanovAuxiliary
    {F : Type*} [Field F] (f : F[X])
    (q l J d : ℕ) (v : StepanovCoefficientSpace F J d) : F[X] :=
  f ^ l * stepanovAuxiliaryCore f q J d v

/-- Exact equation (18), exposed as a theorem for later source-order
composition. -/
theorem stepanovAuxiliary_equation18
    {F : Type*} [Field F] (f : F[X])
    (q l J d : ℕ) (v : StepanovCoefficientSpace F J d) :
    stepanovAuxiliary f q l J d v =
      f ^ l * ∑ j : Fin J,
        ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ ((q - 1) / 2)) *
          X ^ ((j : ℕ) * q) := rfl

/-- The nonzero coefficient vector supplied by the homogeneous system
produces a genuinely nonzero auxiliary polynomial.  This completes the
nonvanishing paragraph following equation (19), rather than assuming it. -/
theorem stepanovAuxiliary_ne_zero
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {l J d : ℕ} (hf : f ≠ 0) (hd : 0 < d)
    (hqodd : Odd (Fintype.card F))
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (v : StepanovCoefficientSpace F J d) (hv : v ≠ 0) :
    stepanovAuxiliary f (Fintype.card F) l J d v ≠ 0 := by
  intro hzero
  have hcore : stepanovAuxiliaryCore f (Fintype.card F) J d v = 0 := by
    unfold stepanovAuxiliary at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hf)
  have hall : ∀ i : ℕ, (hi : i < J) →
      v.1 ⟨i, hi⟩ = 0 ∧ v.2 ⟨i, hi⟩ = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      let ii : Fin J := ⟨i, hi⟩
      have hprev : ∀ j : Fin J, (j : ℕ) < ii →
          ((v.1 j : F[X]) + (v.2 j : F[X]) *
            f ^ ((Fintype.card F - 1) / 2)) = 0 := by
        intro j hj
        obtain ⟨hr, hs⟩ := ih j hj j.isLt
        rw [hr, hs]
        simp
      have hdiv : X ^ Fintype.card F ∣
          (v.1 ii : F[X]) + (v.2 ii : F[X]) *
            f ^ ((Fintype.card F - 1) / 2) := by
        apply X_pow_dvd_first_fin_polynomial_block
          (fun j : Fin J => (v.1 j : F[X]) + (v.2 j : F[X]) *
            f ^ ((Fintype.card F - 1) / 2)) ii hprev
        exact hcore
      exact stepanovCoefficientPair_eq_zero_of_X_card_pow_dvd
        hd hqodd hsize hf0 hnsq (v.1 ii) (v.2 ii) hdiv
  apply hv
  apply Prod.ext
  · funext i
    exact (hall i i.isLt).1
  · funext i
    exact (hall i i.isLt).2

/-- Exact Hasse-derivative factorization (20) for the auxiliary polynomial.
The two quotient families are the source polynomials `r_j^(k)` and
`s_j^(k)` from Lemma 10. -/
theorem stepanovAuxiliary_equation20
    {F : Type*} [Field F] {p n l J d k : ℕ}
    [Fact p.Prime] [CharP F p]
    (f : F[X]) (v : StepanovCoefficientSpace F J d)
    (hk : k ≤ l) (hkq : k < p ^ n) :
    hasseDeriv k (stepanovAuxiliary f (p ^ n) l J d v) =
      f ^ (l - k) * ∑ j : Fin J,
        (hassePowerQuotient f hk (v.1 j) +
          hassePowerQuotient f
            (show k ≤ l + ((p ^ n - 1) / 2) by omega) (v.2 j) *
              f ^ ((p ^ n - 1) / 2)) *
          X ^ ((j : ℕ) * (p ^ n)) := by
  let e := (p ^ n - 1) / 2
  have hkle : k ≤ l + e := by omega
  have hsource : stepanovAuxiliary f (p ^ n) l J d v =
      ∑ j : Fin J,
        ((v.1 j : F[X]) * f ^ l + (v.2 j : F[X]) * f ^ (l + e)) *
          X ^ ((j : ℕ) * (p ^ n)) := by
    rw [stepanovAuxiliary_equation18]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp [e]
    ring
  rw [hsource, map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [hasseDeriv_mul_X_mul_prime_pow hkq]
  rw [map_add]
  rw [hassePowerQuotient_spec f hk]
  rw [hassePowerQuotient_spec f hkle]
  have hexp : l + e - k = (l - k) + e := by omega
  rw [hexp, pow_add]
  dsimp [e]
  ring

/-- Source-sharp cancellation-safe form of equation (21).  Moving `k` to
the right recovers `deg g^(k) < d + k (deg f - 1)` without truncated
subtraction in the Lean statement. -/
theorem stepanovQuotient_equation21
    {F : Type*} [Field F] (f : F[X])
    (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {d N k : ℕ} (hd : 0 < d) (hk : k ≤ N)
    (g : Polynomial.degreeLT F d) :
    (hassePowerQuotient f hk g).natDegree + k <
      d + k * f.natDegree := by
  have hgdeg : (g : F[X]).natDegree < d := by
    by_cases hg : (g : F[X]) = 0
    · rw [hg, natDegree_zero]
      exact hd
    · exact (natDegree_lt_iff_degree_lt hg).2
        (Polynomial.mem_degreeLT.1 g.2)
  exact (hassePowerQuotient_natDegree f g hf hfdeg hk).trans_lt
    (Nat.add_lt_add_right hgdeg _)

/-- The `k`th homogeneous polynomial constraint in equation (22). -/
noncomputable def stepanovConstraintPolynomial
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (q l J d k : ℕ) (hk : k ≤ l)
    (v : StepanovCoefficientSpace F J d) : F[X] :=
  ∑ j : Fin J,
    (hassePowerQuotient f hk (v.1 j) +
      C a * hassePowerQuotient f
        (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) *
      X ^ (j : ℕ)

/-- Exact degree count behind equations (21)--(22). -/
theorem stepanovConstraintPolynomial_natDegree
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    {q l J d k : ℕ} (hd : 0 < d) (hk : k ≤ l)
    (v : StepanovCoefficientSpace F J d) :
    (stepanovConstraintPolynomial f a q l J d k hk v).natDegree <
      d + k * (f.natDegree - 1) + J := by
  have hbase : d + k * (f.natDegree - 1) + k =
      d + k * f.natDegree := by
    have hm' : f.natDegree - 1 + 1 = f.natDegree := by omega
    calc
      d + k * (f.natDegree - 1) + k =
          d + (k * (f.natDegree - 1) + k * 1) := by omega
      _ = d + k * ((f.natDegree - 1) + 1) := by rw [Nat.mul_add]
      _ = d + k * f.natDegree := by rw [hm']
  unfold stepanovConstraintPolynomial
  have hsum : (∑ j : Fin J,
      (hassePowerQuotient f hk (v.1 j) +
        C a * hassePowerQuotient f
          (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) * X ^ (j : ℕ)).natDegree ≤
      d + k * (f.natDegree - 1) + J - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _hj
    have hr := stepanovQuotient_equation21 f hf hm hd hk (v.1 j)
    have hs := stepanovQuotient_equation21 f hf hm hd
      (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)
    have hr' : (hassePowerQuotient f hk (v.1 j)).natDegree <
        d + k * (f.natDegree - 1) := by omega
    have hs' : (hassePowerQuotient f
        (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree <
        d + k * (f.natDegree - 1) := by omega
    have hterm : ((hassePowerQuotient f hk (v.1 j) +
        C a * hassePowerQuotient f
          (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) *
        X ^ (j : ℕ)).natDegree < d + k * (f.natDegree - 1) + J := by
      calc
        _ ≤ max (hassePowerQuotient f hk (v.1 j)).natDegree
            (C a * hassePowerQuotient f
              (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree + j := by
          exact natDegree_mul_le.trans
            (add_le_add (natDegree_add_le _ _) (by simp))
        _ < d + k * (f.natDegree - 1) + J := by
          have hca : (C a * hassePowerQuotient f
              (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree <
              d + k * (f.natDegree - 1) :=
            (natDegree_C_mul_le _ _).trans_lt hs'
          exact Nat.add_lt_add (max_lt hr' hca) j.isLt
    exact Nat.le_pred_of_lt hterm
  exact hsum.trans_lt (by omega)

/-- The complete homogeneous linear system (22), with each row placed in
its source-sharp degree-bounded polynomial space. -/
noncomputable def stepanovConstraintLinearMap
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (q l J d : ℕ) (hd : 0 < d) :
    StepanovCoefficientSpace F J d →ₗ[F]
      ((k : Fin l) → Polynomial.degreeLT F
        (d + (k : ℕ) * (f.natDegree - 1) + J)) where
  toFun v k := ⟨stepanovConstraintPolynomial f a q l J d k k.isLt.le v, by
    rw [Polynomial.mem_degreeLT]
    by_cases hz : stepanovConstraintPolynomial f a q l J d k k.isLt.le v = 0
    · rw [hz, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hz, Nat.cast_lt]
      exact stepanovConstraintPolynomial_natDegree
        f a hf hm hd k.isLt.le v⟩
  map_add' v w := by
    apply _root_.funext
    intro k
    apply Subtype.ext
    change stepanovConstraintPolynomial f a q l J d k k.isLt.le (v + w) =
      stepanovConstraintPolynomial f a q l J d k k.isLt.le v +
        stepanovConstraintPolynomial f a q l J d k k.isLt.le w
    unfold stepanovConstraintPolynomial
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    have hr : hassePowerQuotient f k.isLt.le ((v + w).1 j) =
        hassePowerQuotient f k.isLt.le (v.1 j) +
          hassePowerQuotient f k.isLt.le (w.1 j) := by
      change hassePowerQuotient f k.isLt.le (v.1 j + w.1 j) = _
      exact (hassePowerQuotientLinearMap f hf k.isLt.le).map_add _ _
    have hs : hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) ((v + w).2 j) =
        hassePowerQuotient f
            (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (v.2 j) +
          hassePowerQuotient f
            (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (w.2 j) := by
      change hassePowerQuotient f _ (v.2 j + w.2 j) = _
      exact (hassePowerQuotientLinearMap f hf
        (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega)).map_add _ _
    rw [hr, hs]
    ring
  map_smul' c v := by
    apply _root_.funext
    intro k
    apply Subtype.ext
    change stepanovConstraintPolynomial f a q l J d k k.isLt.le (c • v) =
      c • stepanovConstraintPolynomial f a q l J d k k.isLt.le v
    unfold stepanovConstraintPolynomial
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    have hr : hassePowerQuotient f k.isLt.le ((c • v).1 j) =
        c • hassePowerQuotient f k.isLt.le (v.1 j) := by
      change hassePowerQuotient f k.isLt.le (c • v.1 j) = _
      exact (hassePowerQuotientLinearMap f hf k.isLt.le).map_smul c _
    have hs : hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) ((c • v).2 j) =
        c • hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (v.2 j) := by
      change hassePowerQuotient f _ (c • v.2 j) = _
      exact (hassePowerQuotientLinearMap f hf
        (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega)).map_smul c _
    rw [hr, hs]
    simp only [smul_eq_C_mul]
    ring

/-- Exact scalar equation count of system (22). -/
theorem finrank_stepanovConstraintSystem
    {F : Type*} [Field F] (m l J d : ℕ) :
    finrank F ((k : Fin l) → Polynomial.degreeLT F
        (d + (k : ℕ) * (m - 1) + J)) =
      ∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J) := by
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro k _hk
  simpa using Module.finrank_eq_card_basis
    (Polynomial.degreeLT.basis F (d + (k : ℕ) * (m - 1) + J))

/-- Dimension-count existence theorem for a nonzero solution of all
constraints (22).  Its hypothesis is the exact source variable-versus-row
count, before the later numerical choice of `l` and `J`. -/
theorem exists_stepanovCoefficient_constraints_eq_zero
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (q l J d : ℕ) (hd : 0 < d)
    (hdim : (∑ k : Fin l,
        (d + (k : ℕ) * (f.natDegree - 1) + J)) < 2 * J * d) :
    ∃ v : StepanovCoefficientSpace F J d,
      v ≠ 0 ∧ stepanovConstraintLinearMap f a hf hm q l J d hd v = 0 := by
  apply exists_ne_zero_solution_of_finrank_lt
  rw [finrank_stepanovConstraintSystem,
    finrank_stepanovCoefficientSpace]
  exact hdim

/-- A zero of the `k`th row of (22) forces the `k`th Hasse derivative of
the auxiliary polynomial to vanish at every point with quadratic value
`a`. -/
theorem stepanovConstraint_implies_hasse_eval_zero
    {F : Type*} [Field F] [Fintype F]
    {p n l J d k : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a x : F) (v : StepanovCoefficientSpace F J d)
    (hk : k < l) (hlq : l ≤ p ^ n)
    (ha : (f.eval x) ^ ((p ^ n - 1) / 2) = a)
    (hconstraint :
      stepanovConstraintPolynomial f a (p ^ n) l J d k hk.le v = 0) :
    (hasseDeriv k (stepanovAuxiliary f (p ^ n) l J d v)).eval x = 0 := by
  rw [stepanovAuxiliary_equation20 f v hk.le (hk.trans_le hlq)]
  rw [eval_mul]
  suffices hsum : (eval x) (∑ j : Fin J,
      (hassePowerQuotient f hk.le (v.1 j) +
        hassePowerQuotient f
          (show k ≤ l + ((p ^ n - 1) / 2) by omega) (v.2 j) *
            f ^ ((p ^ n - 1) / 2)) * X ^ ((j : ℕ) * p ^ n)) = 0 by
    rw [hsum, mul_zero]
  have hc := congrArg (eval x) hconstraint
  unfold stepanovConstraintPolynomial at hc
  simp only [eval_finsetSum, eval_mul, eval_add, eval_C, eval_pow, eval_X] at hc ⊢
  rw [ha]
  have hxq : x ^ (p ^ n) = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hjq (j : Fin J) : (j : ℕ) * p ^ n = p ^ n * (j : ℕ) :=
    Nat.mul_comm _ _
  simp_rw [hjq, pow_mul, hxq]
  simpa [mul_comm] using hc

/-- If the whole system (22) vanishes, every point where `f(x)` is zero
or has quadratic value `a` is a root of the auxiliary polynomial with
multiplicity at least `l`; this is implication (17). -/
theorem stepanovAuxiliary_uniform_rootMultiplicity
    {F : Type*} [Field F] [Fintype F]
    {p n l J d : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hd : 0 < d) (hlq : l ≤ p ^ n)
    (v : StepanovCoefficientSpace F J d)
    (hconstraints :
      stepanovConstraintLinearMap f a hf hm (p ^ n) l J d hd v = 0)
    (x : F)
    (hx : f.eval x = 0 ∨
      (f.eval x) ^ ((p ^ n - 1) / 2) = a) :
    (X - C x) ^ l ∣ stepanovAuxiliary f (p ^ n) l J d v := by
  apply (hasseRootMultiplicityCriterion _ _ _).2
  intro k hk
  rcases hx with hx0 | hxa
  · rw [stepanovAuxiliary_equation20 f v hk.le (hk.trans_le hlq)]
    rw [eval_mul, eval_pow, hx0]
    have hlk : 0 < l - k := Nat.sub_pos_of_lt hk
    rw [zero_pow hlk.ne', zero_mul]
  · apply stepanovConstraint_implies_hasse_eval_zero
      hcard f a x v hk hlq hxa
    have hkzero := congrFun hconstraints ⟨k, hk⟩
    exact congrArg Subtype.val hkzero

/-- The source degree estimate for the Stepanov auxiliary polynomial.
This is the strict form of the estimate immediately preceding (14). -/
theorem stepanovAuxiliary_natDegree_lt
    {F : Type*} [Field F] (f : F[X])
    {q l J d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (v : StepanovCoefficientSpace F J d) :
    (stepanovAuxiliary f q l J d v).natDegree <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  let e := (q - 1) / 2
  have hcore : (stepanovAuxiliaryCore f q J d v).natDegree <
      d + e * f.natDegree + J * q := by
    unfold stepanovAuxiliaryCore
    have hsum : (∑ j : Fin J,
        ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ e) *
          X ^ ((j : ℕ) * q)).natDegree ≤
        d + e * f.natDegree + J * q - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro j _hj
      have hr : (v.1 j : F[X]).natDegree < d := by
        by_cases hz : (v.1 j : F[X]) = 0
        · simp [hz, hd]
        · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 (v.1 j).2)
      have hs : (v.2 j : F[X]).natDegree < d := by
        by_cases hz : (v.2 j : F[X]) = 0
        · simp [hz, hd]
        · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 (v.2 j).2)
      have hterm : (((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ e) *
          X ^ ((j : ℕ) * q)).natDegree <
          d + e * f.natDegree + J * q := by
        calc
          _ ≤ max (v.1 j : F[X]).natDegree
              ((v.2 j : F[X]) * f ^ e).natDegree + (j : ℕ) * q := by
            exact natDegree_mul_le.trans
              (Nat.add_le_add (natDegree_add_le _ _) (by simp))
          _ ≤ max (v.1 j : F[X]).natDegree
              ((v.2 j : F[X]).natDegree + e * f.natDegree) + (j : ℕ) * q := by
            gcongr
            exact natDegree_mul_le.trans
              (Nat.add_le_add_left natDegree_pow_le _)
          _ < d + e * f.natDegree + J * q := by
            have hmax : max (v.1 j : F[X]).natDegree
                ((v.2 j : F[X]).natDegree + e * f.natDegree) <
                d + e * f.natDegree := by
              apply max_lt
              · exact hr.trans_le (Nat.le_add_right _ _)
              · exact Nat.add_lt_add_right hs _
            exact Nat.add_lt_add hmax
              (Nat.mul_lt_mul_of_pos_right j.isLt hq)
      exact Nat.le_pred_of_lt hterm
    exact hsum.trans_lt (by omega)
  unfold stepanovAuxiliary
  calc
    _ ≤ l * f.natDegree + (stepanovAuxiliaryCore f q J d v).natDegree := by
      exact natDegree_mul_le.trans
        (Nat.add_le_add_right natDegree_pow_le _)
    _ < l * f.natDegree + (d + e * f.natDegree + J * q) :=
      Nat.add_lt_add_left hcore _
    _ = f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
      dsimp [e]
      ring

/-- Stepanov inequality (14), with the exact source parameter conditions.
The left side counts every zero of `f` together with every point where its
quadratic character has the prescribed value. -/
theorem stepanov_point_set_cardinality_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n l J d : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hd : 0 < d) (hl : 0 < l) (hlq : l ≤ p ^ n)
    (hqodd : Odd (p ^ n))
    (hsize : 2 * (d - 1) + f.natDegree < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (hdim : (∑ k : Fin l,
        (d + (k : ℕ) * (f.natDegree - 1) + J)) < 2 * J * d) :
    l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((p ^ n - 1) / 2) = a).card <
      f.natDegree * (l + ((p ^ n - 1) / 2)) + d + J * (p ^ n) := by
  classical
  obtain ⟨v, hv, hconstraints⟩ :=
    exists_stepanovCoefficient_constraints_eq_zero
      f a hf hm (p ^ n) l J d hd hdim
  have hqoddF : Odd (Fintype.card F) := by
    rw [hcard]
    exact hqodd
  have hsizeF : 2 * (d - 1) + f.natDegree < Fintype.card F := by
    rw [hcard]
    exact hsize
  have haux : stepanovAuxiliary f (p ^ n) l J d v ≠ 0 := by
    simpa only [hcard] using
      (stepanovAuxiliary_ne_zero (f := f) (l := l) (J := J) (d := d)
        hf hd hqoddF hsizeF hf0 hnsq v hv)
  have hmul : l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((p ^ n - 1) / 2) = a).card ≤
      (stepanovAuxiliary f (p ^ n) l J d v).natDegree := by
    apply card_mul_le_natDegree_of_uniform_rootMultiplicity _ haux _ hl
    intro x hx
    exact stepanovAuxiliary_uniform_rootMultiplicity
      hcard f a hf hm hd hlq v hconstraints x (Finset.mem_filter.mp hx).2
  exact hmul.trans_lt (stepanovAuxiliary_natDegree_lt f
    (pow_pos (Fact.out : p.Prime).pos n) hd v)

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.Parameters =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Uniform Stepanov parameters

The variable-and-constraint estimates following Harcos (2015), equation (22), with
parameters uniform in the extension degree; see Stepanov (1972).
-/


open scoped BigOperators

namespace KloostermanWeil.Stepanov

open Polynomial

/-- Closed form for the number of scalar equations contributed by the first
`l` Hasse-derivative rows. -/
theorem stepanov_constraint_sum_eq (l d m J : ℕ) :
    (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) =
      l * (d + J) + (m - 1) * (l * (l - 1) / 2) := by
  have hconv : (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) =
      ∑ k ∈ Finset.range l, (d + k * (m - 1) + J) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  rw [hconv]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [← Finset.sum_mul, Finset.sum_range_id]
  rw [Nat.mul_add]
  simp [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- A concrete integer parameter choice satisfying the strict homogeneous
dimension inequality after (22).  Here `d = ceil((q-m)/2)` is exactly the
source coefficient cutoff, while `J` is a uniform integral enlargement of
the source optimizing choice. -/
theorem stepanov_constraint_dimension_bound
    {q m l : ℕ} (hm : 3 < m) (hl : 0 < l)
    (hlsq : l * l ≤ q + 2 * l + 1)
    (hq : 100 * (m + 1) * l < q) :
    let d := (q - m) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (m + 1)
    (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) < 2 * J * d := by
  dsimp
  rw [stepanov_constraint_sum_eq]
  have hqm : m < q := by nlinarith only [hm, hl, hq]
  have hqmsub : q - m + m = q := by omega
  have hdlo : q - m ≤ 2 * ((q - m) ⌈/⌉ 2) := by
    exact (ceilDiv_le_iff_le_mul (by omega)).1 le_rfl
  have hdhi : 2 * ((q - m) ⌈/⌉ 2) ≤ q - m + 1 := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hJlo : l + 20 * (m + 1) ≤
      2 * ((l + 1) / 2 + 10 * (m + 1)) := by omega
  have hJhi : 2 * ((l + 1) / 2 + 10 * (m + 1)) ≤
      l + 1 + 20 * (m + 1) := by omega
  have hmone : m - 1 + 1 = m := by omega
  have hbasele : 100 * (m + 1) ≤ 100 * (m + 1) * l := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (100 * (m + 1)) hl
  have hqbase : 100 * (m + 1) < q := hbasele.trans_lt hq
  have hqsmall : 25 * (m + 1) * l < q := by nlinarith only [hq]
  have hqscaled := Nat.mul_lt_mul_of_pos_left hqbase
    (by positivity : 0 < 19 * m)
  have hmsmall : 20 * m * (m + 1) + (m - 1) < 19 * m * q := by
    nlinarith only [hqscaled, hm, hmone]
  have hbudget :
      20 * m * (m + 1) + 25 * (m + 1) * l + m <
        (19 * m + 20) * q := by
    nlinarith only [hmsmall, hqsmall, hmone]
  have htri : 2 * (l * (l - 1) / 2) ≤ l * (l - 1) :=
    Nat.mul_div_le _ _
  have hprodLower :
      (l + 20 * (m + 1)) * (q - m) ≤
        (2 * ((l + 1) / 2 + 10 * (m + 1))) *
          (2 * ((q - m) ⌈/⌉ 2)) :=
    Nat.mul_le_mul hJlo hdlo
  have hdterm :
      2 * (l * ((q - m) ⌈/⌉ 2)) ≤ l * (q - m + 1) := by
    nlinarith only [Nat.mul_le_mul_left l hdhi]
  have hJterm :
      2 * (l * ((l + 1) / 2 + 10 * (m + 1))) ≤
        l * (l + 1 + 20 * (m + 1)) := by
    nlinarith only [Nat.mul_le_mul_left l hJhi]
  have hmterm :
      2 * ((m - 1) * (l * (l - 1) / 2)) ≤
        (m - 1) * (l * (l - 1)) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.mul_le_mul_left (m - 1) htri)
  have hpoly :
      l * (q - m + 1) + l * (l + 1 + 20 * (m + 1)) +
          (m - 1) * (l * (l - 1)) <
        (l + 20 * (m + 1)) * (q - m) := by
    have hUsimp :
        l * (q - m + 1) + l * (l + 1 + 20 * (m + 1)) +
            (m - 1) * (l * (l - 1)) =
          l * q + m * (l * l) + 18 * m * l + 23 * l := by
      apply Nat.cast_injective (R := ℤ)
      push_cast
      rw [Nat.cast_sub hqm.le, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_sub (by omega : 1 ≤ l)]
      ring
    have hmlsq := Nat.mul_le_mul_left m hlsq
    have hUupper :
        l * q + m * (l * l) + 18 * m * l + 23 * l ≤
          l * q + m * (q + 2 * l + 1) + 18 * m * l + 23 * l := by
      omega
    rw [hUsimp]
    have hPalgebra :
        (l + 20 * (m + 1)) * (q - m) +
            (l * m + 20 * (m + 1) * m) =
          l * q + 20 * (m + 1) * q := by
      nlinarith only [hqmsub]
    have hstrict :
        (l * q + m * (q + 2 * l + 1) + 18 * m * l + 23 * l) +
            (l * m + 20 * (m + 1) * m) <
          l * q + 20 * (m + 1) * q := by
      nlinarith only [hbudget]
    omega
  have hdouble :
      2 * (l * (((q - m) ⌈/⌉ 2) +
            ((l + 1) / 2 + 10 * (m + 1))) +
          (m - 1) * (l * (l - 1) / 2)) <
        (2 * ((l + 1) / 2 + 10 * (m + 1))) *
          (2 * ((q - m) ⌈/⌉ 2)) := by
    nlinarith only [hdterm, hJterm, hmterm, hpoly, hprodLower]
  nlinarith only [hdouble]

/-- All elementary side conditions for the square-root-scale choice of the
Stepanov parameters. -/
theorem stepanov_sqrt_parameters
    {q m : ℕ} (hm : 3 < m)
    (hq : 100 * (m + 1) * (Nat.sqrt q + 1) < q) :
    let l := Nat.sqrt q + 1
    let d := (q - m) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (m + 1)
    0 < d ∧ 0 < l ∧ l ≤ q ∧
      2 * (d - 1) + m < q ∧
      (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) < 2 * J * d := by
  dsimp
  have hqm : m < q := by nlinarith only [hm, hq]
  have hspos : 0 < Nat.sqrt q + 1 := by omega
  have hsle : Nat.sqrt q + 1 ≤ q := by
    have hscale : Nat.sqrt q + 1 ≤
        100 * (m + 1) * (Nat.sqrt q + 1) := by
      nlinarith only [hm]
    exact hscale.trans (Nat.le_of_lt hq)
  have hlsq : (Nat.sqrt q + 1) * (Nat.sqrt q + 1) ≤
      q + 2 * (Nat.sqrt q + 1) + 1 := by
    have hs := Nat.sqrt_le q
    nlinarith only [hs]
  have hdpos : 0 < (q - m) ⌈/⌉ 2 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have : 2 ≤ q - m + 1 := by omega
    omega
  have hdhi : 2 * ((q - m) ⌈/⌉ 2) ≤ q - m + 1 := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  refine ⟨hdpos, hspos, hsle, ?_, ?_⟩
  · omega
  · exact stepanov_constraint_dimension_bound hm hspos hlsq hq

/-- Equation (14) with every parameter instantiated at square-root scale.
This is the high-extension-degree estimate used in the
subsequent point-count argument. -/
theorem stepanov_point_set_sqrt_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hqodd : Odd (p ^ n))
    (hlarge : 100 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((q - 1) / 2) = a).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  dsimp
  obtain ⟨hd, hl, hlq, hsize, hdim⟩ :=
    stepanov_sqrt_parameters hm hlarge
  exact stepanov_point_set_cardinality_bound hcard f a hf (by omega)
    hd hl hlq hqodd hsize hf0 hnsq hdim

/-- The elementary final simplification of the instantiated degree bound:
the raw equation-(14) right side gives a uniform square-root error. -/
theorem stepanov_raw_bound_to_sqrt
    {q m S : ℕ}
    (hm : 3 < m)
    (hlarge : 100 * (m + 1) * (Nat.sqrt q + 1) < q)
    (hraw : (Nat.sqrt q + 1) * S <
      m * ((Nat.sqrt q + 1) + ((q - 1) / 2)) +
        ((q - m) ⌈/⌉ 2) +
          (((Nat.sqrt q + 2) / 2 + 10 * (m + 1)) * q)) :
    S < (q + 1) / 2 + 40 * (m + 1) * (Nat.sqrt q + 1) := by
  let l := Nat.sqrt q + 1
  let d := (q - m) ⌈/⌉ 2
  let J := (l + 1) / 2 + 10 * (m + 1)
  have hqpos : 0 < q := by nlinarith only [hlarge]
  have hlpos : 0 < l := by dsimp [l]; omega
  have hqm : m < q := by nlinarith only [hm, hlarge]
  have hsqrt : q < l * l := by
    dsimp [l]
    exact Nat.lt_succ_sqrt q
  have hdhi : 2 * d ≤ q - m + 1 := by
    dsimp [d]
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hJhi : 2 * J ≤ l + 1 + 20 * (m + 1) := by
    dsimp [J]
    omega
  have hhalfm : 2 * ((q - 1) / 2) ≤ q - 1 := Nat.mul_div_le _ _
  have hhalfLower : q ≤ 2 * ((q + 1) / 2) := by omega
  have hhalfLowerL := Nat.mul_le_mul_left l hhalfLower
  have hJhiq := Nat.mul_le_mul_right q hJhi
  have hsqrtM := Nat.mul_lt_mul_of_pos_left hsqrt
    (by positivity : 0 < 80 * (m + 1))
  have hRdouble :
      2 * (m * (l + ((q - 1) / 2)) + d + J * q) ≤
        2 * m * l + m * (q - 1) + (q - m + 1) +
          (l + 1 + 20 * (m + 1)) * q := by
    nlinarith only [hdhi, hJhiq, hhalfm]
  have hBdouble :
      l * q + 80 * (m + 1) * q ≤
        2 * (l * ((q + 1) / 2 + 40 * (m + 1) * l)) := by
    have hleft : l * q ≤ 2 * l * ((q + 1) / 2) := by
      calc
        l * q ≤ l * (2 * ((q + 1) / 2)) := hhalfLowerL
        _ = 2 * l * ((q + 1) / 2) := by ring
    have hright : 80 * (m + 1) * q ≤
        80 * (m + 1) * (l * l) := hsqrtM.le
    calc
      l * q + 80 * (m + 1) * q ≤
          2 * l * ((q + 1) / 2) + 80 * (m + 1) * (l * l) :=
        Nat.add_le_add hleft hright
      _ = 2 * (l * ((q + 1) / 2 + 40 * (m + 1) * l)) := by ring
  have hRtoB :
      2 * m * l + m * (q - 1) + (q - m + 1) +
          (l + 1 + 20 * (m + 1)) * q <
        l * q + 80 * (m + 1) * q := by
    have hlq : l ≤ q := by
      dsimp [l] at hlarge ⊢
      have : Nat.sqrt q + 1 ≤
          100 * (m + 1) * (Nat.sqrt q + 1) := by nlinarith only [hm]
      exact this.trans (Nat.le_of_lt hlarge)
    have hmlq := Nat.mul_le_mul_left (2 * m) hlq
    have hmhalf : m * (q - 1) ≤ m * q :=
      Nat.mul_le_mul_left m (Nat.sub_le q 1)
    have hqsub : q - m + 1 ≤ q := by omega
    have hexpand :
        (l + 1 + 20 * (m + 1)) * q =
          l * q + (20 * m + 21) * q := by ring
    rw [hexpand]
    nlinarith only [hmlq, hmhalf, hqsub, hm]
  have htarget :
      m * (l + ((q - 1) / 2)) + d + J * q ≤
        l * ((q + 1) / 2 + 40 * (m + 1) * l) := by
    nlinarith only [hRdouble, hBdouble, hRtoB]
  exact (Nat.mul_lt_mul_left hlpos).mp (hraw.trans_le htarget)

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.Defect =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Square-root point-count estimates

Combines the auxiliary polynomial with Euler’s criterion to bound two combinations of
the curve’s point-count fibers. Reference: Harcos (2015), §5, equations (11)–(14);
Stepanov (1972).
-/


open Polynomial

namespace KloostermanWeil.Stepanov

/-- A polynomial of the form `h²-k` with `h'=-1`, nonzero `k`, and odd
characteristic is separable.  The proof supplies the Bézout identity
explicitly. -/
theorem separable_sq_sub_C_of_derivative_eq_neg_one
    {F : Type*} [Field F] (h : F[X]) (k : F)
    (hh : derivative h = -1) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) : (h ^ 2 - C k).Separable := by
  rw [separable_def']
  let A : F[X] := C (-k⁻¹)
  let B : F[X] := C (-(2 * k)⁻¹) * h
  refine ⟨A, B, ?_⟩
  have hk2 : (2 : F) * k ≠ 0 := mul_ne_zero h2 hk
  have hder : derivative (h ^ 2 - C k) = C (-2) * h := by
    rw [derivative_sub, derivative_pow, derivative_C, hh]
    simp only [Nat.cast_ofNat, pow_succ, pow_zero, sub_zero]
    simp [C_neg]
  rw [hder]
  dsimp [A, B]
  have hkinv : k⁻¹ * k = 1 := inv_mul_cancel₀ hk
  have hcoef : (-(2 * k)⁻¹) * (-2) = k⁻¹ := by
    field_simp
  have hneg : (-k⁻¹) * k = -1 := by rw [neg_mul, hkinv]
  calc
    C (-k⁻¹) * (h ^ 2 - C k) +
        C (-(2 * k)⁻¹) * h * (C (-2) * h) =
      C (-k⁻¹) * h ^ 2 - C ((-k⁻¹) * k) +
        C ((-(2 * k)⁻¹) * (-2)) * h ^ 2 := by
          rw [C_mul, C_mul]
          ring
    _ = C (-k⁻¹) * h ^ 2 - C (-1) + C k⁻¹ * h ^ 2 := by
      rw [hcoef, hneg]
    _ = 1 := by
      simp [C_neg]

/-- A separable polynomial of positive degree cannot be a nonzero scalar
times a square. -/
theorem not_isScalarSquare_of_separable
    {F : Type*} [Field F] (f : F[X])
    (hsep : f.Separable) (hdeg : 0 < f.natDegree) :
    ¬ IsScalarSquare f := by
  intro hs
  obtain ⟨c, hc, g, rfl⟩ := hs
  have hgunit : IsUnit g := by
    apply isUnit_of_self_mul_dvd_separable hsep
    refine ⟨C c, ?_⟩
    ring
  have hfun : IsUnit (C c * g ^ 2) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).mul
      (hgunit.pow 2)
  have hndeg := natDegree_eq_zero_of_isUnit hfun
  omega

/-- The raw one-sided Stepanov bound for `N₀+N₁`. -/
theorem stepanov_zero_or_one_raw_bound
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (quadraticZeroOrValueFinset f 1).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  classical
  dsimp
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hqoddF : Odd (Fintype.card F) := by simpa [hcard] using hqodd
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  rw [quadraticZeroOrOne_eq_stepanovValueFinset hF hqoddF]
  unfold stepanovValueFinset
  simpa only [hcard] using
    stepanov_point_set_sqrt_bound hcard f (1 : F) hf hm hqodd
      hlarge hf0 hnsq

/-- The raw one-sided Stepanov bound for `N₀+N₋₁`. -/
theorem stepanov_zero_or_neg_one_raw_bound
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (quadraticZeroOrValueFinset f (-1)).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  classical
  dsimp
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hqoddF : Odd (Fintype.card F) := by simpa [hcard] using hqodd
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  rw [quadraticZeroOrNegOne_eq_stepanovValueFinset hF hqoddF]
  unfold stepanovValueFinset
  simpa only [hcard] using
    stepanov_point_set_sqrt_bound hcard f (-1 : F) hf hm hqodd
      hlarge hf0 hnsq

/-- Explicit square-root form of the `N₀+N₁` estimate. -/
theorem stepanov_zero_or_one_sqrt_bound
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    (quadraticZeroOrValueFinset f 1).card <
      (p ^ n + 1) / 2 +
        40 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) := by
  classical
  apply stepanov_raw_bound_to_sqrt hm hlarge
  exact stepanov_zero_or_one_raw_bound hcard hpodd f hf hm
    hlarge hf0 hnsq

/-- Explicit square-root form of the `N₀+N₋₁` estimate. -/
theorem stepanov_zero_or_neg_one_sqrt_bound
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    (quadraticZeroOrValueFinset f (-1)).card <
      (p ^ n + 1) / 2 +
        40 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) := by
  classical
  apply stepanov_raw_bound_to_sqrt hm hlarge
  exact stepanov_zero_or_neg_one_raw_bound hcard hpodd f hf hm
    hlarge hf0 hnsq

/-- Pure arithmetic form of the passage from the two one-sided estimates to
the square-versus-nonsquare defect. -/
theorem abs_character_fiber_defect_lt
    {q A B N0 N1 Nm E : ℕ}
    (hqodd : Odd q)
    (hpart : N0 + N1 + Nm = q)
    (hAeq : A = N0 + N1) (hBeq : B = N0 + Nm)
    (hA : A < (q + 1) / 2 + E)
    (hB : B < (q + 1) / 2 + E) :
    |(N1 : ℤ) - (Nm : ℤ)| < (2 * E + 1 : ℕ) := by
  obtain ⟨k, hk⟩ := hqodd
  by_cases hle : N1 ≤ Nm
  · rw [abs_of_nonpos]
    · push_cast
      omega
    · exact sub_nonpos.mpr (by exact_mod_cast hle)
  · rw [abs_of_pos]
    · push_cast
      omega
    · exact sub_pos.mpr (by exact_mod_cast (Nat.lt_of_not_ge hle))

/-- Uniform high-extension-field point-count estimate obtained from the two
Stepanov fibers.  Its constant is independent of the extension degree. -/
theorem stepanov_hyperelliptic_defect_high_field
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    |((hyperellipticAffinePointFinset f).card : ℤ) - (p ^ n : ℕ)| <
      (80 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) + 1 : ℕ) := by
  classical
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hcardZ : ((p ^ n : ℕ) : ℤ) = (Fintype.card F : ℤ) := by
    exact_mod_cast hcard.symm
  rw [hcardZ, hyperellipticAffinePoint_defect_eq hF]
  have hpart := quadraticValueFinset_card_partition f
  rw [hcard] at hpart
  have hAeq := quadraticZeroOrValueFinset_card f (by norm_num : (1 : ℤ) ≠ 0)
  have hBeq := quadraticZeroOrValueFinset_card f (by norm_num : (-1 : ℤ) ≠ 0)
  have hA := stepanov_zero_or_one_sqrt_bound hcard hpodd f hf hm
    hlarge hf0 hnsq
  have hB := stepanov_zero_or_neg_one_sqrt_bound hcard hpodd f hf hm
    hlarge hf0 hnsq
  have h := abs_character_fiber_defect_lt hqodd hpart hAeq hBeq hA hB
  have herr : 2 * (40 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1)) + 1 =
      80 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) + 1 := by
    ring
  rw [herr] at h
  exact h

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.SpecializedCurve =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# The Artin–Schreier Kloosterman curve

Specializes the point-count argument to `y² = (x^p-x)²-4c` over finite extensions,
following Harcos (2015), equation (3).
-/


open Polynomial

namespace KloostermanWeil.Stepanov

/-- The additive Artin–Schreier polynomial `X^p-X`. -/
noncomputable def kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    (GaloisField p n)[X] := X ^ p - X

/-- The affine curve polynomial occurring in Harcos equation (3). -/
noncomputable def kloostermanCurvePolynomial (p n : ℕ) [Fact p.Prime]
    (c : ZMod p) : (GaloisField p n)[X] :=
  (kloostermanArtinSchreier p n) ^ 2 -
    C (algebraMap (ZMod p) (GaloisField p n) (4 * c))

/-- The Artin–Schreier polynomial has derivative `-1`. -/
theorem derivative_kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    derivative (kloostermanArtinSchreier p n) = -1 := by
  unfold kloostermanArtinSchreier
  rw [derivative_sub, derivative_X_pow, derivative_X]
  have hpzero : (p : GaloisField p n) = 0 := CharP.cast_eq_zero _ p
  rw [hpzero]
  simp

/-- The exact degree of `X^p-X`. -/
theorem natDegree_kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    (kloostermanArtinSchreier p n).natDegree = p := by
  unfold kloostermanArtinSchreier
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow p
  · rw [natDegree_X_pow, natDegree_X]
    exact (show p.Prime from Fact.out).one_lt

/-- Harcos's curve polynomial has degree exactly `2p`. -/
theorem natDegree_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    (kloostermanCurvePolynomial p n c).natDegree = 2 * p := by
  unfold kloostermanCurvePolynomial
  rw [natDegree_sub_C, natDegree_pow,
    natDegree_kloostermanArtinSchreier]

/-- In odd prime characteristic, the scalar `4c` stays nonzero in every
finite extension whenever `c` is nonzero. -/
theorem map_four_mul_ne_zero
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    algebraMap (ZMod p) (GaloisField p n) (4 * c) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
  have hpne2 : p ≠ 2 := by omega
  have h4p : ¬ p ∣ 4 := by
    intro hd
    have hp2 : p ∣ 2 := by
      have hpow : p ∣ 2 ^ 2 := by
        simpa [pow_two] using hd
      exact hp.dvd_of_dvd_pow hpow
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
    exact hpne2 hpeq
  have h4z : (4 : ZMod p) ≠ 0 := by
    exact fun h => h4p ((CharP.cast_eq_zero_iff (ZMod p) p 4).mp h)
  have h4c : (4 : ZMod p) * c ≠ 0 := mul_ne_zero h4z hc
  intro hz
  apply h4c
  apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
  simpa using hz

/-- The constant coefficient needed by the Stepanov construction is
nonzero. -/
theorem coeff_zero_kloostermanCurvePolynomial_ne_zero
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    (kloostermanCurvePolynomial p n c).coeff 0 ≠ 0 := by
  have hmap := map_four_mul_ne_zero p n hpodd c hc
  have hp0 : p ≠ 0 := (show p.Prime from Fact.out).ne_zero
  simpa [kloostermanCurvePolynomial, kloostermanArtinSchreier,
    coeff_zero_eq_eval_zero, hp0] using neg_ne_zero.mpr hmap

/-- The curve polynomial is separable. -/
theorem separable_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    (kloostermanCurvePolynomial p n c).Separable := by
  apply separable_sq_sub_C_of_derivative_eq_neg_one
  · exact derivative_kloostermanArtinSchreier p n
  · exact map_four_mul_ne_zero p n hpodd c hc
  · intro htwo
    have hpdiv : p ∣ 2 :=
      (CharP.cast_eq_zero_iff (GaloisField p n) p 2).mp htwo
    have hp : p.Prime := Fact.out
    have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
    have hpne2 : p ≠ 2 := by omega
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hpdiv |>.resolve_left hp.ne_one
    exact hpne2 hpeq

/-- The separable positive-degree curve polynomial is not a scalar square,
which is the exact nondegeneracy hypothesis in Stepanov's theorem. -/
theorem not_isScalarSquare_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    ¬ IsScalarSquare (kloostermanCurvePolynomial p n c) := by
  apply not_isScalarSquare_of_separable _
    (separable_kloostermanCurvePolynomial p n hpodd c hc)
  rw [natDegree_kloostermanCurvePolynomial]
  have hp : 0 < p := (show p.Prime from Fact.out).pos
  omega

/-- Uniform high-extension estimate for the exact curve in Harcos equation
(3).  The constant depends on `p` but not on the extension degree `n`. -/
theorem kloostermanCurve_defect_high_extension
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (hn : n ≠ 0)
    (hlarge : 100 * (2 * p + 1) * (Nat.sqrt (p ^ n) + 1) < p ^ n) :
    letI := Fintype.ofFinite (GaloisField p n)
    |((hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card : ℤ) - (p ^ n : ℕ)| <
      (80 * (2 * p + 1) * (Nat.sqrt (p ^ n) + 1) + 1 : ℕ) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn
  let f := kloostermanCurvePolynomial p n c
  have hdeg : f.natDegree = 2 * p :=
    natDegree_kloostermanCurvePolynomial p n c
  have hf : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hdeg
    have hp : 0 < p := (show p.Prime from Fact.out).pos
    omega
  have hm : 3 < f.natDegree := by
    rw [hdeg]
    have hp : 2 ≤ p := (show p.Prime from Fact.out).two_le
    omega
  have h := stepanov_hyperelliptic_defect_high_field hcard hpodd f hf hm
    (by simpa [hdeg] using hlarge)
    (coeff_zero_kloostermanCurvePolynomial_ne_zero p n hpodd c hc)
    (not_isScalarSquare_kloostermanCurvePolynomial p n hpodd c hc)
  simpa [f, hdeg] using h

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.CurveTrace =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Trace parametrization of the Kloosterman curve

Relates the curve `y² = (x^p-x)²-4c` to the unit parametrization `x^p-x = t+c/t` in
odd characteristic. Reference: Harcos (2015), equation (3).
-/


namespace KloostermanWeil.Stepanov

open scoped BigOperators
open Polynomial

/-- Affine points on the quadratic Artin–Schreier curve. -/
abbrev QuadraticArtinCurvePoints {F : Type*} [Field F]
    (p : ℕ) (c : F) :=
  {z : F × F // z.2 ^ 2 = (z.1 ^ p - z.1) ^ 2 - 4 * c}

/-- Unit-parameter points satisfying the Artin–Schreier equation. -/
abbrev ArtinUnitPoints {F : Type*} [Field F]
    (p : ℕ) (c : F) :=
  {z : F × Fˣ // z.1 ^ p - z.1 = (z.2 : F) + c / (z.2 : F)}

/-- A change of variables between curve points and unit-parameter points. -/
noncomputable def quadraticArtinCurveEquivUnitPoints
    {F : Type*} [Field F] (p : ℕ) (c : F) (hc : c ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    QuadraticArtinCurvePoints p c ≃ ArtinUnitPoints p c where
  toFun z := by
    let u := z.1.1 ^ p - z.1.1
    let t : F := (u + z.1.2) / 2
    have ht : t ≠ 0 := by
      intro htz
      have hsum : u + z.1.2 = 0 := (div_eq_zero_iff).mp htz |>.resolve_right h2
      have hy : z.1.2 = -u := by linear_combination hsum
      have hz := z.2
      dsimp [u] at hy ⊢
      rw [hy] at hz
      have h4 : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      apply hc
      apply (mul_eq_zero.mp ?_).resolve_left h4
      linear_combination hz
    refine ⟨(z.1.1, Units.mk0 t ht), ?_⟩
    change u = t + c / t
    have hz := z.2
    have hprod : (u + z.1.2) * (u - z.1.2) = 4 * c := by
      dsimp [u] at hz ⊢
      linear_combination -hz
    have hquot : c / t = (u - z.1.2) / 2 := by
      apply (div_eq_iff ht).2
      dsimp [t]
      field_simp [h2]
      dsimp [u] at hprod
      linear_combination -hprod
    rw [hquot]
    dsimp [t]
    field_simp [h2]
    ring
  invFun z := by
    let u := z.1.1 ^ p - z.1.1
    let t : F := z.1.2
    refine ⟨(z.1.1, 2 * t - u), ?_⟩
    change (2 * t - u) ^ 2 = u ^ 2 - 4 * c
    have hz := z.2
    change u = t + c / t at hz
    have ht : t ≠ 0 := z.1.2.ne_zero
    field_simp at hz
    linear_combination -4 * hz
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      field_simp [h2]
      ring
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Units.ext
      dsimp
      field_simp [h2]
      ring

/-- Decompose unit-parameter points into Artin–Schreier fibers. -/
noncomputable def artinUnitEquivSigmaFiber
    (p n : ℕ) [Fact p.Prime] (c : GaloisField p n) :
    ArtinUnitPoints p c ≃
      (t : (GaloisField p n)ˣ) ×
        ArtinSchreierFiber p n ((t : GaloisField p n) + c / (t : GaloisField p n)) where
  toFun z := ⟨z.1.2, ⟨z.1.1, by
    rw [artinSchreierLinear_apply]
    exact z.2⟩⟩
  invFun z := ⟨(z.2.1, z.1), by
    rw [← artinSchreierLinear_apply]
    exact z.2.2⟩
  left_inv z := by rfl
  right_inv z := by rfl

open Classical in
theorem card_artinSchreierFiber
    (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (b : GaloisField p n) :
    Nat.card (ArtinSchreierFiber p n b) =
      if Algebra.trace (ZMod p) (GaloisField p n) b = 0 then p else 0 := by
  split_ifs with hb
  · exact card_artinSchreierFiber_of_trace_eq_zero p n hn b hb
  · have : IsEmpty (ArtinSchreierFiber p n b) := ⟨by
      intro x
      have hmem : b ∈ (artinSchreierLinear p n).range := ⟨x, x.2⟩
      rw [artin_range_eq_trace_ker p n hn, LinearMap.mem_ker] at hmem
      exact hb hmem⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem sum_stdAddChar_mul (p : ℕ) [NeZero p] [Fact p.Prime]
    (A : ZMod p) :
    (∑ m : ZMod p, ZMod.stdAddChar (m * A)) =
      if A = 0 then (p : ℂ) else 0 := by
  by_cases hA : A = 0
  · subst A
    simp [ZMod.card p]
  · rw [if_neg hA]
    simpa [mul_comm] using
      (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hA))

/-- An extension-field character sum indexed by a prime-field scalar. -/
noncomputable def extensionKloostermanScalarSum
    (p n : ℕ) [Fact p.Prime] (c : GaloisField p n) (m : ZMod p) : ℂ :=
  by
    classical
    letI := Fintype.ofFinite (GaloisField p n)
    exact ∑ t : (GaloisField p n)ˣ,
      ZMod.stdAddChar
        (m * Algebra.trace (ZMod p) (GaloisField p n)
          ((t : GaloisField p n) + c / (t : GaloisField p n)))

theorem card_quadraticArtinCurve_eq_scalarSums
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p) (hn : n ≠ 0)
    (c : GaloisField p n) (hc : c ≠ 0) :
    (Nat.card (QuadraticArtinCurvePoints p c) : ℂ) =
      ∑ m : ZMod p, extensionKloostermanScalarSum p n c m := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  let : NeZero p := ⟨(show p.Prime from Fact.out).ne_zero⟩
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro htwo
    have hpdiv : p ∣ 2 :=
      (CharP.cast_eq_zero_iff (GaloisField p n) p 2).mp htwo
    have hp : p.Prime := Fact.out
    have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
    have hpne2 : p ≠ 2 := by omega
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hpdiv |>.resolve_left hp.ne_one
    exact hpne2 hpeq
  rw [Nat.card_congr (quadraticArtinCurveEquivUnitPoints p c hc h2)]
  rw [Nat.card_congr (artinUnitEquivSigmaFiber p n c)]
  rw [Nat.card_sigma]
  simp_rw [card_artinSchreierFiber p n hn]
  push_cast
  simp_rw [← sum_stdAddChar_mul p]
  rw [Finset.sum_comm]
  simp [extensionKloostermanScalarSum]

theorem eval_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (x : GaloisField p n) :
    (kloostermanCurvePolynomial p n c).eval x =
      (x ^ p - x) ^ 2 - 4 * algebraMap (ZMod p) (GaloisField p n) c := by
  simp only [kloostermanCurvePolynomial, kloostermanArtinSchreier,
    eval_sub, eval_pow, eval_X, eval_C]
  rw [map_mul]
  rw [map_ofNat]

theorem card_quadraticArtinCurve_eq_hyperelliptic
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    letI := Fintype.ofFinite (GaloisField p n)
    Nat.card (QuadraticArtinCurvePoints p
      (algebraMap (ZMod p) (GaloisField p n) c)) =
      (hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  rw [Nat.card_eq_fintype_card]
  let s := hyperellipticAffinePointFinset
    (kloostermanCurvePolynomial p n c)
  let e : QuadraticArtinCurvePoints p
      (algebraMap (ZMod p) (GaloisField p n) c) ≃ ↑s :=
    { toFun := fun z => ⟨z.1, by
        simpa [s, hyperellipticAffinePointFinset,
          eval_kloostermanCurvePolynomial] using z.2⟩
      invFun := fun z => ⟨z.1, by
        simpa [s, hyperellipticAffinePointFinset,
          eval_kloostermanCurvePolynomial] using z.2⟩
      left_inv := fun z => by rfl
      right_inv := fun z => by rfl }
  calc
    Fintype.card (QuadraticArtinCurvePoints p
        (algebraMap (ZMod p) (GaloisField p n) c)) = Fintype.card ↑s :=
      Fintype.card_congr e
    _ = s.card := Fintype.card_coe s

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.ScalarExtensionSum =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Extension-field sums and trace scaling

Connects Carlitz’s extension sums (1969) to the trace formulation used in Harcos
(2015), §3.
-/


namespace KloostermanWeil.Stepanov

open scoped BigOperators
open KloostermanWeil.Carlitz

/-- The two-coefficient Kloosterman sum over units of the chosen finite extension. -/
noncomputable def extensionKloostermanAB
    (p n : ℕ) [Fact p.Prime]
    (A B : GaloisField p n) : ℂ := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  exact ∑ u : (GaloisField p n)ˣ,
    psiExt p n
      (A * (u : GaloisField p n) + B * (u : GaloisField p n)⁻¹)

theorem scalarTraceSum_eq_extensionKloostermanAB
    (p n : ℕ) [Fact p.Prime]
    (c : GaloisField p n) (m : ZMod p) :
    extensionKloostermanScalarSum p n c m =
      extensionKloostermanAB p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m * c) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanScalarSum extensionKloostermanAB
  apply Finset.sum_congr rfl
  intro u hu
  apply congrArg ZMod.stdAddChar
  change m • (Algebra.trace (ZMod p) (GaloisField p n))
      ((u : GaloisField p n) + c / (u : GaloisField p n)) = _
  rw [← LinearMap.map_smul]
  congr 1
  simp only [Algebra.smul_def]
  field_simp

theorem Kext_eq_extensionKloostermanAB_one
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    Kext p n t =
      extensionKloostermanAB p n
        1 (algebraMap (ZMod p) (GaloisField p n) t) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  unfold Kext extensionKloostermanAB
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ)
      else psiExt p n
        (x + algebraMap (ZMod p) (GaloisField p n) t * x⁻¹)) 0]
  simp only [if_pos, zero_add]
  have hsub :
      (∑ x : {x : GaloisField p n // x ≠ 0},
        if x.1 = 0 then (0 : ℂ)
        else psiExt p n
          (x.1 + algebraMap (ZMod p) (GaloisField p n) t * x.1⁻¹)) =
      ∑ x : {x : GaloisField p n // x ≠ 0},
        psiExt p n
          (x.1 + algebraMap (ZMod p) (GaloisField p n) t * x.1⁻¹) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg x.property]
  rw [hsub]
  refine Fintype.sum_equiv unitsEquivNeZero.symm
    (fun x : {x : GaloisField p n // x ≠ 0} =>
      psiExt p n
        (x.1 + algebraMap (ZMod p) (GaloisField p n) t * x.1⁻¹))
    (fun u : (GaloisField p n)ˣ =>
      psiExt p n
        (1 * (u : GaloisField p n) +
          algebraMap (ZMod p) (GaloisField p n) t *
            (u : GaloisField p n)⁻¹)) ?_
  intro x
  simp


theorem scale_arg
    {F : Type*} [Field F] (M C U : F) (hM : M ≠ 0) :
    M * U + (M * C) * U⁻¹ =
      M * U + (M ^ 2 * C) * (M * U)⁻¹ := by
  rw [mul_inv_rev]
  have htail :
      (M ^ 2 * C) * (U⁻¹ * M⁻¹) =
        (M * C) * U⁻¹ := by
    calc
      (M ^ 2 * C) * (U⁻¹ * M⁻¹) =
          (M * M⁻¹) * ((M * C) * U⁻¹) := by
            ring
      _ = (M * C) * U⁻¹ := by
        rw [mul_inv_cancel₀ hM, one_mul]
  rw [htail]

/-- The extension Kloosterman sum written over the whole field with zero omitted. -/
noncomputable def extensionKloostermanAB0
    (p n : ℕ) [Fact p.Prime]
    (A B : GaloisField p n) : ℂ := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  exact ∑ x : GaloisField p n,
    if x = 0 then 0
    else psiExt p n (A * x + B * x⁻¹)

theorem extensionKloostermanAB_eq_AB0
    (p n : ℕ) [Fact p.Prime]
    (A B : GaloisField p n) :
    extensionKloostermanAB p n A B =
      extensionKloostermanAB0 p n A B := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanAB extensionKloostermanAB0
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ) else psiExt p n (A * x + B * x⁻¹)) 0]
  simp only [if_pos, zero_add]
  have hsub :
      (∑ x : {x : GaloisField p n // x ≠ 0},
        if x.1 = 0 then (0 : ℂ)
        else psiExt p n (A * x.1 + B * x.1⁻¹)) =
      ∑ x : {x : GaloisField p n // x ≠ 0},
        psiExt p n (A * x.1 + B * x.1⁻¹) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg x.property]
  rw [hsub]
  exact Fintype.sum_equiv unitsEquivNeZero
    (fun u : (GaloisField p n)ˣ =>
      psiExt p n
        (A * (u : GaloisField p n) + B * (u : GaloisField p n)⁻¹))
    (fun x : {x : GaloisField p n // x ≠ 0} =>
      psiExt p n (A * x.1 + B * x.1⁻¹))
    (fun _ => rfl)

theorem Kext_eq_AB0_one
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    Kext p n t =
      extensionKloostermanAB0 p n
        1 (algebraMap (ZMod p) (GaloisField p n) t) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  unfold Kext extensionKloostermanAB0
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h0 : x = 0
  · simp [h0]
  · simp [h0]

theorem extensionKloostermanAB0_scaling
    (p n : ℕ) [Fact p.Prime]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanAB0 p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m *
          algebraMap (ZMod p) (GaloisField p n) c) =
      extensionKloostermanAB0 p n
        1 (algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c)) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  let M0 : GaloisField p n :=
    algebraMap (ZMod p) (GaloisField p n) m
  have hM0 : M0 ≠ 0 := by
    intro hzero
    apply hm
    apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
    simpa [M0] using hzero
  let M : (GaloisField p n)ˣ := Units.mk0 M0 hM0
  unfold extensionKloostermanAB0
  refine Fintype.sum_equiv (Units.mulLeft M)
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ)
      else psiExt p n
        (algebraMap (ZMod p) (GaloisField p n) m * x +
          (algebraMap (ZMod p) (GaloisField p n) m *
            algebraMap (ZMod p) (GaloisField p n) c) * x⁻¹))
    (fun y : GaloisField p n =>
      if y = 0 then (0 : ℂ)
      else psiExt p n
        (1 * y +
          algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c) * y⁻¹)) ?_
  intro x
  by_cases hx : x = 0
  · subst x
    simp [M, M0]
  · have hMx : M0 * x ≠ 0 := mul_ne_zero hM0 hx
    simp only [if_neg hx]
    have hcoe : ((Units.mulLeft M) x : GaloisField p n) = M0 * x := by
      rfl
    rw [if_neg (by simpa [hcoe] using hMx)]
    apply congrArg (psiExt p n)
    change
      M0 * x +
          (M0 * algebraMap (ZMod p) (GaloisField p n) c) * x⁻¹ =
        1 * (M0 * x) +
          algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c) *
            (M0 * x)⁻¹
    rw [one_mul, map_mul, map_pow]
    exact scale_arg M0
      (algebraMap (ZMod p) (GaloisField p n) c) x hM0

theorem extensionKloostermanAB_scaling
    (p n : ℕ) [Fact p.Prime]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanAB p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m *
          algebraMap (ZMod p) (GaloisField p n) c) =
      Kext p n (m ^ 2 * c) := by
  rw [extensionKloostermanAB_eq_AB0]
  rw [Kext_eq_AB0_one]
  exact extensionKloostermanAB0_scaling p n c m hm

theorem scalarTraceSum_eq_Kext_sq
    (p n : ℕ) [Fact p.Prime]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanScalarSum p n
        (algebraMap (ZMod p) (GaloisField p n) c) m =
      Kext p n (m ^ 2 * c) := by
  rw [scalarTraceSum_eq_extensionKloostermanAB]
  exact extensionKloostermanAB_scaling p n c m hm


end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.PointCountBridge =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# From point counts to spectral sums

Connects extension Kloosterman sums and the point-count discrepancy in Harcos (2015),
equation (3).
-/


namespace KloostermanWeil.Stepanov

open scoped BigOperators
open KloostermanWeil.Carlitz

theorem Kseq_eq_Kext_of_ne_zero
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) (hn : n ≠ 0) :
    Kseq p t n = by
      letI : NeZero n := ⟨hn⟩
      exact Kext p n t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rfl

theorem scalarTraceSum_zero
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : GaloisField p n) :
    extensionKloostermanScalarSum p n c 0 =
      ((p ^ n - 1 : ℕ) : ℂ) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanScalarSum
  simp only [map_add, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_inj]
  rw [Fintype.card_units]
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n (NeZero.ne n)
  rw [hcard]

theorem errorAggregate_eq_Kext_sum
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (hn : n ≠ 0) :
    errorAggregate p n c =
      -1 +
      ∑ m : {m : ZMod p // m ≠ 0},
        (letI : NeZero n := ⟨hn⟩
         Kext p n (m.1 ^ 2 * c)) := by
  classical
  unfold errorAggregate
  apply congrArg (fun z : ℂ => -1 + z)
  apply Finset.sum_congr rfl
  intro m hm
  exact Kseq_eq_Kext_of_ne_zero p n (m.1 ^ 2 * c) hn

/-- Exact point-count bridge:
the specialized affine curve defect is literally the finite aggregate consumed
in the Stepanov argument. -/
theorem pointCountError_eq_errorAggregate
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (hn : n ≠ 0) :
    letI : NeZero n := ⟨hn⟩
    letI := Fintype.ofFinite (GaloisField p n)
    (((hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card : ℕ) : ℂ) -
        (p ^ n : ℕ) =
      errorAggregate p n c := by
  classical
  let : NeZero n := ⟨hn⟩
  let := Fintype.ofFinite (GaloisField p n)
  have hcurve :=
    card_quadraticArtinCurve_eq_scalarSums
      p n hpodd hn
      (algebraMap (ZMod p) (GaloisField p n) c)
      (by
        intro hzero
        apply hc
        apply FaithfulSMul.algebraMap_injective
          (ZMod p) (GaloisField p n)
        simpa using hzero)
  have hcard :=
    card_quadraticArtinCurve_eq_hyperelliptic p n c
  have hsplit :
      (∑ m : ZMod p,
          extensionKloostermanScalarSum p n
            (algebraMap (ZMod p) (GaloisField p n) c) m) =
        ((p ^ n - 1 : ℕ) : ℂ) +
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne
      (fun m : ZMod p =>
        extensionKloostermanScalarSum p n
          (algebraMap (ZMod p) (GaloisField p n) c) m) 0]
    rw [scalarTraceSum_zero]
    apply congrArg (fun z : ℂ => ((p ^ n - 1 : ℕ) : ℂ) + z)
    apply Finset.sum_congr rfl
    intro m hm
    exact scalarTraceSum_eq_Kext_sq p n c m.1 m.2
  have hcurveC :
      (((hyperellipticAffinePointFinset
          (kloostermanCurvePolynomial p n c)).card : ℕ) : ℂ) =
        ((p ^ n - 1 : ℕ) : ℂ) +
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c) := by
    rw [← hsplit]
    rw [← hcurve]
    exact_mod_cast hcard.symm
  rw [errorAggregate_eq_Kext_sum p n c hn]
  rw [hcurveC]
  have hp_pos : 0 < p ^ n :=
    pow_pos (show 0 < p from (show p.Prime from Fact.out).pos) _
  have hp1 : 1 ≤ p ^ n := by omega
  rw [Nat.cast_sub hp1]
  have hsum :
      (∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c)) =
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (c * m.1 ^ 2) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_comm]
  rw [hsum]
  push_cast
  ring


end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.PowerSumSpectral =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Spectral estimates from power sums

Bounds spectral roots through Newton identities and Cauchy’s root bound, following
Harcos (2015), §3 and equations (2)–(3).
-/


namespace KloostermanWeil.Stepanov

open scoped BigOperators

open Finset

noncomputable section

theorem aeval_psum_complex {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (k : ℕ) :
    MvPolynomial.aeval z (MvPolynomial.psum ι ℂ k) = ∑ i, z i ^ k := by
  simp [MvPolynomial.psum]

theorem evaluated_newton_identity {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (k : ℕ) :
    (k : ℂ) * (Finset.univ.val.map z).esymm k =
      (-1 : ℂ) ^ (k + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
          (-1 : ℂ) ^ a.1 * (Finset.univ.val.map z).esymm a.1 *
            ∑ i, z i ^ a.2 := by
  have h := congrArg (MvPolynomial.eval z)
    (MvPolynomial.mul_esymm_eq_sum ι ℂ k)
  simpa [MvPolynomial.esymm, MvPolynomial.psum,
    Finset.esymm_map_val] using h

theorem card_newton_antidiagonal (k : ℕ) :
    #{a ∈ Finset.HasAntidiagonal.antidiagonal k | a.1 < k} = k := by
  have heq : {a ∈ Finset.HasAntidiagonal.antidiagonal k | a.1 < k} =
      (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hak⟩
      exact ⟨by
        intro hae
        subst a
        simp at hak, ha⟩
    · rintro ⟨hane, ha⟩
      refine ⟨ha, ?_⟩
      have hasum : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      have hale : a.1 ≤ k := by omega
      exact lt_of_le_of_ne hale (by
        intro hae
        apply hane
        apply Prod.ext
        · exact hae
        · omega)
  rw [heq, Finset.card_erase_of_mem]
  · simp
  · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)

/-- Newton's identities bound every elementary symmetric function of the
powered family uniformly in the outer power. -/
theorem norm_esymm_power_le {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C)
    (hpower : ∀ n : ℕ, 0 < n → ‖∑ i, z i ^ n‖ ≤ C)
    (N k : ℕ) (hN : 0 < N) :
    ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ ≤ C ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk : k = 0
      · subst k
        rw [Finset.esymm_map_val]
        simp
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hnewton := evaluated_newton_identity (fun i => z i ^ N) k
      have hterm : ∀ a ∈ Finset.HasAntidiagonal.antidiagonal k, a.1 < k →
          ‖(-1 : ℂ) ^ a.1 *
              (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                ∑ i, (z i ^ N) ^ a.2‖ ≤ C ^ k := by
        intro a ha hak
        have hasum : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        have ha2 : 0 < a.2 := by omega
        have hpow : ‖∑ i, z i ^ (N * a.2)‖ ≤ C :=
          hpower (N * a.2) (Nat.mul_pos hN ha2)
        have hesymm := ih a.1 hak
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        rw [show (∑ i, (z i ^ N) ^ a.2) = ∑ i, z i ^ (N * a.2) by
          apply Finset.sum_congr rfl
          intro i _
          rw [← pow_mul]]
        calc
          ‖(Finset.univ.val.map fun i => z i ^ N).esymm a.1‖ *
              ‖∑ i, z i ^ (N * a.2)‖
              ≤ C ^ a.1 * C := mul_le_mul hesymm hpow (norm_nonneg _) (by positivity)
          _ = C ^ (a.1 + 1) := by rw [pow_succ]
          _ ≤ C ^ k := by
            exact pow_le_pow_right₀ hC (by omega)
      have hsum :
          ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1 : ℂ) ^ a.1 *
                (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                  ∑ i, (z i ^ N) ^ a.2‖ ≤ k * C ^ k := by
        calc
          ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1 : ℂ) ^ a.1 *
                (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                  ∑ i, (z i ^ N) ^ a.2‖
              ≤ ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  ‖(-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by
                exact norm_sum_le _ _
          _ ≤ ∑ _a ∈ Finset.HasAntidiagonal.antidiagonal k with _a.1 < k, C ^ k := by
                exact Finset.sum_le_sum fun a ha => hterm a
                  (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
          _ = k * C ^ k := by
                simp [card_newton_antidiagonal]
      have hleft :
          (k : ℝ) * ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ ≤
            k * C ^ k := by
        calc
          (k : ℝ) * ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ =
              ‖(k : ℂ) * (Finset.univ.val.map fun i => z i ^ N).esymm k‖ := by
                simp
          _ = ‖(-1 : ℂ) ^ (k + 1) *
                ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  (-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by rw [hnewton]
          _ = ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  (-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by simp
          _ ≤ k * C ^ k := hsum
      have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
      nlinarith

/-- A finite complex family with uniformly bounded positive power sums lies
in the closed unit disk. -/
theorem norm_le_one_of_power_sums_bounded {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C)
    (hpower : ∀ n : ℕ, 0 < n → ‖∑ i, z i ^ n‖ ≤ C)
    (i : ι) : ‖z i‖ ≤ 1 := by
  let d := Fintype.card ι
  have hCnonneg : 0 ≤ C := zero_le_one.trans hC
  have hpowered : ∀ N : ℕ, 0 < N → ‖z i‖ ^ N < C ^ d + 1 := by
    intro N hN
    let pN : Polynomial ℂ :=
      ∏ j : ι, (Polynomial.X - Polynomial.C (z j ^ N))
    have hpNmonic : pN.Monic := by
      simpa [pN] using
        Polynomial.monic_prod_X_sub_C (fun j => z j ^ N) Finset.univ
    have hpNne : pN ≠ 0 := hpNmonic.ne_zero
    have hpNdegree : pN.natDegree = d := by
      simpa [pN, d] using
        (Polynomial.natDegree_finsetProd_X_sub_C_eq_card
          (R := ℂ) Finset.univ (fun j : ι => z j ^ N))
    have hroot : pN.IsRoot (z i ^ N) := by
      rw [Polynomial.IsRoot.def]
      rw [show pN = ∏ j : ι,
        (Polynomial.X - Polynomial.C (z j ^ N)) by rfl]
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    have hcoeff : ∀ k ∈ Finset.range pN.natDegree,
        ‖pN.coeff k‖₊ ≤ ⟨C ^ d, pow_nonneg hCnonneg d⟩ := by
      intro k hk
      have hkd : k < d := by simpa [hpNdegree] using hk
      have hkcard : k ≤
          (Finset.univ.val.map fun j : ι => z j ^ N).card := by
        simpa using hkd.le
      have hvieta : pN.coeff k =
          (-1 : ℂ) ^ (Fintype.card ι - k) *
            (Finset.univ.val.map fun j => z j ^ N).esymm
              (Fintype.card ι - k) := by
        simpa [pN] using
          (Multiset.prod_X_sub_C_coeff
            (Finset.univ.val.map fun j => z j ^ N) hkcard)
      rw [hvieta]
      simp only [nnnorm_mul, nnnorm_pow, nnnorm_neg, nnnorm_one, one_pow, one_mul]
      exact_mod_cast (calc
          ‖(Finset.univ.val.map fun j => z j ^ N).esymm
                (Fintype.card ι - k)‖
              ≤ C ^ (Fintype.card ι - k) :=
                norm_esymm_power_le z C hC hpower N _ hN
          _ ≤ C ^ d := pow_le_pow_right₀ hC (by simp [d]))
    have hcauchy : pN.cauchyBound ≤
        1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ := by
      rw [Polynomial.cauchyBound, hpNmonic.leadingCoeff, nnnorm_one, div_one]
      simpa [add_comm] using add_le_add_right (Finset.sup_le hcoeff) 1
    have hrootBound := Polynomial.IsRoot.norm_lt_cauchyBound hpNne hroot
    have hnormpow : ‖z i ^ N‖₊ <
        1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ := hrootBound.trans_le hcauchy
    have hnormpowR :
        (‖z i ^ N‖₊ : ℝ) <
          ((1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ : NNReal) : ℝ) :=
      (NNReal.coe_lt_coe).2 hnormpow
    change ‖z i ^ N‖ < 1 + C ^ d at hnormpowR
    simpa [norm_pow, add_comm] using hnormpowR
  by_contra hi
  have hi1 : 1 < ‖z i‖ := lt_of_not_ge hi
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C ^ d + 1) hi1
  have hNpos : 0 < N := by
    by_contra hNzero
    have : N = 0 := Nat.eq_zero_of_not_pos hNzero
    subst N
    simp only [pow_zero] at hN
    nlinarith [pow_nonneg hCnonneg d]
  exact (hpowered N hNpos).asymm hN

/-- It is enough that the power-sum bound hold from one exponent onward. -/
theorem norm_le_one_of_power_sums_eventually {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C) (n₀ : ℕ)
    (hpower : ∀ n : ℕ, n₀ ≤ n → ‖∑ i, z i ^ n‖ ≤ C)
    (i : ι) : ‖z i‖ ≤ 1 := by
  let K := n₀ + 1
  have hK : 0 < K := by simp [K]
  have hpowK : ‖z i ^ K‖ ≤ 1 :=
    norm_le_one_of_power_sums_bounded (fun j => z j ^ K) C hC (by
      intro n hn
      rw [show (∑ j, (z j ^ K) ^ n) = ∑ j, z j ^ (K * n) by
        apply Finset.sum_congr rfl
        intro j _
        rw [← pow_mul]]
      apply hpower
      have : K ≤ K * n := by
        nth_rewrite 1 [← mul_one K]
        exact Nat.mul_le_mul_left K hn
      exact n₀.le_succ.trans this) i
  rw [norm_pow] at hpowK
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hK.ne').mp hpowK

/-- Radius-scaled version of the eventual finite power-sum criterion. -/
theorem norm_le_radius_of_power_sums_eventually {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (r C : ℝ) (hr : 0 < r) (hC : 1 ≤ C) (n₀ : ℕ)
    (hpower : ∀ n : ℕ, n₀ ≤ n → ‖∑ i, z i ^ n‖ ≤ C * r ^ n)
    (i : ι) : ‖z i‖ ≤ r := by
  let w : ι → ℂ := fun j => z j / (r : ℂ)
  have hw : ‖w i‖ ≤ 1 := norm_le_one_of_power_sums_eventually w C hC n₀ (by
    intro n hn
    have hrpow : 0 < r ^ n := pow_pos hr n
    rw [show (∑ j, w j ^ n) = (∑ j, z j ^ n) / (r : ℂ) ^ n by
      simp only [w, div_pow, Finset.sum_div]]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_le_iff₀ hrpow).2 (hpower n hn)) i
  rw [show w i = z i / (r : ℂ) by rfl, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr] at hw
  exact (div_le_one hr).mp hw

end

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.SpectralBound =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# From point counts to the spectral circle

Combines the Carlitz recurrence with Stepanov point-count estimates to bound the two
spectral roots; compare Harcos (2015), §3, equations (2)–(3).
-/


namespace KloostermanWeil.Stepanov

open scoped BigOperators
open KloostermanWeil.Carlitz

/-- Index the two spectral roots for each nonzero scalar in the base field. -/
abbrev CarlitzRootIndex (p : ℕ) :=
  {m : ZMod p // m ≠ 0} × Bool

/-- The selected spectral root for parameter `m²c`, squared and divided by `p`. -/
noncomputable def normalizedCarlitzSquaredRoot
    (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (x : CarlitzRootIndex p) : ℂ :=
  let t := x.1.1 ^ 2 * c
  let root := if x.2 then carlitzAlpha p t else carlitzBeta p t
  root ^ 2 / (p : ℂ)

theorem natSqrt_even_primePower (p n : ℕ) :
    Nat.sqrt (p ^ (2 * n)) = p ^ n := by
  rw [show p ^ (2 * n) = (p ^ n) ^ 2 by
    rw [← pow_mul]
    congr 1
    omega]
  exact Nat.sqrt_eq' _

theorem eventually_kloostermanCurve_large
    (p : ℕ) [Fact p.Prime] :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      100 * (2 * p + 1) * (Nat.sqrt (p ^ (2 * n)) + 1) <
        p ^ (2 * n) := by
  have hp1 : 1 < p := (show p.Prime from Fact.out).one_lt
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (200 * (2 * p + 1)) hp1
  refine ⟨n₀, fun n hn => ?_⟩
  rw [natSqrt_even_primePower]
  have hpowmono : p ^ n₀ ≤ p ^ n := Nat.pow_le_pow_right
    (show 0 < p from (show p.Prime from Fact.out).pos) hn
  have hconst : 200 * (2 * p + 1) < p ^ n := hn₀.trans_le hpowmono
  have hpownz : 0 < p ^ n := pow_pos
    (show 0 < p from (show p.Prime from Fact.out).pos) n
  have hone : 1 ≤ p ^ n := hpownz
  calc
    100 * (2 * p + 1) * (p ^ n + 1)
        ≤ 200 * (2 * p + 1) * p ^ n := by nlinarith
    _ < p ^ n * p ^ n := Nat.mul_lt_mul_of_pos_right hconst hpownz
    _ = p ^ (2 * n) := by rw [← pow_add]; congr 1; omega

theorem sum_normalizedCarlitzSquaredRoot_pow
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    ∑ x : CarlitzRootIndex p,
        normalizedCarlitzSquaredRoot p c x ^ n =
      (∑ m : {m : ZMod p // m ≠ 0},
        (carlitzAlpha p (m.1 ^ 2 * c) ^ (2 * n) +
          carlitzBeta p (m.1 ^ 2 * c) ^ (2 * n))) /
        (p : ℂ) ^ n := by
  rw [Fintype.sum_prod_type]
  simp only [normalizedCarlitzSquaredRoot, Fintype.sum_bool,
    if_pos, Bool.false_eq_true, ite_false, div_pow, ← pow_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  rw [add_div]

theorem rootPowerSum_eq_neg_errorAggregate_sub_one
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0)
    (hn : n ≠ 0) :
    (∑ m : {m : ZMod p // m ≠ 0},
      (carlitzAlpha p (m.1 ^ 2 * c) ^ n +
        carlitzBeta p (m.1 ^ 2 * c) ^ n)) =
      - errorAggregate p n c - 1 := by
  rw [errorAggregate_eq_Kext_sum p n c hn]
  have hs :
      (∑ m : {m : ZMod p // m ≠ 0},
        (let : NeZero n := ⟨hn⟩
         Kext p n (m.1 ^ 2 * c))) =
      ∑ m : {m : ZMod p // m ≠ 0},
        -(carlitzAlpha p (m.1 ^ 2 * c) ^ n +
          carlitzBeta p (m.1 ^ 2 * c) ^ n) := by
    apply Finset.sum_congr rfl
    intro m hm
    have ht : m.1 ^ 2 * c ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 m.2) hc
    exact Kext_eq_neg_root_power_sum_pos p n ht hn
  rw [hs]
  rw [Finset.sum_neg_distrib]
  ring

theorem norm_natCast_sub_natCast_eq_intAbs (a b : ℕ) :
    ‖(a : ℂ) - (b : ℂ)‖ =
      ((|(a : ℤ) - (b : ℤ)| : ℤ) : ℝ) := by
  change ‖((a : ℤ) : ℂ) - ((b : ℤ) : ℂ)‖ = _
  rw [← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs]

theorem normalizedCarlitzSquaredRoot_powerSum_eventually
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ‖∑ x : CarlitzRootIndex p,
          normalizedCarlitzSquaredRoot p c x ^ n‖ ≤
        (160 * (2 * p + 1) + 2 : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := eventually_kloostermanCurve_large p
  refine ⟨max n₁ 1, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := (le_max_right n₁ 1).trans hn
  have hlarge := hn₁ n hn1
  let := Fintype.ofFinite (GaloisField p (2 * n))
  have hcurve := kloostermanCurve_defect_high_extension
    p (2 * n) hpodd c hc (by omega) hlarge
  have hpoint := pointCountError_eq_errorAggregate
    p (2 * n) hpodd c hc (by omega)
  let q := p ^ (2 * n)
  let card := (hyperellipticAffinePointFinset
    (kloostermanCurvePolynomial p (2 * n) c)).card
  let S : ℂ := ∑ m : {m : ZMod p // m ≠ 0},
    (carlitzAlpha p (m.1 ^ 2 * c) ^ (2 * n) +
      carlitzBeta p (m.1 ^ 2 * c) ^ (2 * n))
  have hS : S = (q : ℂ) - (card : ℂ) - 1 := by
    have hroot :=
      rootPowerSum_eq_neg_errorAggregate_sub_one p (2 * n) c hc (by omega)
    dsimp [S, q, card] at hroot ⊢
    rw [← hpoint] at hroot
    linear_combination hroot
  have hcurve' : |(card : ℤ) - (q : ℤ)| <
      (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) := by
    simpa [card, q, natSqrt_even_primePower] using hcurve
  have hcurveR : ((|(card : ℤ) - (q : ℤ)| : ℤ) : ℝ) <
      (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) := by
    exact_mod_cast hcurve'
  rw [Int.cast_abs, Int.cast_sub] at hcurveR
  push_cast at hcurveR
  have hSnorm : ‖S‖ ≤
      (160 * (2 * p + 1) + 2 : ℝ) * p ^ n := by
    rw [hS]
    apply le_of_lt
    calc
      ‖(q : ℂ) - (card : ℂ) - 1‖
          ≤ ‖(q : ℂ) - (card : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ((|(q : ℤ) - (card : ℤ)| : ℤ) : ℝ) + 1 := by
        rw [norm_natCast_sub_natCast_eq_intAbs]
        simp
      _ = ((|(card : ℤ) - (q : ℤ)| : ℤ) : ℝ) + 1 := by
        rw [abs_sub_comm]
      _ < (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) + 1 := by
        push_cast
        nlinarith [hcurveR]
      _ ≤ (160 * (2 * p + 1) + 2 : ℝ) * p ^ n := by
        have hpown : (1 : ℝ) ≤ p ^ n := by
          exact_mod_cast (show 1 ≤ p ^ n from
            Nat.one_le_pow n p (show 0 < p from
              (show p.Prime from Fact.out).pos))
        push_cast
        nlinarith
  rw [sum_normalizedCarlitzSquaredRoot_pow]
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hpownpos : (0 : ℝ) < (p : ℝ) ^ n := by
    exact pow_pos (by exact_mod_cast
      (show 0 < p from (show p.Prime from Fact.out).pos)) n
  exact (div_le_iff₀ hpownpos).2 hSnorm

theorem normalizedCarlitzSquaredRoot_norm_le_one
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (x : CarlitzRootIndex p) :
    ‖normalizedCarlitzSquaredRoot p c x‖ ≤ 1 := by
  obtain ⟨n₀, hpower⟩ :=
    normalizedCarlitzSquaredRoot_powerSum_eventually p hpodd c hc
  apply norm_le_one_of_power_sums_eventually
    (normalizedCarlitzSquaredRoot p c)
    (160 * (2 * p + 1) + 2 : ℝ)
    (by
      have hp0 : (0 : ℝ) ≤ p := by positivity
      nlinarith)
    n₀ hpower x

theorem carlitzAlpha_norm_sq_le_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzAlpha p (m.1 ^ 2 * c)‖ ^ 2 ≤ p := by
  have h := normalizedCarlitzSquaredRoot_norm_le_one
    p hpodd c hc (m, true)
  change ‖carlitzAlpha p (m.1 ^ 2 * c) ^ 2 / (p : ℂ)‖ ≤ 1 at h
  rw [norm_div, norm_pow, Complex.norm_natCast] at h
  exact (div_le_one (by exact_mod_cast
    (show 0 < p from (show p.Prime from Fact.out).pos))).mp h

theorem carlitzBeta_norm_sq_le_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzBeta p (m.1 ^ 2 * c)‖ ^ 2 ≤ p := by
  have h := normalizedCarlitzSquaredRoot_norm_le_one
    p hpodd c hc (m, false)
  change ‖carlitzBeta p (m.1 ^ 2 * c) ^ 2 / (p : ℂ)‖ ≤ 1 at h
  rw [norm_div, norm_pow, Complex.norm_natCast] at h
  exact (div_le_one (by exact_mod_cast
    (show 0 < p from (show p.Prime from Fact.out).pos))).mp h


end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.PrimeWeil =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# The prime Kloosterman bound

Combines the spectral and point-count arguments to prove Weil’s bound (1948),
following Harcos (2015), Theorem 1, for odd primes. The case `p=2` is proved
separately.
-/


namespace KloostermanWeil.Stepanov

open KloostermanWeil.Carlitz
open KloostermanWeil

theorem carlitzAlpha_norm_eq_sqrt_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzAlpha p (m.1 ^ 2 * c)‖ = Real.sqrt p := by
  let A := carlitzAlpha p (m.1 ^ 2 * c)
  let B := carlitzBeta p (m.1 ^ 2 * c)
  have hAsq : ‖A‖ ^ 2 ≤ (p : ℝ) :=
    carlitzAlpha_norm_sq_le_prime p hpodd c hc m
  have hBsq : ‖B‖ ^ 2 ≤ (p : ℝ) :=
    carlitzBeta_norm_sq_le_prime p hpodd c hc m
  have hpR : (0 : ℝ) < p := by
    exact_mod_cast (show 0 < p from (show p.Prime from Fact.out).pos)
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = p :=
    Real.sq_sqrt hpR.le
  have hA : ‖A‖ ≤ Real.sqrt p :=
    (sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mp (by
      rw [hsqrtSq]
      exact hAsq)
  have hB : ‖B‖ ≤ Real.sqrt p :=
    (sq_le_sq₀ (norm_nonneg B) (Real.sqrt_nonneg _)).mp (by
      rw [hsqrtSq]
      exact hBsq)
  have ht : m.1 ^ 2 * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 m.2) hc
  have hAB : ‖A‖ * ‖B‖ = (p : ℝ) := by
    rw [← norm_mul]
    simpa [A, B] using congrArg norm
      (carlitzAlpha_mul_beta p ht)
  have hp_le : (p : ℝ) ≤ ‖A‖ * Real.sqrt p := by
    calc
      (p : ℝ) = ‖A‖ * ‖B‖ := hAB.symm
      _ ≤ ‖A‖ * Real.sqrt p :=
        mul_le_mul_of_nonneg_left hB (norm_nonneg A)
  have hsqrt_le : Real.sqrt p ≤ ‖A‖ := by
    have hmul :
        Real.sqrt p * Real.sqrt p ≤ ‖A‖ * Real.sqrt p := by
      rw [show Real.sqrt p * Real.sqrt p = (p : ℝ) by
        rw [← pow_two]
        exact hsqrtSq]
      exact hp_le
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.2 hpR)
  exact le_antisymm hA hsqrt_le

theorem carlitzBeta_norm_eq_sqrt_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzBeta p (m.1 ^ 2 * c)‖ = Real.sqrt p := by
  let A := carlitzAlpha p (m.1 ^ 2 * c)
  let B := carlitzBeta p (m.1 ^ 2 * c)
  have hA := carlitzAlpha_norm_eq_sqrt_prime p hpodd c hc m
  have ht : m.1 ^ 2 * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 m.2) hc
  have hAB : ‖A‖ * ‖B‖ = (p : ℝ) := by
    rw [← norm_mul]
    simpa [A, B] using congrArg norm
      (carlitzAlpha_mul_beta p ht)
  have hsqrtpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by
    exact_mod_cast (show 0 < p from (show p.Prime from Fact.out).pos))
  rw [show ‖A‖ = Real.sqrt p by simpa [A] using hA] at hAB
  have hsqrtSq : Real.sqrt (p : ℝ) * Real.sqrt p = p := by
    rw [← pow_two]
    exact Real.sq_sqrt (by
      exact_mod_cast (show 0 ≤ p from Nat.zero_le p))
  apply (mul_left_cancel₀ hsqrtpos.ne')
  rw [hAB, hsqrtSq]

theorem oneParameterPrimeWeil_odd
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (a : ZMod p) (ha : a ≠ 0) :
    ‖kloostermanSumPrime p a 1‖ ≤ 2 * Real.sqrt p := by
  let m : {m : ZMod p // m ≠ 0} := ⟨1, one_ne_zero⟩
  have hA := carlitzAlpha_norm_eq_sqrt_prime p hpodd a ha m
  have hB := carlitzBeta_norm_eq_sqrt_prime p hpodd a ha m
  have hadd := carlitzAlpha_add_beta p ha
  have hk : Kext p 1 a =
      -(carlitzAlpha p a + carlitzBeta p a) := by
    have hneg := congrArg Neg.neg hadd
    simpa using hneg.symm
  rw [← Kext_one_eq_kloostermanSumPrime]
  rw [hk]
  rw [norm_neg]
  calc
    ‖carlitzAlpha p a + carlitzBeta p a‖
        ≤ ‖carlitzAlpha p a‖ + ‖carlitzBeta p a‖ := norm_add_le _ _
    _ = 2 * Real.sqrt p := by
      have hsum :
          ‖carlitzAlpha p a‖ + ‖carlitzBeta p a‖ =
            Real.sqrt p + Real.sqrt p := by
        simpa [m] using congrArg₂ (fun x y : ℝ => x + y) hA hB
      rw [hsum]
      ring

theorem oneParameterPrimeWeil_two
    (a : ZMod 2) :
    ‖kloostermanSumPrime 2 a 1‖ ≤ 2 * Real.sqrt 2 := by
  unfold kloostermanSumPrime
  calc
    ‖∑ x : ZMod 2,
        if x = 0 then 0 else
          ZMod.stdAddChar (1 * x + a * x⁻¹)‖
        ≤ ∑ x : ZMod 2,
            ‖if x = 0 then (0 : ℂ) else
              ZMod.stdAddChar (1 * x + a * x⁻¹)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod 2, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases h0 : x = 0
      · simp [h0]
      · simp [h0]
    _ = 2 := by norm_num [ZMod.card]
    _ ≤ 2 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg (2 : ℝ)]

/-- One-parameter prime Kloosterman–Weil bound, including characteristic two. -/
theorem oneParameterPrimeWeil_proved :
    OneParameterPrimeWeil := by
  intro p hp a ha
  rcases (show p.Prime from Fact.out).eq_two_or_odd' with rfl | hpodd
  · exact oneParameterPrimeWeil_two a
  · exact oneParameterPrimeWeil_odd p hpodd a ha


end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.PrimeWeilBridge =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Prime-bound normalization

Transfers the proved prime estimate to the coefficient convention of Harcos (2015),
equation (1), and Weil’s classical statement.
-/


namespace KloostermanWeil.Stepanov

open KloostermanWeil

/-- Prime nondegenerate Weil bound proved using the Stepanov–Carlitz route. -/
theorem primeNondegenerateWeil_proved :
    PrimeNondegenerateWeil :=
  (primeNondegenerateWeil_iff_oneParameter).2
    oneParameterPrimeWeil_proved

/-- The classical Weil statement follows from the normalization equivalence. -/
theorem weil1948PrimeKloostermanBound_proved :
    Weil1948PrimeKloostermanBound :=
  (primeNondegenerateWeil_iff_weil1948).1
    primeNondegenerateWeil_proved


end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Weil.PrimeKloosterman =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# The public prime estimate

Exports Weil’s classical bound and the equivalent coefficient ordering used in Harcos
(2015), Theorem 1.
-/


namespace KloostermanWeil

/-- Prime nondegenerate Kloosterman–Weil bound via the Stepanov–Carlitz development. -/
theorem prime_bound : PrimeNondegenerateWeil :=
  KloostermanWeil.Stepanov.primeNondegenerateWeil_proved

/-- Conventional Weil (1948) coefficient order and normalization. -/
theorem weil1948_bound : Weil1948PrimeKloostermanBound :=
  primeNondegenerateWeil_iff_weil1948.mp prime_bound

end KloostermanWeil

end

-- ===== KloostermanWeil: Completion =====
section
namespace KloostermanWeil

theorem kloostermanSumPrime_le_two_sqrt_of_not_both_zero
    (hWeil : PrimeNondegenerateWeil)
    (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hnot : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSumPrime p a b‖ ≤ 2 * Real.sqrt p := by
  have hp1 : (1 : ℝ) ≤ p := by
    exact_mod_cast (Fact.out : p.Prime).one_le
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := (Real.one_le_sqrt).2 hp1
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := hnot.resolve_left (by simp)
    rw [kloostermanSumPrime_zero_left p b hb]
    norm_num
    nlinarith
  · by_cases hb : b = 0
    · subst b
      rw [kloostermanSumPrime_zero_right p a ha]
      norm_num
      nlinarith
    · exact hWeil p a b ha hb

end KloostermanWeil
end

namespace Brennan
theorem weil_bound (q : ℕ) [Fact q.Prime] : KW q := fun a b h =>
  KloostermanWeil.kloostermanSumPrime_le_two_sqrt_of_not_both_zero
    KloostermanWeil.prime_bound q a b h
end Brennan

/-! ## Cauchy–Schwarz estimates for interval convolutions -/

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

def spike (n : ℕ) (a : ℕ → ZMod q) (r : ℕ → ℂ) (t : ZMod q) : ℂ :=
  ∑ i ∈ range n, ZMod.stdAddChar (-(a i*t)) * r i

lemma gram (x y : ZMod q) (z w : ℂ) :
    (∑ t : ZMod q, (ZMod.stdAddChar (-(x*t))*z) *
      starRingEnd ℂ (ZMod.stdAddChar (-(y*t))*w)) =
    (if y=x then (q:ℂ) else 0) * (z * starRingEnd ℂ w) := by
  have h (t : ZMod q) :
      (ZMod.stdAddChar (-(x*t))*z) * starRingEnd ℂ (ZMod.stdAddChar (-(y*t))*w) =
        ZMod.stdAddChar ((y-x)*t) * (z * starRingEnd ℂ w) := by
    rw [map_mul, ← AddChar.map_neg_eq_conj, neg_neg, mul_mul_mul_comm,
        ← AddChar.map_add_eq_mul, sub_mul, sub_eq_neg_add]
  simp only [h, ←sum_mul, orthog, sub_eq_zero]

lemma spike_squared {n : ℕ} {a : ℕ → ZMod q} {r : ℕ → ℂ}
    (ha : Set.InjOn a ↑(range n)) (hr : ∀ i, ‖r i‖ = 1) :
    ∑ t, ‖spike n a r t‖^2 = (q:ℝ)*n := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ←Complex.mul_conj]
  simp only [spike,map_sum, sum_mul_sum]
  rw [sum_comm]
  have aux (i : ℕ) (hi : i ∈ range n) :
      ∑ j ∈ range n, ((if a j=a i then (q:ℂ) else 0) *
        (r i * starRingEnd ℂ (r j))) = q := by
    rw [sum_eq_single_of_mem i hi]
    · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr]
    · intro j hj hji
      simp [show a j ≠ a i from fun h => hji (ha hj hi h)]
  calc
    _ = ∑ _i ∈ range n, (q:ℂ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      simp only [gram]
      exact aux i hi
    _ = _ := by simp [mul_comm]

def rect (n m : ℕ) (a b : ℕ → ZMod q) (x : ZMod q) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range m, if a i+b j=x then 1 else 0

def window (n m : ℕ) (a b : ℕ → ZMod q) (x : ZMod q) : ℝ := rect n m a b x/n

lemma rect_apply (n m : ℕ) (a b : ℕ → ZMod q) (f : ZMod q → ℝ) :
    (∑ x, rect n m a b x*f x) = ∑ i ∈ range n, ∑ j ∈ range m, f (a i+b j) := by
  simp only [rect, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp

lemma dft_window {n m : ℕ} {a b : ℕ → ZMod q} {f : ZMod q → ℂ} {r s : ℕ → ℂ}
    (hf : ∀ i ∈ range n, ∀ j ∈ range m, f (a i+b j) = r i*s j) (t : ZMod q) :
    ZMod.dft (fun x => (window n m a b x:ℂ)*f x) t =
      (spike n a r t * spike m b s t)/(n:ℂ) := by
  rw [ZMod.dft_apply]
  simp only [window, Complex.ofReal_div,Complex.ofReal_natCast,smul_eq_mul,
    div_mul_eq_mul_div, mul_div_assoc',←sum_div]
  congr 1
  rw [spike,spike,sum_mul_sum]
  simp only [rect,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_one,
    Complex.ofReal_zero, sum_mul, mul_sum, ite_mul, one_mul, zero_mul,
    mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp only [sum_ite_eq, mem_univ, if_true, hf i hi j hj,add_mul,neg_add,
    AddChar.map_add_eq_mul]
  ring

lemma spec_window {n m : ℕ} {a b : ℕ → ZMod q} {f : ZMod q → ℂ} {r s : ℕ → ℂ}
    (hn : 0<n) (ha : Set.InjOn a ↑(range n)) (hb : Set.InjOn b ↑(range m))
    (hr : ∀ i, ‖r i‖ = 1) (hs : ∀ i, ‖s i‖ = 1)
    (hf : ∀ i ∈ range n, ∀ j ∈ range m, f (a i+b j) = r i*s j) :
    spec (fun x => (window n m a b x:ℂ)*f x)/q ≤ Real.sqrt ((m:ℝ)/n) := by
  have hq : (0:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun t => ‖spike n a r t‖) (fun t => ‖spike m b s t‖)
  rw [spike_squared ha hr, spike_squared hb hs, Real.sqrt_mul hq.le, Real.sqrt_mul hq.le,
      mul_mul_mul_comm, Real.mul_self_sqrt hq.le] at h
  simp only [spec, dft_window hf, norm_div, norm_mul, Complex.norm_natCast, ←sum_div]
  rw [div_le_iff₀ hq, div_le_iff₀ hn']
  refine h.trans_eq ?_
  rw [Real.sqrt_div (by positivity)]
  field_simp
  rw [Real.sq_sqrt hn'.le]
  ring

end
end Brennan

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

def ht (q : ℕ) := (2*q+10)/11
def len (q : ℕ) := q - ht q

lemma ht_pos : 0 < ht q := by
  have := (Fact.out : q.Prime).two_le
  unfold ht
  omega

lemma ht_len : ht q + len q = q := by
  have := (Fact.out : q.Prime).two_le
  unfold len ht
  omega

lemma len_pos : 0 < len q := by
  have := (Fact.out : q.Prime).two_le
  unfold len ht
  omega

def wt (x : ZMod q) : ℝ :=
  window (ht q) (len q) (fun i => ↑(i+1)) (fun j => ↑j) x

lemma window_nonneg (n m : ℕ) (a b : ℕ → ZMod q) (x : ZMod q) :
    0 ≤ window n m a b x := by
  unfold window rect
  positivity

lemma wt_nonneg (x : ZMod q) : 0 ≤ wt x := window_nonneg _ _ _ _ _

lemma window_mass {n : ℕ} (hn : 0<n) (m : ℕ) (a b : ℕ → ZMod q) :
    (∑ x, window n m a b x) = m := by
  have h := rect_apply n m a b (fun _ => 1)
  simp only [mul_one,sum_const,card_range,nsmul_eq_mul] at h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [window,←sum_div,h]
  field_simp

lemma wt_sum : ∑ x : ZMod q, wt x = len q := window_mass ht_pos _ _ _

lemma cast_inj {n : ℕ} (hn : n ≤ q) :
    Set.InjOn (fun i : ℕ => (i:ZMod q)) ↑(range n) := by
  intro i hi j hj he
  have h := congrArg ZMod.val he
  simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hn),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hn)] using h

lemma wt_val {i j : ℕ} (hi : i ∈ range (ht q)) (hj : j ∈ range (len q)) :
    ((↑(i+1) + ↑j : ZMod q)).val = i+1+j := by
  rw [←Nat.cast_add]
  exact ZMod.val_natCast_of_lt (by
    have := @ht_len q _
    simp only [mem_range] at hi hj
    omega)

lemma wt_spec {z : ℂ} (hz : ‖z‖ = 1) :
    spec (fun x : ZMod q => (wt x:ℂ) * z^x.val)/q ≤
      Real.sqrt ((len q:ℝ)/ht q) := by
  have h := @ht_len q _
  refine spec_window (q:=q) (n:=ht q) (m:=len q) (f:=fun x => z^x.val) (a := fun i => ↑(i+1)) (b := fun j => ↑j) (r := fun i => z^(i+1))
      (s := fun j => z^j) ht_pos ?_ (cast_inj (q:=q) (n:=len q) (by omega)) ?_ ?_ ?_
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hh := congrArg ZMod.val he
    simp only [ZMod.val_natCast_of_lt (show i+1<q by have := @len_pos q _; omega),
      ZMod.val_natCast_of_lt (show j+1<q by have := @len_pos q _; omega)] at hh
    omega
  · intro i; simp [norm_pow,hz]
  · intro i; simp [norm_pow,hz]
  · intro i hi j hj
    rw [wt_val hi hj,pow_add]

lemma rect_row_le {m : ℕ} {b : ℕ → ZMod q} (hb : Set.InjOn b ↑(range m))
    (c x : ZMod q) :
    (∑ j ∈ range m, if c+b j=x then (1:ℝ) else 0) ≤ 1 := by
  by_cases h : ∃ j ∈ range m, c+b j=x
  · obtain ⟨j,hj,hx⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · simp [hx]
    · intro l hl hne
      exact if_neg fun he => hne (hb hl hj (add_left_cancel (he.trans hx.symm)))
  · exact (sum_nonpos fun j hj => by
      rw [if_neg (fun he => h ⟨j,hj,he⟩)]).trans zero_le_one

lemma wt_bound (x : ZMod q) : wt x * ht q ≤ min (ht q:ℝ) x.val := by
  have hh : (ht q:ℝ) ≠ 0 := by exact_mod_cast (ht_pos (q:=q)).ne'
  rw [wt,window,div_mul_cancel₀ _ hh]
  have hl : len q ≤ q := Nat.sub_le _ _
  have hrow := rect_row_le (cast_inj hl)
  let f := fun i : ℕ => ∑ j ∈ range (len q), if (↑(i+1)+↑j:ZMod q)=x then (1:ℝ) else 0
  have e : rect (ht q) (len q) (fun i => ↑(i+1)) (fun j => ↑j) x =
      ∑ i ∈ range (min (ht q) x.val), f i := by
    symm
    refine sum_subset (range_mono (min_le_left _ _)) ?_
    intro i hi ho
    rw [mem_range] at ho
    refine sum_eq_zero fun j hj => if_neg fun he => ?_
    have hv := wt_val hi hj
    rw [he] at hv
    have := mem_range.mp hi
    omega
  rw [e,←Nat.cast_min]
  calc
    _ ≤ ∑ _i ∈ range (min (ht q) x.val), (1:ℝ) := sum_le_sum fun i _ => hrow _ _
    _ = _ := by simp

lemma wt_le_one (x : ZMod q) : wt x ≤ 1 := by
  have hh : 0 < (ht q:ℝ) := by exact_mod_cast (ht_pos (q:=q))
  apply le_of_mul_le_mul_right _ hh
  rw [one_mul]
  exact (wt_bound x).trans (min_le_left _ _)

lemma wt_half (x : ZMod q) (hx : 11*x.val ≤ q) : wt x ≤ 1/2 := by
  have hh : 0 < (ht q:ℝ) := by exact_mod_cast (ht_pos (q:=q))
  apply le_of_mul_le_mul_right _ hh
  refine (wt_bound x).trans ((min_le_right _ _).trans ?_)
  have h : 2*(x.val:ℝ) ≤ ht q := by exact_mod_cast (show 2*x.val ≤ ht q by unfold ht;omega)
  linarith

end
end Brennan

/-! ## Uniform phase twists and the small-prime sieve -/

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

abbrev Signal := ℕ × ℕ → ℝ

def coord (b : Bool) (t : ℕ × ℕ) := if b then t.1 else t.2
def dv (d n : ℕ) : ℝ := if d ∣ n then 1 else 0
def cut (b : Bool) (d : ℕ) : Signal := fun t => dv d (coord b t)
def centered (b : Bool) (p r : ℕ) : Signal :=
  cut b (p*r) - ((p:ℝ)⁻¹ • cut b r)
def sift (p : ℕ) : Signal :=
  1 - cut true (p*p) - cut false (p*p) - cut true p * cut false p +
    cut true (p*p)*cut false p + cut true p*cut false (p*p)

def coords (t : ZMod q × ZMod q) := (t.1.val,t.2.val)
def weight (t : ZMod q × ZMod q) : ℝ := wt t.1 * wt t.2
def tilted (q : ℕ) [Fact q.Prime] (u v : ℂ) (f : Signal) (t : ZMod q × ZMod q) : ℂ :=
  (weight t:ℂ)*u^t.1.val*v^t.2.val*(f (coords t):ℂ)
def errorSize (q : ℕ) : ℝ := 2 * Real.sqrt q * ((len q:ℝ)/ht q)
def Good (q : ℕ) [Fact q.Prime] (f : Signal) (C : ℝ) : Prop :=
  ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖discrepancy q (tilted q u v f)‖ ≤ C * errorSize q

lemma good_one (hw : KW q) : Good q 1 1 := by
  intro u v hu hv
  have he : tilted q u v 1 = fun t : ZMod q × ZMod q =>
      ((wt t.1:ℂ)*u^t.1.val) * ((wt t.2:ℂ)*v^t.2.val) := by
    funext t
    simp only [tilted, Pi.one_apply, weight, Complex.ofReal_mul,Complex.ofReal_one]
    ring
  rw [he, one_mul]
  refine (disc_tensor hw (fun x => (wt x:ℂ)*u^x.val) (fun x => (wt x:ℂ)*v^x.val)).trans ?_
  let r := Real.sqrt ((len q:ℝ)/ht q)
  calc
    _ ≤ 2*Real.sqrt q*r*r := by
      have hs (f : ZMod q → ℂ) : 0 ≤ spec f/q := by unfold spec; positivity
      gcongr
      · exact hs _
      · exact wt_spec hu
      · exact wt_spec hv
    _ = _ := by rw [mul_assoc, show r*r = (len q:ℝ)/ht q by exact Real.mul_self_sqrt (by positivity)]
                rfl

lemma Good.add {f g : Signal} {A B : ℝ} (hf : Good q f A) (hg : Good q g B) :
    Good q (f+g) (A+B) := by
  intro u v hu hv
  have he : tilted q u v (f+g) = tilted q u v f + tilted q u v g := by
    funext t; simp only [tilted,Pi.add_apply,Complex.ofReal_add,mul_add]
  rw [he,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf u v hu hv) (hg u v hu hv))

lemma Good.scale {f : Signal} {A : ℝ} (c : ℝ) (hf : Good q f A) :
    Good q (c • f) (|c| * A) := by
  intro u v hu hv
  have he : tilted q u v (c • f) = (c:ℂ) • tilted q u v f := by
    funext t; simp only [tilted,Pi.smul_apply, smul_eq_mul,Complex.ofReal_mul]; ring
  rw [he,map_smul, smul_eq_mul, norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf u v hu hv) (abs_nonneg _)

lemma twist_avg {f g : Signal} {A : ℝ} (hf : Good q f A) (b : Bool)
    (z : ℂ) (hz : ‖z‖ = 1) (p : ℕ) (s : Finset ℕ)
    (he : ∀ t, (g t:ℂ) = (p:ℂ)⁻¹ * ∑ j ∈ s, (z^j)^coord b t * (f t:ℂ)) :
    Good q g ((p:ℝ)⁻¹*s.card*A) := by
  intro u v hu hv
  let L := fun j : ℕ => if b then u*z^j else u
  let R := fun j : ℕ => if b then v else v*z^j
  have hl (j : ℕ) : ‖L j‖ = 1 := by cases b <;> simp [L,norm_pow,hu,hz]
  have hr (j : ℕ) : ‖R j‖ = 1 := by cases b <;> simp [R,norm_pow,hv,hz]
  have eq : tilted q u v g = (p:ℂ)⁻¹ • ∑ j ∈ s, tilted q (L j) (R j) f := by
    funext t
    simp only [Pi.smul_apply,smul_eq_mul, Finset.sum_apply,tilted,he]
    rw [mul_left_comm _ (p:ℂ)⁻¹,mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    cases b <;> simp [L,R,coord,coords,mul_pow] <;> ring
  rw [eq, map_smul, map_sum,smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast]
  have h : ‖∑ j ∈ s, discrepancy q (tilted q (L j) (R j) f)‖ ≤
      ∑ _j ∈ s, A * errorSize q :=
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => hf _ _ (hl j) (hr j))
  rw [sum_const,nsmul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)).trans_eq (by ring)

end
end Brennan

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

lemma root (d : ℕ) (hd : 0<d) : ∃ z : ℂ, ‖z‖=1 ∧ ∀ n : ℕ, z^n=1 ↔ d ∣ n := by
  have : NeZero d := ⟨hd.ne'⟩
  refine ⟨ZMod.stdAddChar (1 : ZMod d), AddChar.norm_apply _ _, ?_⟩
  intro n
  rw [← AddChar.map_nsmul_eq_pow, ← (ZMod.stdAddChar (N:=d)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff,nsmul_one, ZMod.natCast_eq_zero_iff]

lemma root_sum {z : ℂ} {p r n : ℕ} (hz : ∀ n : ℕ, z^n=1 ↔ p*r ∣ n)
    (hr : r ∣ n) :
    (∑ j ∈ range p, (z^j)^n) = (p:ℂ)*(dv (p*r) n:ℂ) := by
  simp only [show ∀ j : ℕ, (z^j)^n = (z^n)^j from fun j => by rw [←pow_mul,mul_comm,pow_mul]]
  by_cases h : p*r ∣ n
  · simp [(hz n).mpr h,dv,h]
  · have hm : (z^n)^p = 1 := by
      rw [←pow_mul,hz,mul_comm n p]
      exact Nat.mul_dvd_mul_left p hr
    have he := geom_sum_mul (z^n) p
    rw [hm,sub_self] at he
    simpa [dv,h] using (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (mt (hz n).mp h))

lemma Good.cut_mul {f : Signal} {A : ℝ} (hf : Good q f A) (b : Bool) {p : ℕ} (hp : 0<p) :
    Good q (cut b p * f) A := by
  obtain ⟨z,hz,h⟩ := root (p*1) (by omega)
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hp1 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hcost : (p:ℝ)⁻¹*(range p).card*A=A := by rw [card_range,inv_mul_cancel₀ hp0,one_mul]
  rw [←hcost]
  apply twist_avg hf b z hz p (range p)
  intro t
  rw [Pi.mul_apply, Complex.ofReal_mul, ←sum_mul, root_sum h (one_dvd _), mul_one, ←mul_assoc,
    inv_mul_cancel_left₀ hp1]
  rfl

lemma Good.center_mul {f : Signal} {A : ℝ} (hf : Good q f A) (b : Bool)
    {p r : ℕ} (hp : 0<p) (hr : 0<r) :
    Good q (centered b p r * f) ((1-(p:ℝ)⁻¹)*A) := by
  obtain ⟨z,hz,h⟩ := root (p*r) (Nat.mul_pos hp hr)
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hp1 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hcost : (p:ℝ)⁻¹*((range p).erase 0).card = 1-(p:ℝ)⁻¹ := by
    rw [card_erase_of_mem (mem_range.mpr hp),card_range,Nat.cast_sub hp,Nat.cast_one]
    field_simp
  rw [←hcost]
  apply twist_avg (hf.cut_mul b hr) b z hz p ((range p).erase 0)
  intro t
  simp only [centered,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,cut,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [←sum_mul,sum_erase_eq_sub (mem_range.mpr hp),pow_zero,one_pow]
  by_cases hx : r ∣ coord b t
  · rw [root_sum h hx,show dv r (coord b t) = 1 from if_pos hx]
    push_cast
    field_simp
  · have hxx : ¬p*r ∣ coord b t := fun hd => hx ((dvd_mul_left _ _).trans hd)
    simp [dv,hx,hxx]

lemma cut_one (b : Bool) : cut b 1 = 1 := by
  ext; simp [cut,dv]

lemma center_one (b : Bool) (p : ℕ) :
    centered b p 1 = cut b p - ((p:ℝ)⁻¹ • (1:Signal)) := by rw [centered,mul_one,cut_one]

end
end Brennan

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

def base (p : ℕ) : ℝ := 1 - 3*((p:ℝ)⁻¹)^2 + 2*((p:ℝ)⁻¹)^3
def fee (p : ℕ) : ℝ :=
  let a := (p:ℝ)⁻¹
  |base p| + |2*a^2-2*a| * (2*(1-a)) + |a-1| * (2*(1-a)) +
    |2*a-1| * (1-a)^2 + 2*(1-a)^2

lemma Good.sift_mul {A : ℝ} {f : Signal} (hf : Good q f A) {p : ℕ} (hp : 0<p) :
    Good q (sift p * f) (fee p * A) := by
  let a := (p:ℝ)⁻¹
  let C := fun b => centered b p 1
  let D := fun b => centered b p p
  have he : sift p * f = base p • f +
      (2*a^2-2*a) • (C true*f + C false*f) + (a-1) • (D true*f + D false*f) +
      (2*a-1) • (C true * (C false*f)) +
      D true * (C false*f) + C true * (D false*f) := by
    funext t
    dsimp only [C,D]
    simp only [sift,centered,mul_one,cut_one,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
      Pi.smul_apply,Pi.one_apply,smul_eq_mul,base,a]
    ring
  rw [he]
  have c (b) : Good q (C b*f) ((1-a)*A) := hf.center_mul b hp Nat.one_pos
  have d (b) : Good q (D b*f) ((1-a)*A) := hf.center_mul b hp hp
  have h₁ := hf.scale (base p)
  have h₂ := ((c true).add (c false)).scale (2*a^2-2*a)
  have h₃ := ((d true).add (d false)).scale (a-1)
  have h₄ := ((c false).center_mul true hp Nat.one_pos).scale (2*a-1)
  have h₅ := (c false).center_mul true hp hp
  have h₆ := (d false).center_mul true hp Nat.one_pos
  have h := ((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆
  convert h using 1
  unfold fee a
  ring

lemma Good.two {A : ℝ} {f : Signal} (hf : Good q f A) :
    Good q (sift 2*f) (2*A) := by
  simpa only [show fee 2 = 2 by norm_num [fee,base]] using hf.sift_mul (by decide : 0<2)

lemma Good.three {A : ℝ} {f : Signal} (hf : Good q f A) :
    Good q (sift 3*f) ((88/27)*A) := by
  simpa only [show fee 3 = 88/27 by norm_num [fee,base]] using hf.sift_mul (by decide : 0<3)

lemma cut_one_value (b : Bool) (d : ℕ) (x : ℕ × ℕ) :
    cut b d x = 0 ∨ cut b d x = 1 := by
  simp only [cut,dv]; split <;> simp

lemma sift_val (p : ℕ) (hp : p.Prime) (t : ℕ × ℕ) :
    sift p t = if p*p ∣ t.1*t.2 then 0 else 1 := by
  simp only [sift,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.one_apply,cut,coord,
    Bool.false_eq_true,if_false,if_true,dv]
  have pdiv : p ∣ p*p := dvd_mul_right p p
  by_cases h₁ : p*p ∣ t.1
  · simp [h₁,pdiv.trans h₁,dvd_mul_of_dvd_left h₁ t.2]
  by_cases h₂ : p*p ∣ t.2
  · simp [h₂,pdiv.trans h₂,dvd_mul_of_dvd_right h₂ t.1]; ring
  by_cases h₃ : p ∣ t.1
  · by_cases h₄ : p ∣ t.2
    · simp [h₁,h₂,h₃,h₄,Nat.mul_dvd_mul h₃ h₄]
    · have hc := hp.coprime_iff_not_dvd.mpr h₄
      have hn : ¬ p*p ∣ t.1*t.2 := fun h => h₁ ((hc.mul_left hc).dvd_of_dvd_mul_right h)
      simp [h₁,h₂,h₃,h₄,hn]
  · have hc := hp.coprime_iff_not_dvd.mpr h₃
    have hn : ¬ p*p ∣ t.1*t.2 := fun h => h₂ ((hc.mul_left hc).dvd_of_dvd_mul_left h)
    simp [h₁,h₂,h₃,hn]

lemma sift_nonneg (p : ℕ) (hp : p.Prime) (t : ℕ × ℕ) : 0 ≤ sift p t := by
  rw [sift_val p hp]; split <;> simp

lemma sift_le (p : ℕ) (hp : p.Prime) (t : ℕ × ℕ) : sift p t ≤ 1 := by
  rw [sift_val p hp]; split <;> simp

end
end Brennan

/-! ## Weighted multiples and the rectangular main terms -/

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

def mass (q : ℕ) [Fact q.Prime] (f : Signal) : ℝ :=
  ∑ t ∈ hyp q, weight t*f (coords t)
def area (q : ℕ) [Fact q.Prime] (f : Signal) : ℝ :=
  ∑ t : ZMod q × ZMod q, weight t*f (coords t)
def load (q : ℕ) [Fact q.Prime] (d : ℕ) : ℝ :=
  ∑ x : ZMod q, wt x * dv d x.val
def cell (a b : ℕ) : Signal := cut true a * cut false b

lemma from_discrepancy (f : ZMod q × ZMod q → ℝ) :
    ‖discrepancy q (fun t => (f t:ℂ))‖ =
      |(∑ t ∈ hyp q, f t) - (∑ t, f t)/(q:ℝ)| := by
  rw [disc_def,←Complex.ofReal_sum, ←Complex.ofReal_sum, ←Complex.ofReal_natCast,
    ←Complex.ofReal_inv, ←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,div_eq_inv_mul]

lemma Good.bound {f : Signal} {A : ℝ} (hf : Good q f A) :
    |mass q f - area q f / (q:ℝ)| ≤ A * errorSize q := by
  unfold mass area
  rw [←from_discrepancy (fun t : ZMod q × ZMod q => weight t*f (coords t))]
  have he : tilted q 1 1 f = fun t => (↑(weight t*f (coords t)):ℂ) := by
    funext t; simp [tilted]
  rw [←he]
  exact hf 1 1 norm_one norm_one

lemma total_dv (n d : ℕ) :
    ∑ j ∈ range n, dv d (j+1) = ((n/d:ℕ):ℝ) := by
  simp only [dv, ←sum_filter, sum_const, nsmul_eq_mul,mul_one,Nat.card_multiples]

lemma bound_floor (n : ℕ) {d : ℕ} (hd : 0<d) : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
  rw [div_le_iff₀ (show (0:ℝ) < d by exact_mod_cast hd),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n hd).le

lemma range_dv (n i : ℕ) {d : ℕ} (hd : 0<d) :
    |(∑ j ∈ range n, dv d (i+1+j)) - (n:ℝ)/d| ≤ 1 := by
  have he := total_dv (i+n) d
  rw [sum_range_add, total_dv] at he
  simp only [show ∀ j, i+j+1=i+1+j from fun j : ℕ => by omega] at he
  have h₁ := bound_floor (i+n) hd
  have h₂ := bound_floor i hd
  have h₃ : ((i/d:ℕ):ℝ) ≤ (i:ℝ)/d := Nat.cast_div_le
  have h₄ : (((i+n)/d:ℕ):ℝ) ≤ ((i+n:ℕ):ℝ)/d := Nat.cast_div_le
  rw [Nat.cast_add,add_div] at h₁ h₄
  rw [abs_le]; constructor <;> linarith

lemma load_bound {d : ℕ} (hd : 0<d) :
    |load q d - (len q:ℝ)/d| ≤ 1 := by
  have hh : (0:ℝ) < ht q := by exact_mod_cast (ht_pos (q:=q))
  have e : load q d = (∑ i ∈ range (ht q), ∑ j ∈ range (len q), dv d (i+1+j))/(ht q:ℝ) := by
    unfold load wt window
    simp only [div_mul_eq_mul_div,←sum_div]
    rw [rect_apply _ _ _ _ (fun x => dv d x.val)]
    congr 1
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [wt_val hi hj]
  rw [e,div_sub' hh.ne',abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul]
  rw [show (ht q:ℝ)*((len q:ℝ) / d) = ∑ _i ∈ range (ht q), (len q:ℝ)/d by simp,
    ←sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range (ht q), |(∑ j ∈ range (len q), dv d (i+1+j)) - (len q:ℝ)/d| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (ht q), (1:ℝ) := sum_le_sum fun i _ => range_dv _ _ hd
    _ = _ := by simp

lemma area_cell (a b : ℕ) : area q (cell a b) = load q a * load q b := by
  rw [area, Fintype.sum_prod_type,load,load,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp [weight,coords,cell,cut,coord]; ring

lemma load_nonneg (q : ℕ) [Fact q.Prime] (d : ℕ) : 0 ≤ load q d := by
  exact sum_nonneg fun x _ => mul_nonneg (wt_nonneg x) (by unfold dv; positivity)

lemma area_cell_bound {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    |area q (cell a b) - (len q:ℝ)^2 / ((a:ℝ)*b)| ≤ 3*len q := by
  have hu : (1:ℝ) ≤ len q := by exact_mod_cast (show 1 ≤ len q from len_pos)
  have hla := load_bound (q:=q) ha
  have hlb := load_bound (q:=q) hb
  have hda : (len q:ℝ)/a ≤ len q :=
    div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ a from ha))
  have hdb : (len q:ℝ)/b ≤ len q :=
    div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ b from hb))
  have hxb : load q b ≤ (len q:ℝ)+1 := by linarith [(abs_le.mp hlb).2]
  rw [area_cell, sq,←div_mul_div_comm, show ∀ x y u v : ℝ, x*y-u*v=(x-u)*y+u*(y-v) by
    intros;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (load_nonneg q b),
    abs_of_nonneg (by positivity : 0 ≤ (len q:ℝ)/a)]
  nlinarith [load_nonneg q b,show 0≤(len q:ℝ)/a by positivity]

end
end Brennan

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

lemma dv_product {a b : ℕ} (h : a.Coprime b) (n : ℕ) :
    dv (a*b) n = dv a n * dv b n := by
  have he : a*b ∣ n ↔ a ∣ n ∧ b ∣ n := ⟨fun hd =>
    ⟨(dvd_mul_right _ _).trans hd,(dvd_mul_left _ _).trans hd⟩,
    fun h' => h.mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩
  simp only [dv,he]
  split_ifs <;> simp_all

lemma sift_cell {p a b : ℕ} (ha : p.Coprime a) (hb : p.Coprime b) (f : Signal) :
    f*sift p*cell a b = f*cell a b - f*cell (p*p*a) b - f*cell a (p*p*b)
      - f*cell (p*a) (p*b) + f*cell (p*p*a) (p*b) + f*cell (p*a) (p*p*b) := by
  funext t
  simp only [sift,cell,Pi.mul_apply, Pi.one_apply,Pi.sub_apply,Pi.add_apply,cut,
    dv_product (ha.mul_left ha),dv_product (hb.mul_left hb),dv_product ha,dv_product hb]
  ring

lemma area_add (f g : Signal) : area q (f+g) = area q f + area q g := by
  simp only [area,Pi.add_apply,mul_add,sum_add_distrib]
lemma area_sub (f g : Signal) : area q (f-g) = area q f - area q g := by
  simp only [area,Pi.sub_apply,mul_sub,sum_sub_distrib]

def Tracks (q d : ℕ) [Fact q.Prime] (f : Signal) (c e : ℝ) :=
  ∀ ⦃a b : ℕ⦄, 0<a → 0<b → d.Coprime a → d.Coprime b →
    |area q (f*cell a b) - c / ((a:ℝ)*b)| ≤ e

lemma start_tracks : Tracks q 1 1 ((len q:ℝ)^2) (3*len q) := by
  intro a b ha hb _ _
  simpa only [one_mul] using area_cell_bound (q:=q) ha hb

lemma Tracks.step {d p : ℕ} {c e : ℝ} {f : Signal}
    (h : Tracks q d f c e) (hp : 0 < p) (hd : d.Coprime p) :
    Tracks q (d*p) (f*sift p) (c*base p) (6*e) := by
  intro a b ha hb h₁ h₂
  obtain ⟨hda,hpa⟩ := Nat.coprime_mul_iff_left.mp h₁
  obtain ⟨hdb,hpb⟩ := Nat.coprime_mul_iff_left.mp h₂
  have haa := Nat.mul_pos hp ha
  have hbb := Nat.mul_pos hp hb
  have ha' := Nat.mul_pos (Nat.mul_pos hp hp) ha
  have hb' := Nat.mul_pos (Nat.mul_pos hp hp) hb
  have hx := hd.mul_right hda
  have hy := hd.mul_right hdb
  have hxx := (hd.mul_right hd).mul_right hda
  have hyy := (hd.mul_right hd).mul_right hdb
  have h0 := abs_le.mp (h ha hb hda hdb)
  have h1 := abs_le.mp (h ha' hb hxx hdb)
  have h2 := abs_le.mp (h ha hb' hda hyy)
  have h3 := abs_le.mp (h haa hbb hx hy)
  have h4 := abs_le.mp (h ha' hbb hxx hy)
  have h5 := abs_le.mp (h haa hb' hx hyy)
  have he : c*base p / ((a:ℝ)*b) = c / ((a:ℝ)*b) -
      c/(((p*p*a:ℕ):ℝ)*b) - c/((a:ℝ)*(p*p*b:ℕ)) -
      c/(((p*a:ℕ):ℝ)*(p*b:ℕ)) + c/(((p*p*a:ℕ):ℝ)*(p*b:ℕ)) +
      c/(((p*a:ℕ):ℝ)*(p*p*b:ℕ)) := by
    unfold base; push_cast; field_simp; ring
  rw [sift_cell hpa hpb,area_add,area_add,area_sub,area_sub,area_sub,he,abs_le]
  constructor <;> linarith only [h0,h1,h2,h3,h4,h5]

lemma track_two : Tracks q 2 (sift 2) ((len q:ℝ)^2/2) (18*len q) := by
  have h := (@start_tracks q _).step (p:=2) (by decide) (by decide)
  rw [one_mul,one_mul,show base 2 = 1/2 by norm_num [base],mul_one_div,
    show (6:ℝ)*(3*len q) = 18*len q by ring] at h
  exact h

lemma track_both :
    |area q (sift 2*sift 3) - (10/27)*(len q:ℝ)^2| ≤ (108:ℝ)*len q := by
  have h := (@track_two q _).step (p:=3) (by decide) (by decide)
    (a:=1) (b:=1) (by decide) (by decide) (by decide) (by decide)
  rw [show cell 1 1 = 1 by simp [cell,cut_one],mul_one, Nat.cast_one,one_mul,div_one,
    show base 3 = 20/27 by norm_num [base],
    show (len q:ℝ)^2/2*(20/27) = (10/27)*(len q:ℝ)^2 by ring,
    show (6:ℝ)*(18*len q) = 108*len q by ring] at h
  exact h

end
end Brennan

/-! ## Short interval majorants for common prime divisors -/

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

lemma box_bound (hw : KW q) {n m : ℕ} (hn : 0<n)
    {a b : ℕ → ZMod q} (ha : Set.InjOn a ↑(range n)) (hb : Set.InjOn b ↑(range m)) :
    (∑ t ∈ hyp q, window n m a b t.1 * window n m a b t.2) ≤
      (m:ℝ)^2/q + 2*Real.sqrt q*((m:ℝ)/n) := by
  let W := window n m a b
  let g := fun x => (W x:ℂ)
  have hspec : spec g/q ≤ Real.sqrt ((m:ℝ)/n) := by
    have hh := spec_window (f := fun _ => 1) (r:=fun _ => 1) (s:=fun _ => 1) hn ha hb
      (fun _ => norm_one) (fun _ => norm_one) (by simp)
    simpa only [mul_one] using hh
  have h : ‖discrepancy q (fun t => ((W t.1 * W t.2:ℝ):ℂ))‖ ≤
      2*Real.sqrt q*((m:ℝ)/n) := by
    simp only [Complex.ofReal_mul]
    refine (disc_tensor hw g g).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_self_le_mul_self (by unfold spec;positivity) hspec).trans_eq
      (Real.mul_self_sqrt (by positivity))
  rw [from_discrepancy,Fintype.sum_prod_type] at h
  have hm : ∑ x, W x = m := window_mass hn m a b
  simp only [←mul_sum, ←sum_mul,hm,←sq] at h
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

def leftBox (p : ℕ) (i : ℕ) : ZMod q := -((p:ZMod q)*i)
def rightBox (p : ℕ) (j : ℕ) : ZMod q := (p:ZMod q)*((j:ZMod q)+1)

lemma majorizes {p N n : ℕ} (hn : 0<n) {m : ℕ} (hm : n+N=m)
    (x : ZMod q) (hx : 0 < x.val) (he : N=q/p) :
    wt x * dv p x.val ≤ window n m (leftBox p) (rightBox p) x := by
  by_cases h : p ∣ x.val
  · rw [show dv p x.val = 1 from if_pos h,mul_one]
    refine (wt_le_one x).trans ?_
    rw [window,le_div_iff₀ (by positivity : 0<(n:ℝ)),one_mul]
    have hk : 0 < x.val/p := by
      have hp : 0<p := Nat.pos_of_dvd_of_pos h hx
      exact Nat.div_pos (Nat.le_of_dvd hx h) hp
    have hu : x.val / p ≤ N := he.symm ▸ Nat.div_le_div_right (x.val_lt.le)
    calc
      _ = ∑ _i ∈ range n, (1:ℝ) := by simp
      _ ≤ _ := by
        unfold rect
        refine sum_le_sum fun i hi => ?_
        let j := i + x.val/p - 1
        have hj : j ∈ range m := by
          simp only [mem_range] at hi ⊢
          unfold j; omega
        have heq : leftBox p i + rightBox p j = x := by
          have h₀ : (j:ZMod q)+1 = (i:ZMod q)+↑(x.val/p) := by
            rw [←Nat.cast_add_one, ←Nat.cast_add, show j+1=i+x.val/p by unfold j;omega]
          rw [leftBox,rightBox,h₀,mul_add,neg_add_cancel_left,←Nat.cast_mul,
            Nat.mul_div_cancel' h,ZMod.natCast_zmod_val]
        exact (show (1:ℝ) ≤ if leftBox p i + rightBox p j = x then 1 else 0 by simp [heq]).trans
          (single_le_sum (f:=fun j => if leftBox p i + rightBox p j = x then (1:ℝ) else 0)
            (fun _ _ => by positivity) hj)
  · rw [show dv p x.val = 0 from if_neg h,mul_zero]
    exact window_nonneg _ _ _ _ _

lemma hyp_pos {z : ZMod q × ZMod q} (hz : z ∈ hyp q) :
    0 < z.1.val ∧ 0 < z.2.val := by
  have h : z.1*z.2 ≠ 0 := by rw [mem_hyp.mp hz];simp
  rw [mul_ne_zero_iff] at h
  exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr h.1),
    Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr h.2)⟩

lemma major_bound (hw : KW q) {p t : ℕ} (ht : 0<t) (hp : t+1 ≤ p) (hpq : p<q) :
    mass q (cell p p) ≤ ((t:ℝ)+1)^2 * q / (p:ℝ)^2 +
      2*Real.sqrt q*(1+(t:ℝ)⁻¹) := by
  let N := q/p
  let n := t*N
  let m := (t+1)*N
  have hpp : 0 < p := by omega
  have hN : 0 < N := Nat.div_pos hpq.le hpp
  have hn : 0 < n := Nat.mul_pos ht hN
  have hm : n+N=m := by unfold m n;ring
  have hm' : m ≤ q := (Nat.mul_le_mul_right N hp).trans (Nat.mul_div_le q p)
  have hp' : (p:ZMod q) ≠ 0 := by
    intro h
    exact (not_le_of_gt hpq) (Nat.le_of_dvd hpp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have ha : Set.InjOn (leftBox (q:=q) p) ↑(range n) := by
    intro i hi j hj he
    exact cast_inj (q:=q) (by omega : n ≤ q) hi hj (mul_left_cancel₀ hp' (neg_injective he))
  have hb : Set.InjOn (rightBox (q:=q) p) ↑(range m) := by
    intro i hi j hj he
    exact cast_inj (q:=q) hm' hi hj (add_right_cancel (mul_left_cancel₀ hp' he))
  refine le_trans ?_ ((box_bound hw hn ha hb).trans ?_)
  · refine sum_le_sum fun z hz => ?_
    simp only [weight,coords,cell,Pi.mul_apply,cut,coord,if_true,Bool.false_eq_true,if_false]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (majorizes hn hm z.1 (hyp_pos hz).1 rfl)
      (majorizes hn hm z.2 (hyp_pos hz).2 rfl)
      (mul_nonneg (wt_nonneg _) (by unfold dv; positivity)) (window_nonneg _ _ _ _ _)
  · have hr : (m:ℝ)/n = 1+(t:ℝ)⁻¹ := by
      unfold m n;push_cast;field_simp
    rw [hr]
    apply add_le_add_left
    have hx : (m:ℝ) ≤ ((t:ℝ)+1)*((q:ℝ)/p) := by
      unfold m N; push_cast; gcongr;exact Nat.cast_div_le
    have hq := (Fact.out : q.Prime).pos
    calc
      _ ≤ (((t:ℝ)+1)*((q:ℝ)/p))^2/q := by gcongr
      _ = _ := by field_simp

end
end Brennan

/-! ## Upper bounds on the mass of bad subsets -/

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]
abbrev Point (q : ℕ) := ZMod q × ZMod q

def scale (q : ℕ) : ℝ := (len q:ℝ)^2/q
def Cap (q : ℕ) [Fact q.Prime] (P : Point q → Prop) (b : ℝ) : Prop :=
  ∀ s : Finset (Point q), s ⊆ hyp q → (∀ z ∈ s, P z) → ∑ z ∈ s, weight z ≤ b * scale q

lemma weight_nonneg (t : Point q) : 0 ≤ weight t := mul_nonneg (wt_nonneg _) (wt_nonneg _)
lemma weight_le_one (t : Point q) : weight t ≤ 1 :=
  mul_le_one₀ (wt_le_one _) (wt_nonneg _) (wt_le_one _)

lemma scale_pos : 0 < scale q := by
  have : 0 < q := (Fact.out : q.Prime).pos
  have := @len_pos q _
  unfold scale;positivity

lemma Cap.weaken {P Q : Point q → Prop} {b c : ℝ} (h : Cap q P b)
    (hs : ∀ z ∈ hyp q, Q z → P z) (hc : b ≤ c) : Cap q Q c := by
  intro s hsub ha
  exact (h s hsub (fun z hz => hs z (hsub hz) (ha z hz))).trans
    (mul_le_mul_of_nonneg_right hc scale_pos.le)

lemma Cap.raise {P : Point q → Prop} {b c : ℝ} (h : Cap q P b) (hc : b ≤ c) : Cap q P c :=
  h.weaken (fun _ _ => id) hc

lemma Cap.add {P Q : Point q → Prop} {b c : ℝ} (h : Cap q P b) (g : Cap q Q c) :
    Cap q (fun z => P z ∨ Q z) (b+c) := by
  classical
  intro s hs ha
  rw [add_mul,←sum_filter_add_sum_filter_not s P]
  refine add_le_add (h _ ((filter_subset _ _).trans hs) fun z hz => (mem_filter.mp hz).2)
    (g _ ((filter_subset _ _).trans hs) fun z hz => ?_)
  exact (ha z (mem_filter.mp hz).1).resolve_left (mem_filter.mp hz).2

lemma cap_sum {ι : Type} (s : Finset ι) (P : ι → Point q → Prop) (f : ι → ℝ)
    (g : ∀ i ∈ s, Cap q (P i) (f i)) :
    Cap q (fun z => ∃ i ∈ s, P i z) (∑ i ∈ s, f i) := by
  classical
  intro t ht hh
  rw [sum_mul]
  let F := fun i z => if P i z then weight z else 0
  calc
    _ ≤ ∑ z ∈ t, ∑ i ∈ s, F i z := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨i,hi,he⟩ := hh z hz
      have hn (i) (_ : i ∈ s) : 0 ≤ F i z := by
        unfold F;split;exact weight_nonneg _; exact le_rfl
      exact (show weight z ≤ F i z by simp [F,he]).trans (single_le_sum hn hi)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      unfold F; rw [←sum_filter]
      exact g i hi _ ((filter_subset _ _).trans ht) (fun z hz => (mem_filter.mp hz).2)

lemma Cap.swap {P : Point q → Prop} {b : ℝ} (h : Cap q P b) :
    Cap q (fun z => P z.swap) b := by
  intro s hs ha
  have hsub : s.image Prod.swap ⊆ hyp q := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    rw [mem_hyp, Prod.fst_swap,Prod.snd_swap,mul_comm]
    exact mem_hyp.mp (hs ht)
  have he := h _ hsub (by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact ha t ht)
  rw [sum_image Prod.swap_injective.injOn] at he
  simpa only [weight,Prod.fst_swap,Prod.snd_swap,mul_comm] using he

lemma cap_cover {P : Point q → Prop} {b : ℝ} (f : Point q → ℝ)
    (hn : ∀ z, 0 ≤ f z) (hp : ∀ z ∈ hyp q, P z → weight z ≤ f z)
    (hf : ∑ z ∈ hyp q, f z ≤ b * scale q) : Cap q P b := by
  intro s hs ha
  exact (sum_le_sum fun z hz => hp z (hs hz) (ha z hz)).trans
    ((sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => hn z)).trans hf)

lemma cap_mass {P : Point q → Prop} {b : ℝ} {f : Signal}
    (hn : ∀ z, 0 ≤ f z) (hp : ∀ z, P z → f (coords z) = 1)
    (hf : mass q f ≤ b * scale q) : Cap q P b :=
  cap_cover (fun z => weight z*f (coords z)) (fun z => mul_nonneg (weight_nonneg _) (hn _))
    (fun z _ h => by rw [hp z h, mul_one]) hf

def pre (t : Point q) := ¬4 ∣ t.1.val*t.2.val ∧ ¬9 ∣ t.1.val*t.2.val
def leftSq (p : ℕ) (t : Point q) := pre t ∧ p*p ∣ t.1.val
def joint (p : ℕ) (t : Point q) := pre t ∧ p ∣ t.1.val ∧ p ∣ t.2.val
def repeated (p : ℕ) (t : Point q) :=
  Squarefree t.1.val ∧ Squarefree t.2.val ∧ p ∣ t.1.val ∧ p ∣ t.2.val

open scoped Classical in
lemma pre_mass :
    (∑ z ∈ (hyp q).filter pre, weight z) = mass q (sift 2*sift 3) := by
  rw [sum_filter,mass]
  refine sum_congr rfl fun t _ => ?_
  rw [Pi.mul_apply,sift_val 2 (by decide),sift_val 3 (by decide)]
  simp only [coords,pre,show 2*2=4 from rfl,show 3*3=9 from rfl]
  by_cases h : 4 ∣ t.1.val*t.2.val <;> by_cases g : 9 ∣ t.1.val*t.2.val <;> simp [h,g]

end
end Brennan

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

structure Sizes (q : ℕ) : Prop where
  big : 196000000 ≤ q
  root : (14000:ℝ) ≤ Real.sqrt q
  len_le : (len q:ℝ) ≤ 1.223 * scale q
  scale_le : (q:ℝ) ≤ 1.495 * scale q
  err : errorSize q ≤ 0.000962 * scale q
  slack : (len q:ℝ)/q ≤ 0.000000007 * scale q

lemma sizes (hq : 196000000 ≤ q) : Sizes q := by
  have h : (196000000:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hh : (2:ℝ)*q ≤ 11*ht q := by
    exact_mod_cast (show 2*q ≤ 11*ht q by unfold ht;omega)
  have hl : (818:ℝ)*q ≤ 1000*len q := by
    exact_mod_cast (show 818*q ≤ 1000*len q by unfold len ht;omega)
  have hl0 : 0 < (len q:ℝ) := by linarith
  have hh0 : 0 < (ht q:ℝ) := by linarith
  have hs := Real.sq_sqrt hq0.le
  have hr : (14000:ℝ) ≤ Real.sqrt q := by nlinarith [Real.sqrt_nonneg (q:ℝ)]
  have hr0 : 0 < Real.sqrt q := by linarith
  have hw : (len q:ℝ) ≤ 1.223 * scale q := by
    unfold scale
    rw [←mul_div_assoc,le_div_iff₀ hq0]
    nlinarith [mul_le_mul_of_nonneg_right hl hl0.le]
  refine ⟨hq,hr,hw,?_,?_,?_⟩
  · unfold scale
    rw [←mul_div_assoc,le_div_iff₀ hq0]
    nlinarith [mul_self_le_mul_self (by positivity) hl]
  · have he : 2*Real.sqrt q ≤ (11/14000:ℝ)*ht q := by
      nlinarith [mul_le_mul_of_nonneg_right hr hr0.le]
    have hwin : errorSize q ≤ (11/14000:ℝ)*len q := by
      rw [errorSize,←mul_div_assoc,div_le_iff₀ hh0]
      nlinarith [mul_le_mul_of_nonneg_right he hl0.le]
    linarith [show 0 < scale q from scale_pos]
  · rw [div_le_iff₀ hq0]
    nlinarith [mul_le_mul_of_nonneg_right h (scale_pos (q:=q)).le,scale_pos (q:=q)]

lemma initial (h : Sizes q) (hw : KW q) :
    0.364 * scale q ≤ mass q (sift 2*sift 3) := by
  have he := (good_one hw).three.two.bound
  rw [mul_one] at he
  have ha := (abs_le.mp (@track_both q _)).1
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hl := div_le_div_of_nonneg_right ha hq.le
  rw [sub_div, neg_div, mul_div_assoc, mul_div_assoc] at hl
  rw [←scale] at hl
  linarith [(abs_le.mp he).1,h.err,h.slack,scale_pos (q:=q)]

lemma small_both (h : Sizes q) (hw : KW q) {a b : ℕ}
    (ha : 0<a) (hb : 0<b) (hca : Nat.Coprime 2 a) (hcb : Nat.Coprime 2 b) :
    mass q (sift 2*cell a b) ≤
      (0.5/((a:ℝ)*b) + 0.001925) * scale q := by
  have he := (((good_one hw).cut_mul false hb).cut_mul true ha).two.bound
  rw [mul_one, mul_one,←cell] at he
  have hu := (abs_le.mp (track_two (q:=q) ha hb hca hcb)).2
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hl := div_le_div_of_nonneg_right hu hq.le
  rw [sub_div,mul_div_assoc] at hl
  rw [show ((len q:ℝ)^2/2/((a:ℝ)*b))/q = 0.5/((a:ℝ)*b)*scale q by
    unfold scale; ring] at hl
  rw [add_mul]
  linarith [(abs_le.mp he).2,h.err,h.slack,scale_pos (q:=q)]

lemma small_raw (h : Sizes q) (hw : KW q) {p : ℕ} (hp : 0<p) :
    mass q (cell p p) ≤ (1/(p:ℝ)^2 + 0.000963)*scale q := by
  have he := (((good_one hw).cut_mul false hp).cut_mul true hp).bound
  rw [mul_one,←cell] at he
  have hu := (abs_le.mp (area_cell_bound (q:=q) hp hp)).2
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hl := div_le_div_of_nonneg_right hu hq.le
  rw [sub_div,mul_div_assoc] at hl
  rw [show ((len q:ℝ)^2/((p:ℝ)*p))/q = 1/(p:ℝ)^2*scale q by unfold scale;ring] at hl
  rw [add_mul]
  linarith [(abs_le.mp he).2,h.err,h.slack,scale_pos (q:=q)]

end
end Brennan

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

lemma cell_nonneg (a b : ℕ) (t : ℕ × ℕ) : 0 ≤ cell a b t := by
  simp only [cell,cut,Pi.mul_apply,dv]
  positivity

lemma sift_two_eq_one {q : ℕ} {z : Point q} (hz : pre z) : sift 2 (coords z) = 1 :=
  (sift_val 2 (by decide) _).trans (if_neg hz.1)

lemma small_square (h : Sizes q) (hw : KW q) {p : ℕ} (hp : p.Prime) (hle : 5 ≤ p) :
    Cap q (leftSq p) (0.5/(p:ℝ)^2+0.001925) := by
  have hc := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  refine cap_mass (f:=sift 2*cell (p*p) 1)
    (fun z => mul_nonneg (sift_nonneg 2 Nat.prime_two z) (cell_nonneg _ _ _)) ?_ ?_
  · intro z hz
    rw [Pi.mul_apply,sift_two_eq_one hz.1, one_mul,cell,cut_one,mul_one]
    exact if_pos hz.2
  · simpa only [Nat.cast_mul,Nat.cast_one,mul_one,sq] using small_both h hw
      (Nat.mul_pos hp.pos hp.pos) (by decide : 0<1) (hc.mul_right hc) (by decide)

lemma joint_mass {p : ℕ} {d : ℝ} (h : mass q (cell p p) ≤ d*scale q) : Cap q (joint p) d := by
  refine cap_mass (cell_nonneg p p) ?_ h
  intro z hz
  simp [cell,cut,dv,coords,coord,hz.2.1,hz.2.2]

lemma small_shared (h : Sizes q) (hw : KW q) {p : ℕ} (hp : p.Prime) (hle : 5 ≤ p) :
    Cap q (joint p) (0.5/(p:ℝ)^2+0.001925) := by
  have hc := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  refine cap_mass (f:=sift 2*cell p p)
    (fun z => mul_nonneg (sift_nonneg 2 Nat.prime_two z) (cell_nonneg _ _ _)) ?_ ?_
  · intro z hz
    rw [Pi.mul_apply,sift_two_eq_one hz.1, one_mul]
    simp [cell,cut,dv,coords,coord,hz.2.1,hz.2.2]
  · simpa only [sq] using small_both h hw hp.pos hp.pos hc hc

lemma med_shared (h : Sizes q) (hw : KW q) {p t : ℕ} (ht : 0<t) (hp : t+1≤p) (hpq : p<q) :
    Cap q (joint p)
      (1.495 * (((t:ℝ)+1)^2/(p:ℝ)^2 + 2*(1+(t:ℝ)⁻¹)/Real.sqrt q)) := by
  apply joint_mass
  refine (major_bound hw ht hp hpq).trans ?_
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hr := Real.sqrt_pos.mpr hq
  have he : (2:ℝ)*Real.sqrt q*(1+(t:ℝ)⁻¹) = 2*(1+(t:ℝ)⁻¹)/Real.sqrt q*q := by
    rw [div_mul_eq_mul_div,eq_div_iff hr.ne']
    linear_combination 2*(1+(t:ℝ)⁻¹)*Real.sq_sqrt hq.le
  rw [he, mul_div_right_comm,←add_mul, mul_right_comm (1.495:ℝ), mul_comm (1.495 * scale q)]
  exact mul_le_mul_of_nonneg_left h.scale_le (by positivity)

def solo (p x : ℕ) := (1-dv 4 x)*(1-dv 9 x)*dv (p*p) x
lemma solo_pos (p x : ℕ) : 0 ≤ solo p x := by
  unfold solo dv
  split_ifs <;> norm_num

lemma solo_total {p : ℕ} (hp : p.Prime) (hle : 5 ≤ p) :
    (∑ x : ZMod q, wt x*solo p x.val) ≤ (2/3:ℝ)*len q/(p:ℝ)^2 + 4 := by
  have c2 := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have c3 := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have c4 : Nat.Coprime 4 (p*p) := (c2.mul_left c2).mul_right (c2.mul_left c2)
  have c9 : Nat.Coprime 9 (p*p) := (c3.mul_left c3).mul_right (c3.mul_left c3)
  have c36 := c4.mul_left c9
  have he : (∑ x : ZMod q, wt x*solo p x.val) =
      load q (p*p) - load q (4*(p*p)) - load q (9*(p*p)) + load q (4*9*(p*p)) := by
    simp only [load,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [solo,dv_product c4,dv_product c9,dv_product c36,dv_product (by decide : Nat.Coprime 4 9)]
    ring
  rw [he]
  have h1 := (abs_le.mp (load_bound (q:=q) (Nat.mul_pos hp.pos hp.pos))).2
  have h2 := (abs_le.mp (load_bound (q:=q) (d:=4*(p*p)) (by have := hp.pos;positivity))).1
  have h3 := (abs_le.mp (load_bound (q:=q) (d:=9*(p*p)) (by have := hp.pos;positivity))).1
  have h4 := (abs_le.mp (load_bound (q:=q) (d:=4*9*(p*p)) (by have := hp.pos;positivity))).2
  push_cast at h1 h2 h3 h4
  rw [sq]
  simp only [div_eq_mul_inv,mul_inv] at h1 h2 h3 h4 ⊢
  linarith

lemma big_square (h : Sizes q) {p : ℕ} (hp : p.Prime) (hle : 5 ≤ p) :
    Cap q (leftSq p) (0.816/(p:ℝ)^2 + 6/(q:ℝ)) := by
  have hn (x : ZMod q) := mul_nonneg (wt_nonneg x) (solo_pos p x.val)
  refine cap_cover (fun z => wt z.1 * solo p z.1.val) (fun z => hn _) ?_ ?_
  · intro z _ hz
    have h₁ : ¬4 ∣ z.1.val := fun ht => hz.1.1 (dvd_mul_of_dvd_left ht _)
    have h₂ : ¬9 ∣ z.1.val := fun ht => hz.1.2 (dvd_mul_of_dvd_left ht _)
    simpa [weight,solo,dv,h₁,h₂,hz.2] using
      (mul_le_mul_of_nonneg_left (wt_le_one z.2) (wt_nonneg z.1))
  · rw [hyp_sum]
    refine (sum_le_sum (s:=univ) (g:=fun x : ZMod q => wt x * solo p x.val)
      fun x _ => ?_).trans ((solo_total hp hle).trans ?_)
    · split; exact hn x; exact le_rfl
    have hq : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
    rw [add_mul]
    conv_rhs => rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) ((le_div_iff₀ hq).mpr ?_)
    · linarith [h.len_le,scale_pos (q:=q)]
    · linarith [h.scale_le,scale_pos (q:=q)]

end
end Brennan

/-! ## Explicit prime counts and sums by partial summation -/

namespace Brennan
noncomputable section
open Finset

def wheel (k n : ℕ) := (Icc 1 n).filter (fun i => Nat.Coprime k i)

lemma on_wheel {k n i : ℕ} : i ∈ wheel k n ↔ (1 ≤ i ∧ i ≤ n) ∧ k.Coprime i := by
  simp [wheel]

lemma wheel_shift (n : ℕ) : (wheel 210 (n+210)).card = (wheel 210 n).card + 48 := by
  have h : (wheel 210 (n+210)).filter (· ≤ 210) = wheel 210 210 := by
    ext i;rw [mem_filter,on_wheel,on_wheel]; omega
  have he : (wheel 210 n).card = ((wheel 210 (n+210)).filter (fun i => ¬i ≤ 210)).card := by
    apply card_bij (fun i _ => i+210)
    · intro i hi
      rw [on_wheel] at hi
      rw [mem_filter,on_wheel,Nat.coprime_add_self_right]
      exact ⟨⟨by omega,hi.2⟩,by omega⟩
    · intro i _ j _ h;omega
    · intro j hj
      rw [mem_filter,on_wheel] at hj
      refine ⟨j-210,on_wheel.mpr ⟨by omega,?_⟩,by omega⟩
      rw [←Nat.coprime_add_self_right, Nat.sub_add_cancel (by omega)]
      exact hj.1.2
  have h0 : (wheel 210 210).card = 48 := by decide +kernel
  rw [←card_filter_add_card_filter_not (s:=wheel 210 (n+210)) (· ≤ 210),h,h0,←he,add_comm]

set_option maxHeartbeats 0 in
lemma small_wheel : ∀ k : Fin 210,
    35*(wheel 210 k.val).card ≤ 8*k.val+54 ∧
    8*k.val ≤ 35*(wheel 210 k.val).card+54 := by decide +kernel

lemma wheel_error (n : ℕ) : |((wheel 210 n).card:ℝ) - 8/35*n| ≤ 54/35 := by
  suffices h : 35*(wheel 210 n).card ≤ 8*n+54 ∧ 8*n ≤ 35*(wheel 210 n).card+54 by
    have h1 : 35*((wheel 210 n).card:ℝ) ≤ 8*n+54 := by exact_mod_cast h.1
    have h2 : 8*(n:ℝ) ≤ 35*(wheel 210 n).card+54 := by exact_mod_cast h.2
    rw [abs_le];constructor <;> linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 210
    · exact small_wheel ⟨n,hn⟩
    have h := ih (n-210) (by omega)
    have hx := wheel_shift (n-210)
    rw [Nat.sub_add_cancel (by omega)] at hx
    omega

lemma wheel_step {k p : ℕ} (hp : p.Prime) (h : k.Coprime p) (n : ℕ) :
    (wheel (k*p) n).card + (wheel k (n/p)).card = (wheel k n).card := by
  have he : (wheel k n).filter (fun j => ¬ p ∣ j) = wheel (k*p) n := by
    ext j
    rw [mem_filter,on_wheel,on_wheel,Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd]
    tauto
  have hd : (wheel k (n/p)).card = ((wheel k n).filter (p ∣ ·)).card := by
    apply card_bij (fun i _ => i*p)
    · intro i hi
      obtain ⟨⟨hi,hi'⟩,hc⟩ := on_wheel.mp hi
      exact mem_filter.mpr ⟨on_wheel.mpr ⟨⟨Nat.mul_pos hi hp.pos,
        (Nat.le_div_iff_mul_le hp.pos).mp hi'⟩,hc.mul_right h⟩,dvd_mul_left _ _⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_right hp.pos he
    · intro j hj
      rw [mem_filter,on_wheel] at hj
      have hh := Nat.div_mul_cancel hj.2
      refine ⟨j/p,on_wheel.mpr ⟨⟨?_,Nat.div_le_div_right hj.1.1.2⟩,?_⟩,hh⟩
      · exact Nat.div_pos (Nat.le_of_dvd hj.1.1.1 hj.2) hp.pos
      · exact hj.1.2.of_dvd_right ⟨p,hh.symm⟩
  rw [←he,hd,add_comm,card_filter_add_card_filter_not]

lemma extend_wheel {k p : ℕ} (hp : p.Prime) (h : k.Coprime p) {a e : ℝ}
    (ha : 0 ≤ a) (he : ∀ n : ℕ, |((wheel k n).card:ℝ) - a*n| ≤ e) (n : ℕ) :
    |((wheel (k*p) n).card:ℝ) - (a*(1-(p:ℝ)⁻¹))*n| ≤ 2*e + a := by
  have hh : ((wheel (k*p) n).card:ℝ) + (wheel k (n/p)).card = (wheel k n).card := by
    exact_mod_cast wheel_step hp h n
  have hl : ((n/p:ℕ):ℝ) ≤ (n:ℝ)/p := Nat.cast_div_le
  have ht := mul_le_mul_of_nonneg_left hl ha
  have ht' := mul_le_mul_of_nonneg_left (bound_floor n hp.pos) ha
  simp only [div_eq_mul_inv] at ht ht'
  rw [abs_le];constructor <;> linarith [abs_le.mp (he n),abs_le.mp (he (n/p))]

lemma wheel_final (n : ℕ) :
    |((wheel 30030 n).card:ℝ) - (192/1001:ℝ)*n| ≤ 6.85 := by
  have h1 := extend_wheel (by decide : Nat.Prime 11)
    (by decide : Nat.Coprime 210 11) (by norm_num) wheel_error
  have h2 := extend_wheel (by decide : Nat.Prime 13)
    (by decide : Nat.Coprime (210*11) 13) (by norm_num) h1 n
  norm_num at h2
  convert h2.trans (by norm_num : _ ≤ (6.85:ℝ)) using 1

end
end Brennan

namespace Brennan
noncomputable section
open Finset

lemma prime_on_wheel {p : ℕ} (hp : p.Prime) (hl : 13<p) :
    Nat.Coprime 30030 p := by
  have h (k : ℕ) (hk : 0<k) (ht : k ≤ 13) : k.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hk hd; omega).symm
  change Nat.Coprime (2*3*5*7*11*13) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' first | constructor | exact h _ (by decide) (by decide)

lemma span_wheel {s : Finset ℕ} {n : ℕ} {U : ℝ} (hn : 13 ≤ n) (hU : (n:ℝ) ≤ U)
    (hs : ∀ p ∈ s, p.Prime ∧ n < p ∧ (p:ℝ) ≤ U) :
    (s.card:ℝ) + (wheel 30030 n).card ≤ (192/1001:ℝ)*U + 6.85 := by
  have hu := Nat.le_floor hU
  have hsub : wheel 30030 n ⊆ wheel 30030 ⌊U⌋₊ := by
    intro i hi
    obtain ⟨⟨hl,h⟩,hc⟩ := on_wheel.mp hi
    exact on_wheel.mpr ⟨⟨hl,h.trans hu⟩,hc⟩
  have hs' : s ⊆ wheel 30030 ⌊U⌋₊ \ wheel 30030 n := by
    intro p hp
    obtain ⟨hp,hl,hr⟩ := hs p hp
    refine mem_sdiff.mpr ⟨on_wheel.mpr ⟨⟨hp.one_le,Nat.le_floor hr⟩,
      prime_on_wheel hp (by omega)⟩, fun hh => ?_⟩
    exact not_le.mpr hl (on_wheel.mp hh).1.2
  have hx := card_le_card hs'
  rw [card_sdiff_of_subset hsub] at hx
  have hh : (s.card:ℝ) + (wheel 30030 n).card ≤ (wheel 30030 ⌊U⌋₊).card := by
    exact_mod_cast (show s.card + (wheel 30030 n).card ≤ (wheel 30030 ⌊U⌋₊).card by
      have := card_le_card hsub;omega)
  have hU0 : 0 ≤ U := le_trans (Nat.cast_nonneg n) hU
  linarith [(abs_le.mp (wheel_final ⌊U⌋₊)).2,Nat.floor_le hU0]

lemma count_interval {s : Finset ℕ} {L U : ℝ} (hL : 13 ≤ L) (hU : L ≤ U)
    (hs : ∀ p ∈ s, p.Prime ∧ L < p ∧ (p:ℝ) ≤ U) :
    (s.card:ℝ) ≤ 0.192*(U-L)+14 := by
  have hL0 : 0 ≤ L := by linarith
  have hn := Nat.le_floor (show ((13:ℕ):ℝ) ≤ L by simpa)
  have h := span_wheel (s:=s) hn ((Nat.floor_le hL0).trans hU) (by
    intro p hp
    obtain ⟨hp,hl,hu⟩ := hs p hp
    exact ⟨hp,(Nat.floor_lt hL0).mpr hl,hu⟩)
  linarith [(abs_le.mp (wheel_final ⌊L⌋₊)).1,Nat.lt_floor_add_one L]

lemma count_260 {s : Finset ℕ} {U : ℝ} (hU : 259 ≤ U)
    (hs : ∀ p ∈ s, p.Prime ∧ 260 ≤ p ∧ (p:ℝ) ≤ U) :
    (s.card:ℝ) ≤ 0.192*U-43 := by
  have h := span_wheel (s:=s) (by decide : 13 ≤ 259) (show ((259:ℕ):ℝ) ≤ U by simpa) hs
  rw [show (wheel 30030 259).card = 50 by decide +kernel] at h
  norm_num at h
  linarith

lemma count_total {s : Finset ℕ} {U : ℝ} (hU : 13 ≤ U)
    (hs : ∀ p ∈ s, p.Prime ∧ (p:ℝ) ≤ U) :
    (s.card:ℝ) ≤ 0.192*U+14 := by
  let e : Finset ℕ := {2,3,5,7,11,13}
  have he : e.card=6 := by decide
  have ht : (s.filter (fun p => ¬ 13 < p)) ⊆ e := by
    intro p hp
    obtain ⟨hh,hp⟩ := mem_filter.mp hp
    have := (hs p hh).1
    interval_cases p <;> first | decide | norm_num at this
  have h' := span_wheel (s:=s.filter (13 < ·)) (by decide : 13 ≤ 13)
    (show ((13:ℕ):ℝ) ≤ U by simpa) (by
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      exact ⟨(hs p h₁).1,h₂,(hs p h₁).2⟩)
  have h'' := card_le_card ht
  rw [he] at h''
  have hsum : (s.card:ℝ) ≤ ((s.filter (13 < ·)).card:ℝ)+6 := by
    exact_mod_cast (show s.card ≤ (s.filter (13 < ·)).card+6 by
      have := card_filter_add_card_filter_not (s:=s) (13 < ·)
      omega)
  linarith [show 0 ≤ ((wheel 30030 13).card:ℝ) by positivity]

end
end Brennan

namespace Brennan
noncomputable section
open Finset

lemma power_slope {x y z : ℝ} (hx : 0<x) (hxy : x ≤ y) (hz : z ≤ 0) (hne : z+1 ≠ 0) :
    y^z*(y-x) ≤ y^(z+1)/(z+1) - x^(z+1)/(z+1) := by
  rcases hxy.eq_or_lt with rfl|hxy
  · simp
  let f (t : ℝ) := t^(z+1)/(z+1)
  have hd (t : ℝ) (ht : x ≤ t) : HasDerivAt f (t^z) t := by
    have h := (Real.hasDerivAt_rpow_const (x:=t) (p:=z+1) (Or.inl (hx.trans_le ht).ne')).div_const (z+1)
    rwa [add_sub_cancel_right,mul_div_cancel_left₀ _ hne] at h
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (fun t => t^z) hxy
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => hd x hx.1.le)
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (hx.trans ht.1) ht.2.le hz)
    (sub_nonneg.mpr hxy.le)).trans_eq ?_
  exact (eq_div_iff (sub_pos.mpr hxy).ne').mp he

lemma power_sum {s : Finset ℕ} {L U z : ℝ} (hL : 13 ≤ L) (hU : L ≤ U)
    (hs : ∀ p ∈ s, p.Prime ∧ L < p ∧ (p:ℝ) ≤ U)
    (hz : z ≤ 0) (hne : z+1 ≠ 0) :
    (∑ p ∈ s, (p:ℝ)^z) ≤
      0.192*(U^(z+1)/(z+1)-L^(z+1)/(z+1))+14*L^z := by
  have hL0 : 0<L := by linarith
  have aux : (∑ p ∈ s, (p:ℝ)^z) + (0.192*(U-L)+14-s.card)*U^z ≤
      0.192*(U^(z+1)/(z+1)-L^(z+1)/(z+1))+14*L^z := by
    induction s using Finset.induction_on_max generalizing U with
    | empty =>
      simp only [sum_empty,card_empty,Nat.cast_zero,zero_add,sub_zero]
      linarith [power_slope hL0 hU hz hne, Real.rpow_le_rpow_of_nonpos hL0 hU hz]
    | insert a s ha ih =>
      have ho : a ∉ s := fun h => lt_irrefl _ (ha a h)
      obtain ⟨_,hla,hau⟩ := hs a (mem_insert_self _ _)
      have hs' (p : ℕ) (hp : p ∈ s) : p.Prime ∧ L < p ∧ (p:ℝ) ≤ a := by
        obtain ⟨h₁,h₂,_⟩ := hs p (mem_insert_of_mem hp)
        exact ⟨h₁,h₂,by exact_mod_cast (ha p hp).le⟩
      have h1 := ih hla.le hs'
      have h2 := count_interval (s:=insert a s) hL hla.le (by
        intro p hp
        rcases mem_insert.mp hp with rfl|hp'
        · exact ⟨(hs p hp).1,hla,le_rfl⟩
        · exact hs' p hp')
      rw [card_insert_of_notMem ho,Nat.cast_add,Nat.cast_one] at h2
      have h3 := power_slope (hL0.trans hla) hau hz hne
      have h4 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (hL0.trans hla) hau hz) (sub_nonneg.mpr h2)
      rw [sum_insert ho,card_insert_of_notMem ho,Nat.cast_add,Nat.cast_one]
      have h5 := Real.rpow_le_rpow_of_nonpos (hL0.trans hla) hau hz
      linarith only [h1,h3,h4,h5]
  refine le_trans (le_add_of_nonneg_right ?_) aux
  exact mul_nonneg (sub_nonneg.mpr (count_interval hL hU hs)) (Real.rpow_nonneg (hL0.le.trans hU) z)

lemma reciprocal_tail {s : Finset ℕ} {L U : ℝ} (hL : 13 ≤ L) (hU : L ≤ U)
    (hs : ∀ p ∈ s, p.Prime ∧ L < p ∧ (p:ℝ) ≤ U) :
    (∑ p ∈ s, 1/(p:ℝ)^2) ≤ 0.192/L + 14/L^2 := by
  have h := power_sum hL hU hs (z:= -2) (by norm_num) (by norm_num)
  have hl : 0<L := by linarith
  have hu : 0<U := hl.trans_le hU
  rw [show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg hl.le,Real.rpow_neg hu.le,
    Real.rpow_one,Real.rpow_one,Real.rpow_neg hl.le,Real.rpow_two] at h
  have he (p : ℕ) : (p:ℝ)^(-2:ℝ) = 1/(p:ℝ)^2 := by
    rw [Real.rpow_neg (by positivity),Real.rpow_two,one_div]
  simp only [he] at h
  simp only [div_eq_mul_inv,one_mul] at h ⊢
  norm_num at h
  linarith [inv_pos.mpr hu]

end
end Brennan

namespace Brennan
noncomputable section
open Finset

def primes (a b : ℕ) := (Ico a b).filter Nat.Prime

lemma mem_primes {a b p : ℕ} : p ∈ primes a b ↔ a ≤ p ∧ p < b ∧ p.Prime := by
  simp only [primes,mem_filter,mem_Ico,and_assoc]

def invSq (p : ℕ) : ℝ := 1/(p:ℝ)^2
def fast (p : ℕ) := if p≤40 then decide p.Prime else p.gcd (Nat.factorial 40) == 1
def sumN (a b : ℕ) :=
  (((List.range' a (b-a)).filter fast).map (fun p => 1000000000/(p*p)+1)).sum

lemma to_real (a b : ℕ) : (∑ p ∈ primes a b, invSq p) * 1000000000 ≤ (sumN a b:ℝ) := by
  unfold sumN
  have hd : ((List.range' a (b-a)).filter fast).Nodup :=
    List.Nodup.filter _ (List.nodup_range')
  rw [← List.sum_toFinset (fun p => 1000000000/(p*p)+1) hd,sum_mul,Nat.cast_sum]
  have he : primes a b ⊆ ((List.range' a (b-a)).filter fast).toFinset := by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := mem_primes.mp hp
    rw [List.mem_toFinset,List.mem_filter,List.mem_range']
    refine ⟨⟨p-a,by omega,by omega⟩,?_⟩
    unfold fast;split
    · exact decide_eq_true h3
    · rw [beq_iff_eq]
      exact h3.coprime_iff_not_dvd.mpr (by rw [h3.dvd_factorial];omega)
  refine (sum_le_sum (s:=primes a b) (g:=fun p => (((1000000000/(p*p)+1):ℕ):ℝ))
    fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg he (by intros;positivity))
  have ht := (mem_primes.mp hp).2.2.pos
  rw [invSq,div_mul_eq_mul_div, one_mul,div_le_iff₀ (by positivity : 0<(p:ℝ)^2),sq,mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ 1000000000 (Nat.mul_pos ht ht)).le

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma table_sum :
    sumN 5 11 ≤ 60410000 ∧ sumN 5 20 ≤ 80830000 ∧
    sumN 20 65 ≤ 7360000 ∧ sumN 65 260 ≤ 2390000 ∧
    sumN 11 1500 ≤ 30650000 ∧ sumN 260 1500 ≤ 510000 := by decide +kernel

lemma first_sums :
    (∑ p ∈ primes 5 11, invSq p) ≤ 0.06041 ∧
    (∑ p ∈ primes 5 20, invSq p) ≤ 0.08083 ∧
    (∑ p ∈ primes 20 65, invSq p) ≤ 0.00736 ∧
    (∑ p ∈ primes 65 260, invSq p) ≤ 0.00239 ∧
    (∑ p ∈ primes 11 1500, invSq p) ≤ 0.03065 ∧
    (∑ p ∈ primes 260 1500, invSq p) ≤ 0.00051 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := table_sum
  have cv (a b n : ℕ) (h : sumN a b ≤ n) :
      (∑ p ∈ primes a b, invSq p) * 1000000000 ≤ (n:ℝ) :=
    (to_real a b).trans (Nat.cast_le.mpr h)
  have mk (a b n : ℕ) (x : ℝ) (hn : sumN a b ≤ n) (hx : (n:ℝ) ≤ x*1000000000) :
      (∑ p ∈ primes a b, invSq p) ≤ x :=
    le_of_mul_le_mul_right ((cv a b n hn).trans hx) (by norm_num)
  exact ⟨mk _ _ _ _ h1 (by norm_num),mk _ _ _ _ h2 (by norm_num),
    mk _ _ _ _ h3 (by norm_num),mk _ _ _ _ h4 (by norm_num),
    mk _ _ _ _ h5 (by norm_num),mk _ _ _ _ h6 (by norm_num)⟩

lemma sum_from {s : Finset ℕ} {a : ℕ} (hs : ∀ p ∈ s, a ≤ p ∧ p.Prime) :
    (∑ p ∈ s, invSq p) ≤ (∑ p ∈ primes a 1500, invSq p) + 0.00014 := by
  rw [←sum_filter_add_sum_filter_not s (· < 1500)]
  apply add_le_add
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by unfold invSq; positivity)
    intro p hp
    obtain ⟨hp,hlt⟩ := mem_filter.mp hp
    exact mem_primes.mpr ⟨(hs p hp).1,hlt,(hs p hp).2⟩
  · let U := ((s.sup id:ℕ):ℝ)+1500
    have hu : 1499 ≤ U := by
      unfold U
      have : (0:ℝ) ≤ (s.sup id:ℕ) := by positivity
      linarith
    refine (reciprocal_tail (s:=s.filter (fun p => ¬p<1500)) (by norm_num : (13:ℝ) ≤ 1499) hu ?_).trans (by norm_num)
    intro p hp
    obtain ⟨hp,hge⟩ := mem_filter.mp hp
    refine ⟨(hs p hp).2,by exact_mod_cast (show 1499 < p by omega),?_⟩
    unfold U
    have hp' : (p:ℝ) ≤ (s.sup id:ℕ) := by exact_mod_cast le_sup (f:=id) hp
    linarith

end
end Brennan

/-! ## Squares on one side and common primes through 0.06√q -/

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

def low (q : ℕ) := 0.06 * Real.sqrt q
def high (q : ℕ) := 11 * Real.sqrt q
def tailSq (q : ℕ) := (primes 11 q).filter fun p : ℕ => (p:ℝ) ≤ Real.sqrt q
def tailSmall (q : ℕ) := (primes 260 q).filter fun p : ℕ => (p:ℝ) ≤ low q
def earlySq (q : ℕ) (z : Point q) := ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p*p < q ∧ leftSq p z
def earlyJoint (q : ℕ) (z : Point q) := ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p<q ∧ (p:ℝ) ≤ low q ∧ joint p z

lemma left_few (h : Sizes q) (hw : KW q) :
    Cap q (fun z => ∃ p ∈ primes 5 11, leftSq p z) 0.0341 := by
  have hs := cap_sum (primes 5 11) (leftSq (q:=q))
      (fun p => 0.5*invSq p+0.001925) (by
    intro p hp
    obtain ⟨hl,_,hp⟩ := mem_primes.mp hp
    simpa only [invSq,one_div,div_eq_mul_inv,one_mul] using small_square h hw hp hl)
  apply hs.raise
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,show (primes 5 11).card = 2 by decide +kernel]
  push_cast
  linarith only [first_sums.1]

lemma left_many (h : Sizes q) :
    Cap q (fun z => ∃ p ∈ tailSq q, leftSq p z) 0.0253 := by
  have hs := cap_sum (tailSq q) (leftSq (q:=q)) (fun p => 0.816*invSq p+6/(q:ℝ)) (by
    intro p hp
    obtain ⟨hl,_,hp⟩ := mem_primes.mp (mem_filter.mp hp).1
    simpa only [invSq,one_div,div_eq_mul_inv,one_mul] using big_square h hp (by omega))
  apply hs.raise
  have hu := count_total (s:=tailSq q) (show 13 ≤ Real.sqrt q by linarith [h.root]) (by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact ⟨(mem_primes.mp hp).2.2,hp'⟩)
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hc : ((tailSq q).card:ℝ)*(6/q) ≤ 0.00009 := by
    rw [← mul_div_assoc,div_le_iff₀ hq]
    nlinarith [h.root,Real.sq_sqrt hq.le]
  have hi := sum_from (s:=tailSq q) (a:=11) (by
    intro p hp
    obtain ⟨hl,_,hp⟩ := mem_primes.mp (mem_filter.mp hp).1
    exact ⟨hl,hp⟩)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  linarith only [first_sums.2.2.2.2.1,hi,hc]

lemma left_cost (h : Sizes q) (hw : KW q) : Cap q (earlySq q) 0.0594 := by
  refine ((left_few h hw).add (left_many h)).weaken ?_ (by norm_num)
  rintro z _ ⟨p,hp,hl,hs,he⟩
  by_cases hu : p<11
  · exact Or.inl ⟨p,mem_primes.mpr ⟨hl,hu,hp⟩,he⟩
  have hq : p < q := lt_of_le_of_lt (Nat.le_mul_of_pos_left p hp.pos) hs
  have hpq : (p:ℝ) ≤ Real.sqrt q := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq];exact_mod_cast hs.le
  exact Or.inr ⟨p,mem_filter.mpr ⟨mem_primes.mpr ⟨by omega,hq,hp⟩,hpq⟩,he⟩

lemma joint_few (h : Sizes q) (hw : KW q) :
    Cap q (fun z => ∃ p ∈ primes 5 20, joint p z) 0.0521 := by
  have hs := cap_sum (primes 5 20) (joint (q:=q))
      (fun p => 0.5*invSq p+0.001925) (by
    intro p hp
    obtain ⟨hl,_,hp⟩ := mem_primes.mp hp
    simpa only [invSq,one_div,div_eq_mul_inv,one_mul] using small_shared h hw hp hl)
  apply hs.raise
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,show (primes 5 20).card = 6 by decide +kernel]
  push_cast
  linarith only [first_sums.2.1]

lemma joint_next (h : Sizes q) (hw : KW q) :
    Cap q (fun z => ∃ p ∈ primes 20 65, joint p z) 0.0171 := by
  have hs := cap_sum (primes 20 65) (joint (q:=q))
      (fun p => invSq p+0.000963) (by
    intro p hp
    exact joint_mass (small_raw h hw (mem_primes.mp hp).2.2.pos))
  apply hs.raise
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show (primes 20 65).card = 10 by decide +kernel]
  push_cast
  linarith only [first_sums.2.2.1]

end
end Brennan

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

lemma joint_rest (h : Sizes q) (hw : KW q) :
    Cap q (fun z => (∃ p ∈ primes 65 260, joint p z) ∨
      ∃ p ∈ tailSmall q, joint p z) 0.0773 := by
  have h1 := cap_sum (primes 65 260) (joint (q:=q))
      (fun p => 1.495*(4*invSq p + 4/Real.sqrt q)) (by
    intro p hp
    obtain ⟨hl,hu,_⟩ := mem_primes.mp hp
    have := h.big
    convert med_shared (p:=p) h hw (by decide : 0<1) (by omega) (by omega) using 1
    unfold invSq;push_cast;ring)
  have h2 := cap_sum (tailSmall q) (joint (q:=q))
      (fun p => 1.495*(9*invSq p + 3/Real.sqrt q)) (by
    intro p hp
    obtain ⟨hl,hu,_⟩ := mem_primes.mp (mem_filter.mp hp).1
    convert med_shared (p:=p) h hw (by decide : 0<2) (by omega) hu using 1
    unfold invSq;push_cast;ring)
  apply (h1.add h2).raise
  have hcnt := count_260 (s:=tailSmall q) (show 259 ≤ low q by unfold low;linarith [h.root]) (by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,_,hp⟩ := mem_primes.mp hp
    exact ⟨hp,hl,hp'⟩)
  have hi := sum_from (s:=tailSmall q) (a:=260) (by
    intro p hp
    obtain ⟨hl,_,hp⟩ := mem_primes.mp (mem_filter.mp hp).1
    exact ⟨hl,hp⟩)
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    show (primes 65 260).card = 37 by decide +kernel]
  have hc : (37:ℝ)*(4/Real.sqrt q)+((tailSmall q).card:ℝ)*(3/Real.sqrt q) ≤ 0.036 :=
    by
      rw [←mul_div_assoc,←mul_div_assoc,←add_div,
        div_le_iff₀ (by linarith [h.root] : 0<Real.sqrt q)]
      unfold low at hcnt
      linarith [h.root]
  push_cast
  linarith only [hc,hi, first_sums.2.2.2.1, first_sums.2.2.2.2.2]

lemma joint_cost (h : Sizes q) (hw : KW q) : Cap q (earlyJoint q) 0.1465 := by
  refine (((joint_few h hw).add (joint_next h hw)).add (joint_rest h hw)).weaken ?_ (by norm_num)
  rintro z _ ⟨p,hp,hl,hq,hp',he⟩
  rcases lt_or_ge p 20 with h20|h20
  · exact .inl (.inl ⟨p,mem_primes.mpr ⟨hl,h20,hp⟩,he⟩)
  rcases lt_or_ge p 65 with h65|h65
  · exact .inl (.inr ⟨p,mem_primes.mpr ⟨h20,h65,hp⟩,he⟩)
  rcases lt_or_ge p 260 with h260|h260
  · exact .inr (.inl ⟨p,mem_primes.mpr ⟨h65,h260,hp⟩,he⟩)
  exact .inr (.inr ⟨p,mem_filter.mpr ⟨mem_primes.mpr ⟨h260,hq,hp⟩,hp'⟩,he⟩)

end
end Brennan

/-! ## Common prime divisors above 11√q -/

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

lemma same_coords {t u : Point q} (h₁ : t.1.val=u.1.val) (h₂ : t.2.val=u.2.val) :
    t=u := Prod.ext (ZMod.val_injective q h₁) (ZMod.val_injective q h₂)

lemma hyp_congr {z : Point q} (hz : z ∈ hyp q) {p a b : ℕ}
    (ha : z.1.val = p*a) (hb : z.2.val = p*b) :
    (p:ZMod q)^2 * ↑(a*b) = -1 := by
  have hh : ((z.1.val:ZMod q)*(z.2.val:ZMod q)) = -1 := by
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mem_hyp.mp hz]
  rw [ha,hb] at hh
  push_cast at hh ⊢
  linear_combination hh

lemma one_root {p r n : ℕ} (hp : 0 < p) (hpq : p<q) (hrq : r<q)
    (ha : (p:ZMod q)^2 * ↑n = -1) (hb : (r:ZMod q)^2 * ↑n = -1)
    (he : 2*p ≤ q ↔ 2*r ≤ q) : p=r := by
  have hn : (n:ZMod q) ≠ 0 := by intro h; simp [h] at ha
  have hx := mul_right_cancel₀ hn (ha.trans hb.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h|h
  · apply_fun ZMod.val at h
    simpa only [ZMod.val_natCast_of_lt hpq,ZMod.val_natCast_of_lt hrq] using h
  · have hd : q ∣ p+r := by
      rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,h,neg_add_cancel]
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
    omega

def huge (q : ℕ) (z : Point q) := ∃ p : ℕ,
  high q < (p:ℝ) ∧ p ∣ z.1.val ∧ p ∣ z.2.val

lemma small_cofactor {p a : ℕ} (h : high q < (p:ℝ)) (ha : 0<a) (hlt : p*a<q) :
    a ≤ ⌊Real.sqrt q / 11⌋₊ := by
  apply Nat.le_floor
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hr := Real.sqrt_pos.mpr hq
  have he : (p:ℝ)*a < q := by exact_mod_cast hlt
  unfold high at h
  have ht := mul_lt_mul_of_pos_right h (by exact_mod_cast ha : (0:ℝ)<a)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<11)]
  apply le_of_mul_le_mul_left _ hr
  nlinarith [Real.sq_sqrt hq.le]

lemma huge_count (s : Finset (Point q)) (hs : s ⊆ hyp q) (hh : ∀ z ∈ s, huge q z) :
    s.card ≤ ⌊Real.sqrt q/11⌋₊^2 + 1 := by
  have he (z : Point q) (hz : z ∈ s) : ∃ p a b : ℕ,
      high q < (p:ℝ) ∧ 0<p ∧ 0<a ∧ 0<b ∧ z.1.val=p*a ∧ z.2.val=p*b := by
    obtain ⟨p,hp,⟨a,ha⟩,⟨b,hb⟩⟩ := hh z hz
    obtain ⟨hx,hy⟩ := hyp_pos (hs hz)
    rw [ha] at hx
    rw [hb] at hy
    exact ⟨p,a,b,hp,Nat.pos_of_mul_pos_right hx,Nat.pos_of_mul_pos_left hx,
      Nat.pos_of_mul_pos_left hy,ha,hb⟩
  choose! p a b ht hp ha hb hx hy using he
  let f (z : Point q) := if 2*p z ≤ q then (a z,b z) else (0,0)
  let S := Icc 1 ⌊Real.sqrt q/11⌋₊
  have h₁ (z) (hz : z ∈ s) : p z*a z<q := (hx z hz) ▸ z.1.val_lt
  have h₂ (z) (hz : z ∈ s) : p z*b z<q := (hy z hz) ▸ z.2.val_lt
  have hover (z) (hz : z ∈ s) (hg : ¬2*p z ≤ q) : a z = 1 ∧ b z = 1 := by
    constructor
    · by_contra hn
      have := Nat.mul_le_mul_left (p z) (show 2≤a z by have := ha z hz;omega)
      have := h₁ z hz
      omega
    · by_contra hn
      have := Nat.mul_le_mul_left (p z) (show 2≤b z by have := hb z hz;omega)
      have := h₂ z hz
      omega
  have hm : Set.MapsTo f ↑s ↑(insert (0,0) (S ×ˢ S)) := by
    intro z hz
    simp only [f,mem_coe,mem_insert,mem_product,S,mem_Icc]
    split
    · exact Or.inr ⟨⟨ha z hz,small_cofactor (ht z hz) (ha z hz) (h₁ z hz)⟩,
        ⟨hb z hz,small_cofactor (ht z hz) (hb z hz) (h₂ z hz)⟩⟩
    · exact Or.inl rfl
  have hi : Set.InjOn f ↑s := by
    intro z hz w hw heq
    have hr : (2*p z ≤ q ↔ 2*p w ≤ q) ∧ a z = a w ∧ b z = b w := by
      unfold f at heq
      split_ifs at heq with H G G
      · exact ⟨iff_of_true H G,Prod.mk.inj heq⟩
      · exact (ha z hz).ne' (Prod.mk.inj heq).1 |>.elim
      · exact (ha w hw).ne' (Prod.mk.inj heq.symm).1 |>.elim
      · have e := hover z hz H
        have e' := hover w hw G
        exact ⟨iff_of_false H G,e.1.trans e'.1.symm,e.2.trans e'.2.symm⟩
    have lp (x) (hy : x ∈ s) : p x < q :=
      (Nat.le_mul_of_pos_right _ (ha x hy)).trans_lt (h₁ x hy)
    have hw' := hyp_congr (hs hw) (hx w hw) (hy w hw)
    rw [←hr.2.1,←hr.2.2] at hw'
    have eq := one_root (hp z hz) (lp z hz) (lp w hw)
      (hyp_congr (hs hz) (hx z hz) (hy z hz)) hw' hr.1
    apply same_coords
    · rw [hx z hz,hx w hw,eq,hr.2.1]
    · rw [hy z hz,hy w hw,eq,hr.2.2]
  refine (card_le_card_of_injOn f hm hi).trans ((card_insert_le _ _).trans ?_)
  simp [S,card_product,Nat.card_Icc,sq]

lemma huge_cost (h : Sizes q) : Cap q (huge q) 0.0125 := by
  intro s hs hh
  have hc : (s.card:ℝ) ≤ (⌊Real.sqrt q/11⌋₊:ℝ)^2 + 1 := by exact_mod_cast huge_count s hs hh
  have hs' : (∑ z ∈ s, weight z) ≤ s.card := by
    simpa using sum_le_sum (s:=s) (f:=weight) (g:=fun _ => (1:ℝ)) (fun z _ => weight_le_one z)
  have hl := Nat.floor_le (by positivity : 0 ≤ Real.sqrt q/11)
  have hq : (196000000:ℝ) ≤ q := by exact_mod_cast h.big
  nlinarith [h.scale_le,Real.sq_sqrt (show (0:ℝ) ≤ q by positivity),
    pow_le_pow_left₀ (by positivity) hl 2]

end
end Brennan

/-! ## The intermediate range of common prime divisors -/

namespace Brennan
noncomputable section
open Finset

/-! The divisor weight for the range of common primes around √q.
The coefficients majorize the loss at primes below 2^5 when bounding
the number of squarefree divisors by the fifth root of the radical. -/

def smallP : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}

def coeff : ℕ → ℕ
  | 2 => 149
  | 3 => 122
  | 5 => 90
  | 7 => 72
  | 11 => 48
  | 13 => 40
  | 17 => 27
  | 19 => 22
  | 23 => 14
  | 29 => 4
  | 31 => 2
  | _ => 0

def u (r : ℕ) : ℝ := (coeff r:ℝ) / 200

def D (A : Finset ℕ) (n : ℕ) : ℝ := ∏ r ∈ A, if r ∣ n then 1+u r else 1

lemma u_nonneg (r : ℕ) : 0 ≤ u r := by unfold u; positivity

lemma D_nonneg (A : Finset ℕ) (n : ℕ) : 0 ≤ D A n := by
  apply prod_nonneg
  intro r _
  have := u_nonneg r
  split <;> positivity

lemma smallP_info : ∀ r ∈ smallP, Nat.Prime r ∧ r < 32 := by decide

set_option maxHeartbeats 1000000 in
lemma u_mean : (∏ r ∈ smallP, (1+u r/r)) ≤ 2 := by
  norm_num [smallP,prod_insert,u,coeff]

set_option maxHeartbeats 1000000 in
lemma u_loss : (∏ r ∈ smallP, (1+u r)) ≤ 11.5 := by
  norm_num [smallP,prod_insert,u,coeff]

lemma u_lower (r : ℕ) (hr : Nat.Prime r) : (2:ℝ)^5 ≤ r*(1+u r)^5 := by
  by_cases h : r < 32
  · have hk : ∀ a : Fin 32, Nat.Prime a.val →
        32*200^5 ≤ a.val*(200+coeff a.val)^5 := by decide +kernel
    have hc : (32:ℝ)*200^5 ≤ (r:ℝ)*(200+coeff r)^5 := by
      exact_mod_cast hk ⟨r,h⟩ hr
    unfold u
    linarith
  · have h₁ : (32:ℝ) ≤ r := by exact_mod_cast le_of_not_gt h
    have h₂ : (1:ℝ) ≤ (1+u r)^5 := one_le_pow₀ (by linarith [u_nonneg r])
    norm_num
    nlinarith

lemma D_primeFactors {n : ℕ} (hn : n ≠ 0) :
    D smallP n = ∏ r ∈ n.primeFactors, (1+u r) := by
  unfold D
  rw [←prod_filter]
  refine prod_subset (fun r hr => ?_) (fun r hr hnot => ?_)
  · obtain ⟨hr,hd⟩ := mem_filter.mp hr
    exact Nat.mem_primeFactors.mpr ⟨(smallP_info r hr).1,hd,hn⟩
  · have hs : r ∉ smallP := fun h => hnot (mem_filter.mpr ⟨h,Nat.dvd_of_mem_primeFactors hr⟩)
    have hc : coeff r = 0 := by
      simp only [smallP,mem_insert,mem_singleton,not_or] at hs
      unfold coeff
      split <;> simp_all
    simp [u,hc]

lemma fifth_pf {n : ℕ} (hn : n ≠ 0) :
    ((2:ℝ)^n.primeFactors.card)^5 ≤
    (∏ r ∈ n.primeFactors, (r:ℝ)) * (D smallP n)^5 := by
  rw [D_primeFactors hn,←prod_pow,←prod_mul_distrib,←prod_const,←prod_pow]
  exact prod_le_prod (by intros; positivity) fun r hr => u_lower r (Nat.prime_of_mem_primeFactors hr)

end
end Brennan

namespace Brennan
noncomputable section
open Finset

/-- Spacing in one residue class, including the endpoint error. -/
lemma spaced_card {d : ℕ} {s : Finset ℕ} {B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (hb : ∀ n ∈ s, (n:ℝ) ≤ B) (hm : ∀ n ∈ s, ∀ m ∈ s, d ∣ n - m) :
    (s.card:ℝ) ≤ B/d+1 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let k := ⌊B/d⌋₊
  have hmap : Set.MapsTo (fun n : ℕ => n/d) ↑s ↑(range (k+1)) := by
    intro n hn
    rw [mem_coe,mem_range,Nat.lt_succ_iff]
    exact Nat.le_floor (Nat.cast_div_le.trans (div_le_div_of_nonneg_right (hb n hn) hd'.le))
  have hle {n m} (hn : n ∈ s) (he : n/d = m/d) (hh : m ∈ s) : n ≤ m := by
    by_contra! h
    have hx := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (hm n hn m hh)
    have ha := Nat.div_add_mod n d
    rw [he] at ha
    have := Nat.mul_div_le m d
    have := Nat.mod_lt n hd
    omega
  have hc := card_le_card_of_injOn _ hmap (fun n hn m hh he =>
    le_antisymm (hle hn he hh) (hle hh he.symm hn))
  rw [card_range] at hc
  have hh : (s.card:ℝ) ≤ k+1 := by exact_mod_cast hc
  exact hh.trans (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ B/d)) _)

/-- Average the divisor weight recursively. On imposing r ∣ n the spacing
is multiplied by r, but the single endpoint error remains unchanged. -/
lemma D_average (A : Finset ℕ) {d : ℕ} {s : Finset ℕ} {B : ℝ} (hd : 0<d)
    (ha : ∀ r ∈ A, Nat.Prime r ∧ r.Coprime d) (hB : 0 ≤ B)
    (hb : ∀ n ∈ s, (n:ℝ) ≤ B) (hm : ∀ n ∈ s, ∀ m ∈ s, d ∣ n - m) :
    ∑ n ∈ s, D A n ≤ B/d*(∏ r ∈ A, (1+u r/r)) + ∏ r ∈ A, (1+u r) := by
  induction A using Finset.induction_on generalizing s d with
  | empty =>
    simpa [D] using spaced_card hd hB hb hm
  | @insert r A hr ih =>
    obtain ⟨hp,hc⟩ := ha r (mem_insert_self ..)
    have ha' (x) (hx : x ∈ A) := ha x (mem_insert_of_mem hx)
    have ht (x) (hx : x ∈ A) : Nat.Prime x ∧ x.Coprime (d*r) :=
      ⟨(ha' x hx).1, Nat.coprime_mul_iff_right.mpr ⟨(ha' x hx).2,
        (Nat.coprime_primes (ha' x hx).1 hp).mpr (by rintro rfl; exact hr hx)⟩⟩
    have he : ∑ n ∈ s, D (insert r A) n =
        ∑ n ∈ s, D A n + u r * ∑ n ∈ s with r ∣ n, D A n := by
      rw [sum_filter,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      simp only [D,prod_insert hr]
      split <;> ring
    rw [he,prod_insert hr,prod_insert hr]
    refine (add_le_add (ih hd ha' hb hm)
      (mul_le_mul_of_nonneg_left (ih (Nat.mul_pos hd hp.pos) ht (s:=s.filter (r ∣ ·))
        (fun n hn => hb n (mem_filter.mp hn).1) ?_) (u_nonneg r))).trans ?_
    · intro n hn m hmt
      obtain ⟨hn,hnd⟩ := mem_filter.mp hn
      obtain ⟨hmt,hmd⟩ := mem_filter.mp hmt
      exact hc.symm.mul_dvd_of_dvd_of_dvd (hm n hn m hmt) (Nat.dvd_sub hnd hmd)
    · rw [Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv]
      exact le_of_eq (by ring)

end
end Brennan

namespace Brennan
noncomputable section
open Finset

lemma small_rad {n : ℕ} (hs : ¬∃ r ∈ n.primeFactors, 11 ≤ r) :
    (∏ r ∈ n.primeFactors, (r:ℝ)) ≤ 210 := by
  have hh : n.primeFactors ⊆ {2,3,5,7} := by
    intro r hr
    have hh : r < 11 := lt_of_not_ge fun h => hs ⟨r,hr,h⟩
    have : ∀ x : Fin 11, x.val.Prime → x.val ∈ ({2,3,5,7} : Finset ℕ) := by decide
    exact this ⟨r,hh⟩ (Nat.prime_of_mem_primeFactors hr)
  refine (prod_le_prod_of_subset_of_one_le hh (fun r _ => Nat.cast_nonneg r)
    (fun r hr _ => ?_)).trans ?_
  · simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> norm_num
  · norm_num [prod_insert]

lemma fifth_amt {n : ℕ} {Y b : ℝ} (hY : 1024 ≤ Y) (hn : 0 < n) (hsize : (n:ℝ) ≤ Y^2)
    (hb : 0 ≤ b) (hc : b ≤ (2:ℝ)^n.primeFactors.card)
    (hpair : ∀ r ∈ n.primeFactors, 11 ≤ r → 2*b ≤ (2:ℝ)^n.primeFactors.card) :
    b ≤ (Y^(0.4:ℝ)/2) * D smallP n := by
  have hy : 0 ≤ Y := by linarith
  have hp : (Y^(0.4:ℝ))^5 = Y^2 := by
    rw [←Real.rpow_mul_natCast hy]
    norm_num
  have hd := D_nonneg smallP n
  have h : 2*b ≤ Y^(0.4:ℝ) * D smallP n := by
    apply le_of_pow_le_pow_left₀ (show (5:ℕ)≠0 by decide) (by positivity)
    rw [mul_pow (Y^(0.4:ℝ)),hp]
    by_cases hs : ∃ r ∈ n.primeFactors, 11 ≤ r
    · obtain ⟨r,hr,hbig⟩ := hs
      have hu : (∏ r ∈ n.primeFactors, (r:ℝ)) ≤ n := by
        rw [←Nat.cast_prod (R:=ℝ) (fun r : ℕ => r)]
        exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
      exact (pow_le_pow_left₀ (by linarith) (hpair r hr hbig) 5).trans
        ((fifth_pf hn.ne').trans (mul_le_mul_of_nonneg_right (hu.trans hsize) (by positivity)))
    · have ht : (2:ℝ)^5 * (∏ r ∈ n.primeFactors, (r:ℝ)) ≤ Y^2 := by
        nlinarith [small_rad hs]
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hb hc 5).trans (fifth_pf hn.ne'))
        (by norm_num : (0:ℝ)≤2^5)).trans ?_
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (by positivity)
  linarith

end
end Brennan

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ}

def aPart (p : ℕ) (z : Point q) := z.1.val/p
def bPart (p : ℕ) (z : Point q) := z.2.val/p
def factors (p : ℕ) (z : Point q) := (aPart p z).primeFactors

structure AtProduct (p n : ℕ) (z : Point q) : Prop where
  sf : Squarefree (aPart p z)
  x : z.1.val = p*aPart p z
  y : z.2.val = p*bPart p z
  total : aPart p z*bPart p z = n

variable {n p r : ℕ} {z w : Point q}

lemma AtProduct.prod (hz : AtProduct p n z) : (∏ i ∈ factors p z, i) = aPart p z :=
  Nat.prod_primeFactors_of_squarefree hz.sf

lemma AtProduct.sub (hz : AtProduct p n z) (hn : 0 < n) :
    factors p z ⊆ n.primeFactors :=
  Nat.primeFactors_mono ⟨_,hz.total.symm⟩ hn.ne'

variable [Fact q.Prime]

lemma AtProduct.unique (hz : AtProduct p n z) (hw : AtProduct p n w)
    (he : factors p z = factors p w) : z = w := by
  have ha : aPart p z = aPart p w := by rw [←hz.prod,←hw.prod,he]
  have hb : bPart p z = bPart p w := (Nat.mul_right_inj hz.sf.ne_zero).mp
    (by rw [hz.total,ha,hw.total])
  apply same_coords
  · rw [hz.x,hw.x,ha]
  · rw [hz.y,hw.y,hb]

/-- If the assignments of one prime differ, the smaller x and the smaller y
lie on opposite points. Each is small enough for the linear weight bound. -/
lemma two_weights (hr : 11 ≤ r) (hz : AtProduct p n z) (hw : AtProduct p n w)
    (he : (factors p z).erase r = (factors p w).erase r)
    (hh : r ∉ factors p z) (hg : r ∈ factors p w) :
    weight z + weight w ≤ 1 := by
  have ha : aPart p w = r*aPart p z := by
    rw [erase_eq_of_notMem hh] at he
    rw [←hw.prod,←hz.prod,he]
    exact (mul_prod_erase _ (fun r => r) hg).symm
  have hb : bPart p z = r*bPart p w := by
    apply (Nat.mul_right_inj hz.sf.ne_zero).mp
    rw [hz.total,←mul_assoc,mul_comm (aPart p z),←ha,hw.total]
  have hx : 11*z.1.val ≤ q := by
    refine (Nat.mul_le_mul_right _ hr).trans (le_trans (le_of_eq ?_) w.1.val_lt.le)
    rw [hz.x,hw.x,ha]; ring
  have hy : 11*w.2.val ≤ q := by
    refine (Nat.mul_le_mul_right _ hr).trans (le_trans (le_of_eq ?_) z.2.val_lt.le)
    rw [hz.y,hw.y,hb]; ring
  unfold weight
  have h₁ := mul_le_mul (wt_half _ hx) (wt_le_one z.2) (wt_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (wt_le_one w.1) (wt_half _ hy) (wt_nonneg _) zero_le_one
  linarith

lemma group_weight (hr : 11 ≤ r) (s : Finset (Point q)) (hs : ∀ z ∈ s, AtProduct p n z)
    (he : ∀ z ∈ s, ∀ w ∈ s, (factors p z).erase r = (factors p w).erase r) :
    ∑ z ∈ s, weight z ≤ 1 := by
  have hu (z) (hz : z ∈ s) (w) (hw : w ∈ s) (h : r ∈ factors p z ↔ r ∈ factors p w) :
      z = w := by
    apply (hs z hz).unique (hs w hw)
    have ha := he z hz w hw
    by_cases hh : r ∈ factors p z
    · rw [←insert_erase hh, ha, insert_erase (h.mp hh)]
    · rwa [erase_eq_of_notMem hh,erase_eq_of_notMem (mt h.mpr hh)] at ha
  by_cases hh : (∃ z ∈ s, r ∉ factors p z) ∧ (∃ w ∈ s, r ∈ factors p w)
  · obtain ⟨⟨z,hz,hf⟩,⟨w,hw,hg⟩⟩ := hh
    have hne : z ≠ w := by rintro rfl;exact hf hg
    have hsub : s ⊆ {z,w} := by
      intro v hv
      simp only [mem_insert,mem_singleton]
      by_cases h : r ∈ factors p v
      · exact Or.inr (hu v hv w hw (iff_of_true h hg))
      · exact Or.inl (hu v hv z hz (iff_of_false h hf))
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => weight_nonneg v)).trans ?_
    rw [sum_pair hne]
    exact two_weights hr (hs z hz) (hs w hw) (he z hz w hw) hf hg
  · have hc : s.card ≤ 1 := by
      apply card_le_one.mpr
      intro z hz w hw
      apply hu z hz w hw
      constructor
      · intro ht
        by_contra h
        exact hh ⟨⟨w,hw,h⟩,⟨z,hz,ht⟩⟩
      · intro ht
        by_contra h
        exact hh ⟨⟨z,hz,h⟩,⟨w,hw,ht⟩⟩
    have hb : ∑ z ∈ s, weight z ≤ s.card := by
      simpa using sum_le_sum (s:=s) (f:=weight) (g:=fun _ => (1:ℝ)) (fun z _ => weight_le_one z)
    exact hb.trans (by exact_mod_cast hc)

end
end Brennan

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

/-- Count the points with fixed p and n=ab, where x=pa and y=pb. -/
lemma fiber_count {p n : ℕ} {Y : ℝ} (hY : 1024 ≤ Y) (hn : 0 < n) (hn' : (n:ℝ) ≤ Y^2)
    (s : Finset (Point q)) (hs : ∀ z ∈ s, AtProduct p n z) :
    ∑ z ∈ s, weight z ≤ (Y^(0.4:ℝ)/2) * D smallP n := by
  refine fifth_amt hY hn hn' (sum_nonneg (fun z _ => weight_nonneg z)) ?_ ?_
  · have hm : Set.MapsTo (factors p) ↑s ↑n.primeFactors.powerset :=
      fun z hz => mem_powerset.mpr ((hs z hz).sub hn)
    have hc := card_le_card_of_injOn _ hm (fun z hz w hw => (hs z hz).unique (hs w hw))
    rw [card_powerset] at hc
    have hb : ∑ z ∈ s, weight z ≤ s.card := by
      simpa using sum_le_sum (s:=s) (f:=weight) (g:=fun _ => (1:ℝ)) (fun z _ => weight_le_one z)
    exact hb.trans (by exact_mod_cast hc)
  · intro r hr h11
    let f := fun z : Point q => (factors p z).erase r
    let S := (n.primeFactors.erase r).powerset
    have hm (z) (hz : z ∈ s) : f z ∈ S :=
      mem_powerset.mpr (erase_subset_erase r ((hs z hz).sub hn))
    have hu : ∑ z ∈ s, weight z ≤ ∑ _ ∈ S, (1:ℝ) := by
      rw [←sum_fiberwise_of_maps_to hm]
      refine sum_le_sum fun t _ => group_weight (p:=p) (n:=n) h11 _
        (fun z hz => hs z (mem_filter.mp hz).1) ?_
      exact fun z hz w hw => (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤2)).trans ?_
    simp only [sum_const,nsmul_eq_mul,mul_one,S,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    rw [←card_erase_add_one hr,pow_succ,mul_comm]

def ab (p : ℕ) (z : Point q) := aPart p z * bPart p z

omit [Fact q.Prime] in
lemma of_repeated {p : ℕ} {z : Point q} (hh : repeated p z) : AtProduct p (ab p z) z :=
  ⟨hh.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hh.2.2.1),
   (Nat.mul_div_cancel' hh.2.2.1).symm,(Nat.mul_div_cancel' hh.2.2.2).symm,rfl⟩

lemma ab_size {p : ℕ} {z : Point q} (hz : z ∈ hyp q) (hh : repeated p z) :
    0 < ab p z ∧ (ab p z:ℝ) ≤ ((q:ℝ)/p)^2 := by
  have t := of_repeated hh
  obtain ⟨hx,hy⟩ := hyp_pos hz
  rw [t.x] at hx
  rw [t.y] at hy
  refine ⟨Nat.mul_pos (Nat.pos_of_mul_pos_left hx) (Nat.pos_of_mul_pos_left hy),?_⟩
  have hval (x : ZMod q) : ((x.val / p:ℕ):ℝ) ≤ (q:ℝ)/p :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast x.val_lt.le)
      (Nat.cast_nonneg _))
  rw [ab,Nat.cast_mul,sq]
  exact mul_le_mul (hval z.1) (hval z.2) (by positivity) (by positivity)

lemma ab_spacing {p : ℕ} {z w : Point q} (hz : z ∈ hyp q) (hw : w ∈ hyp q)
    (ht : repeated p z) (ht' : repeated p w) : q ∣ ab p z - ab p w := by
  have hx : (p:ZMod q)^2 * ↑(ab p z) = -1 :=
    hyp_congr hz (of_repeated ht).x (of_repeated ht).y
  have hy : (p:ZMod q)^2 * ↑(ab p w) = -1 :=
    hyp_congr hw (of_repeated ht').x (of_repeated ht').y
  have hp : (p:ZMod q)^2 ≠ 0 := by intro h; simp [h] at hx
  rcases le_total (ab p w) (ab p z) with h|h
  · exact (Nat.modEq_iff_dvd' h).mp ((ZMod.natCast_eq_natCast_iff' _ _ _).mp
      (mul_left_cancel₀ hp (hy.trans hx.symm)))
  · rw [Nat.sub_eq_zero_of_le h]; exact dvd_zero _

end
end Brennan

namespace Brennan
noncomputable section
open Finset
variable {q : ℕ} [Fact q.Prime]

lemma raw_medium (h : Sizes q) {p : ℕ} (hp : 0 < p) (hu : (p:ℝ) ≤ high q)
    (s : Finset (Point q)) (hs : s ⊆ hyp q) (hh : ∀ z ∈ s, repeated p z) :
    ∑ z ∈ s, weight z ≤ ((q:ℝ)/p)^(0.4:ℝ)/2 * (2*q/(p:ℝ)^2+11.5) := by
  let Y := (q:ℝ)/p
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp
  have hqr : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hY : 1024 ≤ Y := by
    rw [show Y = (q:ℝ)/p from rfl,le_div_iff₀ hpr]
    unfold high at hu
    nlinarith [h.root,Real.sq_sqrt hqr.le]
  let S := s.image (ab p)
  have hn (n) (hn : n ∈ S) : 0 < n ∧ (n:ℝ) ≤ Y^2 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact ab_size (hs hz) (hh z hz)
  have hm (n) (hn : n ∈ S) (m) (hm : m ∈ S) : q ∣ n - m := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
    exact ab_spacing (hs hz) (hs hw) (hh z hz) (hh w hw)
  have hg (r) (hr : r ∈ smallP) : Nat.Prime r ∧ r.Coprime q := by
    obtain ⟨hpr,hl⟩ := smallP_info r hr
    exact ⟨hpr,(Nat.coprime_primes hpr Fact.out).mpr (by have := h.big;omega)⟩
  have hc := D_average smallP (Fact.out : q.Prime).pos hg (sq_nonneg Y)
    (fun n ht => (hn n ht).2) hm
  have hd : ∑ n ∈ S, D smallP n ≤ 2*q/(p:ℝ)^2+11.5 := by
    refine (hc.trans (add_le_add (mul_le_mul_of_nonneg_left u_mean (by positivity))
      u_loss)).trans_eq ?_
    unfold Y; field_simp
  have hmap (z) (hz : z ∈ s) : ab p z ∈ S := mem_image_of_mem _ hz
  rw [←sum_fiberwise_of_maps_to hmap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun n hn' => fiber_count (p:=p) hY (hn n hn').1 (hn n hn').2 _ ?_
  intro z hz
  obtain ⟨ht,he⟩ := mem_filter.mp hz
  rw [←he]
  exact of_repeated (hh z ht)

end
end Brennan

namespace Brennan
noncomputable section
open Finset

def midTerm (R p : ℝ) :=
  R^(0.8:ℝ)*p^(-2.4:ℝ) + 5.75*R^(-1.2:ℝ)*p^(-0.4:ℝ)

lemma midTerm_pos {R p : ℝ} (hr : 0 < R) (hp : 0 < p) : 0 ≤ midTerm R p := by
  unfold midTerm; positivity

lemma midTerm_eq {R p : ℝ} (hr : 0 < R) (hp : 0 < p) :
    (R^2/p)^(0.4:ℝ)/2 * (2*R^2/p^2+11.5) = midTerm R p * R^2 := by
  have h₁ : R^(-1.2:ℝ) = R^(0.8:ℝ)/R^2 := by
    rw [show (-1.2:ℝ) = 0.8-2 by norm_num,Real.rpow_sub hr,Real.rpow_two]
  have h₂ : p^(-2.4:ℝ) = p^(-0.4:ℝ)/p^2 := by
    rw [show (-2.4:ℝ) = -0.4-2 by norm_num,Real.rpow_sub hp,Real.rpow_two]
  have h₃ : (R^2)^(0.4:ℝ) = R^(0.8:ℝ) := by
    rw [←Real.rpow_natCast_mul hr.le]
    norm_num
  rw [Real.div_rpow (sq_nonneg R) hp.le,h₃,midTerm,h₁,h₂,Real.rpow_neg hp.le]
  have : 0 < p^(0.4:ℝ) := by positivity
  field_simp
  ring

variable {q : ℕ} [Fact q.Prime]

lemma mid_cap (h : Sizes q) {p : ℕ} (hp : 0 < p) (hu : (p:ℝ) ≤ high q) :
    Cap q (repeated p) (1.495 * midTerm (Real.sqrt q) p) := by
  intro s hs hh
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp
  have hr : 0 < Real.sqrt q := by linarith [h.root]
  have he := midTerm_eq hr hpr
  rw [Real.sq_sqrt (Nat.cast_nonneg q)] at he
  refine ((raw_medium h hp hu s hs hh).trans_eq he).trans ?_
  rw [mul_comm (1.495:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h.scale_le (midTerm_pos hr hpr)

end
end Brennan

namespace Brennan
noncomputable section
open Finset

lemma root_pow {R : ℝ} (hr : 14000 ≤ R) : R^(-0.6:ℝ) ≤ 1/307 := by
  have hr0 : 0 < R := by linarith
  rw [Real.rpow_neg hr0.le,←one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) hr (by norm_num : (0:ℝ) ≤ 0.6))
  apply le_of_pow_le_pow_left₀ (show (5:ℕ)≠0 by decide) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num)]
  norm_num

lemma low_pow_one : (0.06:ℝ)^(-1.4:ℝ) ≤ 52 := by
  rw [Real.rpow_neg (by norm_num),←one_div]
  rw [div_le_iff₀ (by positivity),←div_le_iff₀' (by norm_num : (0:ℝ)<52)]
  apply le_of_pow_le_pow_left₀ (show (5:ℕ)≠0 by decide) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num)]
  norm_num

lemma low_pow_two : (0.06:ℝ)^(-0.4:ℝ) ≤ 3.1 := by
  rw [Real.rpow_neg (by norm_num),←one_div]
  rw [div_le_iff₀ (by positivity),←div_le_iff₀' (by norm_num : (0:ℝ)<3.1)]
  apply le_of_pow_le_pow_left₀ (show (5:ℕ)≠0 by decide) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num)]
  norm_num

lemma high_pow : (11:ℝ)^(0.6:ℝ) ≤ 4.22 := by
  apply le_of_pow_le_pow_left₀ (show (5:ℕ)≠0 by decide) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num)]
  norm_num

end
end Brennan

namespace Brennan
noncomputable section
open Finset

lemma medium_first {s : Finset ℕ} {R : ℝ} (hr : 14000 ≤ R)
    (hs : ∀ p ∈ s, p.Prime ∧ 0.06*R < p ∧ (p:ℝ) ≤ 11*R) :
    R^(0.8:ℝ)*(∑ p ∈ s, (p:ℝ)^(-2.4:ℝ)) ≤ 0.0262 := by
  have hr0 : 0 < R := by linarith
  have hl : 840 ≤ 0.06*R := by linarith
  have hl0 : 0 < 0.06*R := by linarith
  have h := power_sum (by linarith : 13 ≤ 0.06*R) (by linarith : 0.06*R ≤ 11*R)
    hs (z:= -2.4) (by norm_num) (by norm_num)
  rw [show (-2.4:ℝ)+1 = -1.4 by norm_num,show (0.06*R)^(-2.4:ℝ) =
    (0.06*R)^(-1.4:ℝ)/(0.06*R) by
      rw [show (-2.4:ℝ) = -1.4-1 by norm_num,Real.rpow_sub hl0,Real.rpow_one]] at h
  have he := div_le_div_of_nonneg_left (Real.rpow_nonneg hl0.le (-1.4)) (by norm_num) hl
  have hu : 0 ≤ (11*R)^(-1.4:ℝ) := by positivity
  calc
    _ ≤ R^(0.8:ℝ)*((0.192/1.4+14/840)*(0.06*R)^(-1.4:ℝ)) :=
      mul_le_mul_of_nonneg_left (by
        refine h.trans ?_
        linear_combination 14 * he + 0.192 / 1.4 * hu) (by positivity)
    _ = (0.192/1.4+14/840)*(0.06:ℝ)^(-1.4:ℝ)*R^(-0.6:ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 0.06) hr0.le,
        show (-0.6:ℝ) = 0.8+ -1.4 by norm_num,Real.rpow_add hr0]
      ring
    _ ≤ (0.192/1.4+14/840)*52*(1/307) := by
      gcongr
      · exact low_pow_one
      · exact root_pow hr
    _ ≤ _ := by norm_num

lemma medium_second {s : Finset ℕ} {R : ℝ} (hr : 14000 ≤ R)
    (hs : ∀ p ∈ s, p.Prime ∧ 0.06*R < p ∧ (p:ℝ) ≤ 11*R) :
    R^(-1.2:ℝ)*(∑ p ∈ s, (p:ℝ)^(-0.4:ℝ)) ≤ 0.0045 := by
  have hr0 : 0 < R := by linarith
  have h := power_sum (by linarith : 13 ≤ 0.06*R) (by linarith : 0.06*R ≤ 11*R)
    hs (z:= -0.4) (by norm_num) (by norm_num)
  rw [show (-0.4:ℝ)+1 = 0.6 by norm_num] at h
  have hl : 0 ≤ (0.06*R)^(0.6:ℝ) := by positivity
  have he : R^(-1.2:ℝ)*R^(0.6:ℝ) = R^(-0.6:ℝ) := by
    rw [←Real.rpow_add hr0];norm_num
  have he' : R^(-1.2:ℝ)*R^(-0.4:ℝ) = R^(-0.6:ℝ)/R := by
    rw [←Real.rpow_add hr0,show (-1.2:ℝ)+ -0.4 = -0.6-1 by norm_num,
      Real.rpow_sub hr0,Real.rpow_one]
  calc
    _ ≤ R^(-1.2:ℝ)*(0.192/0.6*(11*R)^(0.6:ℝ)+14*(0.06*R)^(-0.4:ℝ)) :=
      mul_le_mul_of_nonneg_left (by
        refine h.trans ?_
        linear_combination 0.192 / 0.6 * hl) (by positivity)
    _ = (0.192/0.6*(11:ℝ)^(0.6:ℝ)+14/R*(0.06:ℝ)^(-0.4:ℝ))*R^(-0.6:ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 11) hr0.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 0.06) hr0.le]
      linear_combination 0.192/0.6 * (11:ℝ)^(0.6:ℝ)*he + 14*(0.06:ℝ)^(-0.4:ℝ)*he'
    _ ≤ (0.192/0.6*4.22+14/14000*3.1)*(1/307) := by
      gcongr
      · exact high_pow
      · exact low_pow_two
      · exact root_pow hr
    _ ≤ _ := by norm_num

end
end Brennan

/-! ## A squarefree product from the remaining positive mass -/

namespace Brennan
noncomputable section
open Finset

def middle (q : ℕ) := (primes 5 q).filter fun p : ℕ => low q < (p:ℝ) ∧ (p:ℝ) ≤ high q

variable {q : ℕ} [Fact q.Prime]

lemma middle_cost (h : Sizes q) :
    Cap q (fun z => ∃ p ∈ middle q, repeated p z) 0.08 := by
  have hs (p : ℕ) (hp : p ∈ middle q) : Nat.Prime p ∧ low q < p ∧ (p:ℝ) ≤ high q :=
    ⟨(mem_primes.mp (mem_filter.mp hp).1).2.2,(mem_filter.mp hp).2⟩
  have ha := cap_sum (middle q) (repeated (q:=q)) (fun p : ℕ => 1.495*midTerm (Real.sqrt q) p)
    (fun p hp => mid_cap h (hs p hp).1.pos (hs p hp).2.2)
  apply ha.raise
  have h₁ := medium_first h.root hs
  have h₂ := medium_second h.root hs
  simp only [midTerm,←mul_sum,sum_add_distrib]
  linarith only [h₁,h₂]

lemma good_rep {z : Point q} (hz : z ∈ hyp q) (hf : Squarefree (z.1.val*z.2.val)) :
    Rep q := by
  obtain ⟨hx,hy⟩ := hyp_pos hz
  refine ⟨z.1.val*z.2.val,hf,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases hp.dvd_mul.mp hd with h|h
    · exact (Nat.le_of_dvd hx h).trans_lt z.1.val_lt
    · exact (Nat.le_of_dvd hy h).trans_lt z.2.val_lt
  · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mem_hyp.mp hz,neg_add_cancel]
  · rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt z.1.val_lt z.2.val_lt

omit [Fact q.Prime] in
lemma five_le {p : ℕ} {z : Point q} (hp : p.Prime) (he : pre z)
    (hd : p*p ∣ z.1.val*z.2.val) : 5 ≤ p := by
  have h₂ : p ≠ 2 := by rintro rfl;exact he.1 hd
  have h₃ : p ≠ 3 := by rintro rfl;exact he.2 hd
  have h₄ : p ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
  have := hp.two_le
  omega

lemma fault_left {z : Point q} (hx : 0 < z.1.val) (he : pre z)
    (hh : ¬Squarefree z.1.val) : earlySq q z := by
  rw [Nat.squarefree_iff_prime_squarefree] at hh
  push Not at hh
  obtain ⟨p,hp,hd⟩ := hh
  exact ⟨p,hp,five_le hp he (dvd_mul_of_dvd_left hd _),
    (Nat.le_of_dvd hx hd).trans_lt z.1.val_lt,he,hd⟩

lemma faults (hn : ¬ Rep q) (z : Point q) (hz : z ∈ hyp q) (he : pre z) :
    (((earlySq q z ∨ earlySq q z.swap) ∨ earlyJoint q z) ∨
      (∃ p ∈ middle q, repeated p z)) ∨ huge q z := by
  obtain ⟨hx,hy⟩ := hyp_pos hz
  by_cases ha : Squarefree z.1.val
  · by_cases hb : Squarefree z.2.val
    · have hc : ¬z.1.val.Coprime z.2.val :=
        fun h => hn (good_rep hz ((Nat.squarefree_mul h).mpr ⟨ha,hb⟩))
      obtain ⟨p,hp,hd,hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have h5 := five_le hp he (mul_dvd_mul hd hf)
      have hq := (Nat.le_of_dvd hx hd).trans_lt z.1.val_lt
      rcases le_or_gt (p:ℝ) (low q) with hl|hl
      · exact .inl (.inl (.inr ⟨p,hp,h5,hq,hl,he,hd,hf⟩))
      rcases le_or_gt (p:ℝ) (high q) with hu|hu
      · exact .inl (.inr ⟨p,mem_filter.mpr ⟨mem_primes.mpr ⟨h5,hq,hp⟩,hl,hu⟩,ha,hb,hd,hf⟩)
      exact .inr ⟨p,hu,hd,hf⟩
    · have he' : pre z.swap := by simpa only [pre,Prod.fst_swap,Prod.snd_swap,mul_comm] using he
      exact .inl (.inl (.inl (.inr (fault_left hy he' hb))))
  · exact .inl (.inl (.inl (.inl (fault_left hx he ha))))

/-- Uniform range of the analytic estimate. The union of all bad sets has
mass at most 0.3578 times the reference mass, while the initial sift leaves
at least 0.364 times that mass. -/
theorem large (hq : 196000000 ≤ q) : Rep q := by
  classical
  by_contra hn
  have h := sizes hq
  have hw := weil_bound q
  have hs := left_cost h hw
  have hc := ((((hs.add hs.swap).add (joint_cost h hw)).add
    (middle_cost h)).add (huge_cost h))
  have hu := hc ((hyp q).filter pre) (filter_subset ..) (fun z hz =>
    faults hn z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
  rw [pre_mass] at hu
  linarith only [hu,initial h hw,scale_pos (q:=q)]

end
end Brennan

/-! ## Finite range and kernel certificates -/

namespace Brennan
namespace Grid
def dbl (s m : ℕ) := m ||| (m <<< s)
def mask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => dbl (d * 2^t) (mask d t)
def pulse (w d j : ℕ) : ℕ :=
  if w ≤ j then 0 else if w-j ≤ d then 1 <<< j else mask d ((w/d).log2 + 1) <<< j
def itab (k t d : ℕ) : ℕ := (((t >>> (8*(d%k)))%256)*d+1)/k
def ray (m c w d t err : ℕ) : ℕ :=
  let g := m.gcd d
  if c%g = 0 then
    let b := d/g
    let j := ((b - (c/g)%b)*t)%b
    if (m*j+c)%d = 0 then pulse w b j else err
  else 0
def strike (k u v lo w d err : ℕ) : ℕ :=
  ray (210*k) (k*lo-1) w d
    (if d ≤ 209 then (v >>> (8*d))%256 else itab 210 209967825318819964754076004330198445990079130113100749252788641759567664613549153098606278807813777362979443598041491029587989188887127820352615020677824865422152944510297331420797479835381586526813696905437397382747069289774474147508825204182691610162381252929069433373961726952360633087052054285500811103567129799917991494275178855563265065174628686002988042484285939646920632317980560852114097966444738448926744241340486483667213453251049182901538631441966638411418545102308221519453988551421901984000 d * itab k u d) err
def join {α : Type} (ds : List α) (f : α → ℕ) : ℕ :=
  ds.foldl (fun z d => if f d = 0 then z else z ||| f d) 0
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

def bank : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999]
def table : List (ℕ × ℕ × ℕ) := [(1,0,210791866823304337681435495805556457199824714488702240703659808918922109431776982035765926692927936542394486123941354476268443065279442825328469170900589325203668622285308662471702643496081908309108464949449073629597152267139374377726792315174753106770886483398902108955322650978659552443645032156672407227633815757782682770159489780282939939931142854263779389870589838300683301464096897708796450090015472885648047844527926182568360053920100037070233525115195326016700304809602011683061423890274399027200),(2,256,22047554306628550539563255803162890472587594233728879501804460786726657943139258588863512092511181315838780520145696981370053470545666027920402819322214646274222327307228873945409381760562375689536724181676131312657484581414613678294117138866685184159740140618376506104640067852735301290569827376785562115293750064687773322288613583153132658109362517129135338112084361284511280783781108211408849914563796126869172847510092334796818914425499352369859285668204155782358477135864251933458083361305358608891904),(4,16777984,32965935526532701357120200995220284118682661284394399892995056026651074253879375513107303278610411858185354981034830299805625134808679649621876769171685440131588475987055757457195222718617552444915590861592011172850717302594073556753541245688809948807640949041880195158020541551026737587103771226346152445270720271684196987873490637195411341723850318894381677598847381791097972123445299507413969236117297531636195041537903460401086308792721084499937713650185469217597864959321638134783237168092914181472256),(6,1099511629056,7377619409524420585358585369269430310327784286875220320672941654836078606971842505754424312804202488627755876254536790534202339910045155152350055230118378402991464727515447664445165120115320471574904763993754632211994776896987804850793385457199929906040820309114377227267487966917214225122179350656853445798430731477627562158007918276474341619311106964499537837819510320943680949726250374964140605791281977494648756649401102972672026313401980860596792968753992982519036162216443650115948133265597601415168),(8,72060892656699136,38425016248021137095392918170251744697279487649759692241108122732657083983370720746366424915160220435865229655777166832864138434613445395900877204821698022552281947726998193821219321284572323390016147884243230241119635999014289721943095432881908660883978657978678603547487364414067003221242158008481599127178456663614597911984117786289409085620950467759042794872048236388477206707987606491612184150815793410832324567111008134908998218252674313637098476834362374775397829792965358349272065303872860862808064),(3,66048,14726458591773735679891547283452133088842561661107341609606285217760913069088758273983884324911994899773965860238132187052200199480316212812125548589249441670133815512115077587139905542331861129415364169417954494462162010068265719392965327040445111533245298424255862568675850634436224633634977358268245495987276154216526282394905811539981031387960676094610967235463861725045257933195975669663799110758698943926329363098552951773077924112350206993673449789014150164066520972952939205399928524604577025097728),(12,309485010181640735495817984,25623476508156519415401946893565075150609948479797197975881046804578124872551762104334979594664081364195932558420505573532805931453116391896675233788046633808971733201921723020831553360552180616342224868869462559708949718633577309614768516728848822632979405410474475902149645352115988093882186209321875503267635246331055543211819657543385213400239176894247676555504776875486522692344865641994094660725716225274986554710908086669203607200704424366082345624803175845962489872677947574780927663710685441818624),(10,4722870886027961043200,4426571522168216967627218831753907597058309841908430941984749274433760711245366406764081991363287408442184397724277819712070737373535633675487665183962068362834275424094288020811590758315160131769571791883354761994258118166436880320077783520212856185014192433959118134117625733988649704391444932317837433402877548881006662698827768958548965577504316323922457248663172249927967313450062919100910525899694609385689248394792368910289336675608003483921159660347830676112507809117837603670762597935507558105088),(14,20283957042867876609994589736192,3161837352853795500900177546175982508911741270763358697804309173135304109599718762203843907649498794581356226701842438441054761264834469165147507347334345880164287595599094567138907859819182123542256944519068721405481660942626299282914280425554606499209285014557820626972881516397714219542146174738720006644634166684953597118379935402656197938728444039864062024222854080815074474472203893284107958151500515914707675896983014967471682862068069670665045557338769649570146625443845910038455355170497790738432),(16,1329451106313894226169858105943265024,41159477084143624543327037828124938661626350376554941729913244731124651899993868183629815759294858506595197004770176122857314759966023455160475185048399865910267132819197105034563714893485410645958804102640893410688865043434362213795075494034105337707211470572034376579660647255507384353915347180932024148381141325803921733449858251076136945115527192242784143352205417535617833888166533425957036135703942120741777162512537508610180518391534446264173934905602211253800664336990848804869400069418818117566464),(7,285894531810816,6311370614390902478230911557731012327263432776947262944347374987146411666604759354143717343309681469983991639870003290121455993980719291018897530294024722648812377485156598630695993832382279394785686627284068566345435768055811497430294089257699094889394460567674558849531825538777140216532791575679522816674615756959870258137837304553208203323732206341842391299675932417643447219169085128168021368675733939589923455305267213951450542604754597846943582240503512483651197995458637514791178353378934166388736),(18,87112286154870775591920311947512619471104,31728940895805111348487994520686600972122785905687744771959580768277595959170415334140540408593173121848929336433382507001588334040532902212859505030965935435791972612597684707824099765745107128074437862999635407050074471828468848098659993855208519249864463193332020475486824300296687436377134717111011117691590264013067931136997398542157489526688870609119485626769850596892577018721966462437820485097595938670571216460712144980283090797072814058422915287157185725737085452623112830156411145626326600253440),(15,5354557373304320229090542783761920,2945336705385717146708229165981354120051080733563039078887317648133412134567992219387087773675601741151371859546864772081234687146539283334022168423980347443452667999415987766067193707040210933115805942821356740236540930775233331995502968928915334670457787647752123708534299717220054247532024951494975082131085545531490218287594363349856617750510853892938687670852081096782311718904320131433386330483718349007519974864877097606087625959474018763795814740338820764044194264835658631284661992061698968649728),(24,24519928682399785373854495487826137991463395713779504896,12815429739284794688620297811978966892929023954565356805702058442179671531268187018541982055640424542718365483034565372947699315791461837024150857226986322538621623638112568654716054564669442886282689625910697899429861122578857496421960986281562416808797921902911207528891119955244497079982063233340163208024954215463679493231299093414144611934353977697024922005683551124206025945474661948441532831677025061472550980976575032537237659465758369491320232400211251477876746902284272940279790701200308441186304),(11,1237334024196432289139200,225693459042845393534937922573449953854134748460640130730993704972747736446154198384942127695864134631410344100852715028985102721960072278208017674202422328651563445008769993734896749855531499194571369635889277068914744353886925643032183832889687464026424868403042957670689203220689777411642251752525158995681412020352344451831086802413403663356569670744461258691015519452118659442355062417840382435949070750968438359186048045951077211142521417268183129690584466936232306491504734988987428215499280875520)]
def ps : List (ℕ × ℕ) := [(11,1),(13,7),(17,3),(19,1),(23,8),(29,25),(31,22),(37,3),(41,33),(43,17),(47,15),(53,26),(59,34),(61,52),(67,15),(71,47),(73,8),(79,38),(83,17),(89,64),(97,91),(101,38),(103,26),(107,80),(109,68),(113,7),(127,101),(131,68),(137,122),(139,47),(149,22),(151,64),(157,80),(163,111),(167,101),(173,159),(179,52),(181,25),(191,181),(193,159),(197,91),(199,181)]
def stock := (bank.filter (· < 8192)).prod
def extra (lo e : ℕ) :=
  let q := lo + 210*(e/128)
  let k := e%128
  if 8192 < q ∧ 0 < k ∧ stock%(k*q-1) = 0 then 1 <<< (e/128) else 0
def composite (lo w : ℕ) (a : ℕ × ℕ) : ℕ :=
  ray 210 lo w a.1 a.2 0
def bigFirst (k u lo d : ℕ) : ℕ :=
  ((d - (k*lo-1)%d) * (itab 210 209967825318819964754076004330198445990079130113100749252788641759567664613549153098606278807813777362979443598041491029587989188887127820352615020677824865422152944510297331420797479835381586526813696905437397382747069289774474147508825204182691610162381252929069433373961726952360633087052054285500811103567129799917991494275178855563265065174628686002988042484285939646920632317980560852114097966444738448926744241340486483667213453251049182901538631441966638411418545102308221519453988551421901984000 d * itab k u d))%d
def bigBank := bank.filter (· > 29)
def smallBank := bank.filter (· ≤ 29)
def layer (lo w : ℕ) (ku : ℕ × ℕ × ℕ) :=
  let act := strike ku.1 ku.2.1 ku.2.2 lo w
  clear (join (List.range' ku.1 (210-ku.1)) (fun d => act d 0))
    (join smallBank (fun p => act (p*p) (2^w-1)) |||
     join bigBank (fun p => pulse w (p*p) (bigFirst ku.1 ku.2.1 lo (p*p))))
def run (lo w : ℕ) (es : List ℕ) : ℕ :=
  join es (extra lo) ||| join ps (composite lo w) ||| join table (layer lo w)
def checked (lo : ℕ) (es : List ℕ) :=
  run lo 311112 es % (2^311112) == 2^311112-1

end Grid
end Brennan

namespace Brennan.Grid
/- The doubling mask and the pulse lemmas adapt the bit sieve in the A359504.R2.H1 submission #276993, credited there to @irreg, Neal Patel and Dmitry Golubev. The linear congruence sieve, verification by residue modulo 210, and the primorial certificates are new here. -/
theorem testBit_mask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (mask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [mask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [mask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1


theorem pulse_bit {w d j i : ℕ} (hi : i<w) (hd : 0<d) :
    (pulse w d j).testBit i = true ↔ j ≤ i ∧ d ∣ i-j := by
  unfold pulse
  split_ifs with hj hp
  · simp; omega
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro ⟨h,hz⟩; exact ⟨h,hz ▸ dvd_zero _⟩
    · rintro ⟨h,hh⟩; exact ⟨h,Nat.eq_zero_of_dvd_of_lt hh (by omega)⟩
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_mask hd]
    have := lt_mul_two_pow_tB (S:=w) hd
    unfold tB at *
    simp [show i-j < d*2^((w/d).log2 + 1) by omega]


theorem join_bit {α : Type} (ds : List α) (f : α → ℕ) (i : ℕ) :
    (join ds f).testBit i = true ↔ ∃ d ∈ ds, (f d).testBit i = true := by
  have aux (l : List α) (z : ℕ) :
      (l.foldl (fun a d => if f d = 0 then a else a ||| f d) z).testBit i = true ↔
        z.testBit i = true ∨ ∃ d ∈ l, (f d).testBit i = true := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons, ih]
      by_cases h : f a = 0
      · simp [h]
      · simp [h, or_assoc]
  simpa [join] using aux ds 0

theorem all_set {i w : ℕ} (hi : i < w) : Nat.testBit (2^w-1) i = true := by
  simp [Nat.testBit_two_pow_sub_one, hi]


lemma cycle_char {m c d i j : ℕ} (hd : 0 < d) (hlt : j < d/m.gcd d)
    (hj : (m*j+c)%d = 0) :
    d ∣ m*i+c ↔ j ≤ i ∧ d/m.gcd d ∣ i-j := by
  constructor
  · intro hi
    have hm : m*j+c ≡ m*i+c [MOD d] := hj.trans (Nat.mod_eq_zero_of_dvd hi).symm
    have h := (Nat.ModEq.add_right_cancel (Nat.ModEq.refl c) hm).cancel_left_div_gcd hd
    rw [Nat.gcd_comm d m] at h
    have hle : j ≤ i := by
      unfold Nat.ModEq at h
      rw [Nat.mod_eq_of_lt hlt] at h
      exact h ▸ Nat.mod_le i _
    exact ⟨hle,(Nat.modEq_iff_dvd' hle).mp h⟩
  · rintro ⟨hle,hdv⟩
    have hh := Nat.mul_dvd_mul (Nat.gcd_dvd_left m d) hdv
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m d)] at hh
    have h := Nat.dvd_add hh (Nat.dvd_of_mod_eq_zero hj)
    rwa [←add_assoc, ←Nat.mul_add, Nat.sub_add_cancel hle] at h

lemma ray_good {m c w d t i : ℕ} (hi : i<w) (hd : 0<d) (err : ℕ)
    (he : (ray m c w d t err).testBit i ≠ err.testBit i) :
    (ray m c w d t err).testBit i = true ↔ d ∣ m*i+c := by
  let g := m.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right m hd
  have hb : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right m d)) hg
  unfold ray at he ⊢
  dsimp only at he ⊢
  split_ifs at he ⊢ with hc hj
  · rw [pulse_bit hi hb, ← cycle_char hd (Nat.mod_lt _ hb) hj]
  · exact (he rfl).elim
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    intro hm
    have hx := (Nat.gcd_dvd_right m d).trans hm
    exact hc (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_left m d) i)).mpr hx))

lemma ray_sound {m c w d t i : ℕ} (hi : i<w) (hd : 0<d)
    (h : (ray m c w d t 0).testBit i = true) : d ∣ m*i+c := by
  exact (ray_good hi hd (t:=t) 0 (by rw [h,Nat.zero_testBit]; decide)).mp h

lemma ray_complete {m c w d t i : ℕ} (hi : i<w) (hd : 0<d)
    (h : d ∣ m*i+c) : (ray m c w d t (2^w-1)).testBit i = true := by
  by_contra he
  exact he ((ray_good hi hd (t:=t) (2^w-1) (by rw [all_set hi]; exact he)).mpr h)

end Brennan.Grid

namespace Brennan.Grid

def test (p : ℕ) := if p ≤ 119 then decide p.Prime else (p.gcd (Nat.factorial 119) == 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exact_bank : bank = (List.range' 2 13999).filter test := by decide +kernel

lemma bank_spec {p : ℕ} : p ∈ bank ↔ p.Prime ∧ p ≤ 14000 := by
  rw [exact_bank, List.mem_filter, List.mem_range']
  have htest (hl : 2 ≤ p) (hu : p ≤ 14000) : test p = true ↔ p.Prime := by
    unfold test
    split
    · simp
    · rw [beq_iff_eq]
      change p.Coprime (Nat.factorial 119) ↔ p.Prime
      constructor
      · intro h
        by_contra hp
        have hm := Nat.minFac_prime (n:=p) (by omega)
        have hu' : p.minFac ≤ 119 := by
          have := Nat.minFac_sq_le_self (by omega : 0<p) hp
          by_contra! hbig
          have : 14400 ≤ p.minFac^2 := Nat.pow_le_pow_left (show 120 ≤ p.minFac from hbig) 2
          omega
        exact hm.ne_one (Nat.eq_one_of_dvd_coprimes h (Nat.minFac_dvd _) (Nat.dvd_factorial hm.pos hu'))
      · intro hp
        exact hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)
  constructor
  · rintro ⟨⟨i,hi,he⟩,ht⟩
    exact ⟨(htest (by omega) (by omega)).mp ht,by omega⟩
  · rintro ⟨hp,hu⟩
    have := hp.two_le
    exact ⟨⟨p-2,by omega,by omega⟩,(htest hp.two_le hu).mpr hp⟩

lemma stock_sf : Squarefree stock := by
  have aux (l : List ℕ) (h : ∀ p ∈ l, p.Prime) (hd : l.Nodup) : Squarefree l.prod := by
    induction l with
    | nil => exact squarefree_one
    | cons a l ih =>
      have ha := h a (by simp)
      have hl (p) (hp : p ∈ l) := h p (List.mem_cons_of_mem a hp)
      rw [List.nodup_cons] at hd
      have hc : a.Coprime l.prod := ha.coprime_iff_not_dvd.mpr (by
        intro hdiv
        obtain ⟨p,hp,had⟩ := (Nat.prime_iff.mp ha).dvd_prod_iff.mp hdiv
        exact hd.1 (((Nat.prime_dvd_prime_iff_eq ha (hl p hp)).mp had).symm ▸ hp))
      exact (Nat.squarefree_mul hc).mpr ⟨ha.squarefree,ih hl hd.2⟩
  apply aux
  · intro p hp
    exact (bank_spec.mp (List.mem_filter.mp hp).1).1
  · rw [exact_bank]
    exact List.Nodup.filter _ (List.Nodup.filter _ (List.nodup_range'))

lemma of_small {q k : ℕ} (hk : 0 < k) (hlt : k < q)
    (hs : Squarefree (k*q-1)) (hp : ∀ p ∈ (k*q-1).primeFactors, p < q) : Rep q := by
  have hq : 0 < q := by omega
  have : k*q-1+1 = k*q := Nat.sub_add_cancel (Nat.mul_pos hk hq)
  exact ⟨k*q-1,hs,hp,by rw [this]; exact dvd_mul_left _ _,by
    rw [sq]; have := Nat.mul_lt_mul_of_pos_right hlt hq; omega⟩

lemma extra_sound {lo e i : ℕ} (h : (extra lo e).testBit i = true) :
    Rep (lo+210*i) := by
  unfold extra at h
  dsimp only at h
  split_ifs at h with hx
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    have : i = e/128 := by omega
    subst i
    rcases hx with ⟨hq,hk,hd⟩
    have hv := Nat.dvd_of_mod_eq_zero hd
    refine of_small hk (by omega) (stock_sf.squarefree_of_dvd hv) ?_
    intro p hp
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨a,ha,hpa⟩ := (Nat.prime_iff.mp hpr).dvd_prod_iff.mp (hpd.trans hv)
    obtain ⟨ha,hlt⟩ := List.mem_filter.mp ha
    rw [decide_eq_true_eq] at hlt
    have := Nat.le_of_dvd (bank_spec.mp ha).1.pos hpa
    omega
  · simp at h

end Brennan.Grid

namespace Brennan.Grid

def unitInv (ku : ℕ × ℕ × ℕ) (d : ℕ) :=
  itab 210 209967825318819964754076004330198445990079130113100749252788641759567664613549153098606278807813777362979443598041491029587989188887127820352615020677824865422152944510297331420797479835381586526813696905437397382747069289774474147508825204182691610162381252929069433373961726952360633087052054285500811103567129799917991494275178855563265065174628686002988042484285939646920632317980560852114097966444738448926744241340486483667213453251049182901538631441966638411418545102308221519453988551421901984000 d * itab ku.1 ku.2.1 d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv_verified : table.all (fun ku => bigBank.all fun p =>
    (210*ku.1*unitInv ku (p*p))%(p*p) == 1) = true := by decide +kernel

lemma big_valid {ku : ℕ × ℕ × ℕ} (hk : ku ∈ table) {p : ℕ} (hp : p ∈ bigBank) :
    ((210*ku.1*unitInv ku (p*p) : ℕ) : ZMod (p*p)) = 1 := by
  have h := (List.all_eq_true.mp (List.all_eq_true.mp inv_verified ku hk)) p hp
  rw [beq_iff_eq] at h
  simpa only [ZMod.natCast_mod, Nat.cast_one] using
    congrArg (fun v : ℕ => (v : ZMod (p*p))) h

lemma pulse_of_inverse {m c w d u i : ℕ} (hi : i<w) (hd : 0<d)
    (hu : ((m*u : ℕ) : ZMod d) = 1) (h : d ∣ m*i+c) :
    (pulse w d (((d-c%d)*u)%d)).testBit i = true := by
  rw [←ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul] at h
  rw [Nat.cast_mul] at hu
  have hh : (i : ZMod d) = (((d-c%d)*u : ℕ) : ZMod d) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ hd).le, ZMod.natCast_self, ZMod.natCast_mod]
    linear_combination (u : ZMod d)*h - (i : ZMod d)*hu
  rw [ZMod.natCast_eq_natCast_iff'] at hh
  rw [pulse_bit hi hd, ←hh]
  exact ⟨Nat.mod_le _ _, Nat.dvd_sub_mod _⟩

lemma change_origin {i k lo : ℕ} (hk : 0 < k) (hl : 210 ≤ lo) :
    k*(lo+210*i)-1 = 210*k*i+(k*lo-1) := by
  have hh := Nat.mul_pos hk (by omega : 0<lo)
  rw [mul_add, show k*(210*i) = 210*k*i by ring]; omega

lemma big_hit {ku : ℕ × ℕ × ℕ} (hk : ku ∈ table) {p : ℕ} (hp : p ∈ bigBank)
    {w i lo : ℕ} (hi : i<w) (hd : p*p ∣ 210*ku.1*i+(ku.1*lo-1)) :
    (pulse w (p*p) (bigFirst ku.1 ku.2.1 lo (p*p))).testBit i = true := by
  have hpos := (bank_spec.mp (List.mem_filter.mp hp).1).1.pos
  exact pulse_of_inverse hi (Nat.mul_pos hpos hpos) (big_valid hk hp) hd

end Brennan.Grid

namespace Brennan.Grid

lemma cofactor_lt {k q d n : ℕ} (hk : 0 < k) (hq : 210 ≤ q)
    (hd : d ∣ k*q-1) (hkd : k ≤ d) (hn : n ∣ k*q-1) (hc : n.Coprime d) : n < q := by
  have hpos : 0 < k*q-1 := by
    have h := Nat.mul_le_mul_right q (show 1 ≤ k from hk)
    simp only [one_mul] at h
    omega
  have h := Nat.le_of_dvd hpos (hc.symm.mul_dvd_of_dvd_of_dvd hd hn)
  by_contra! hbig
  have := Nat.mul_le_mul hkd hbig
  omega

lemma from_sieve {k q d : ℕ} (hk : 0 < k) (hq : 210 ≤ q) (htop : q < 196000000)
    (hd : d ∣ k*q-1) (hkd : k ≤ d) (hdt : d < 210)
    (hs : ∀ p ∈ bank, ¬p*p ∣ k*q-1) : Rep q := by
  have hc (p : ℕ) (hp : p.Prime) (h : d < p) : p.Coprime d :=
    hp.coprime_iff_not_dvd.mpr (fun he => (not_le_of_gt h) (Nat.le_of_dvd (by omega) he))
  refine of_small hk (by omega) (Nat.squarefree_iff_prime_squarefree.mpr ?_) ?_
  · intro p hp hsq
    by_cases hl : p ≤ 14000
    · exact hs p (bank_spec.mpr ⟨hp,hl⟩) hsq
    have h := hc p hp (by omega)
    have hh := cofactor_lt hk hq hd hkd hsq (h.mul_left h)
    have : 196000000 ≤ p*p := Nat.mul_le_mul (by omega : 14000 ≤ p) (by omega : 14000 ≤ p)
    omega
  · intro p hp
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases h : d < p
    · exact cofactor_lt hk hq hd hkd hpd (hc p hpr h)
    omega

lemma layer_sound {ku : ℕ × ℕ × ℕ} (hku : ku ∈ table) {lo w i : ℕ}
    (hl : 210 ≤ lo) (hi : i<w) (htop : lo+210*i < 196000000)
    (h : (layer lo w ku).testBit i = true) : Rep (lo+210*i) := by
  have hk : 0 < ku.1 := (show ∀ v ∈ table, 0 < v.1 by decide +kernel) ku hku
  unfold layer at h
  dsimp only at h
  rw [testBit_clear, Bool.and_eq_true, Bool.not_eq_true', join_bit, Nat.testBit_lor,
    Bool.or_eq_false_iff] at h
  obtain ⟨⟨d,hd,hpos⟩,hsmall,hbig⟩ := h
  obtain ⟨r,hr,he⟩ := List.mem_range'.mp hd
  refine from_sieve hk (by omega) htop (d:=d) ?_ (by omega) (by omega) ?_
  · rw [change_origin hk hl]
    exact ray_sound hi (by omega : 0 < d) hpos
  · intro p hp hdiv
    rw [change_origin hk hl] at hdiv
    by_cases ht : p ≤ 29
    · have hh : p ∈ smallBank := List.mem_filter.mpr ⟨hp,by simpa⟩
      have hpp := (bank_spec.mp hp).1.pos
      have hz := (join_bit smallBank
        (fun p => strike ku.1 ku.2.1 ku.2.2 lo w (p*p) (2^w-1)) i).mpr
        ⟨p,hh,ray_complete hi (Nat.mul_pos hpp hpp) hdiv⟩
      rw [hsmall] at hz
      contradiction
    · have hh : p ∈ bigBank := List.mem_filter.mpr ⟨hp,by simp; omega⟩
      have hz := (join_bit bigBank
        (fun p => pulse w (p*p) (bigFirst ku.1 ku.2.1 lo (p*p))) i).mpr
        ⟨p,hh,big_hit hku hh hi hdiv⟩
      rw [hbig] at hz
      contradiction

def Covered (lo : ℕ) := ∀ i < 311112, (lo+210*i).Prime → lo+210*i < 196000000 → Rep (lo+210*i)
def Both (lo : ℕ) := ∀ i < 933336, (lo+210*i).Prime → lo+210*i < 196000000 → Rep (lo+210*i)

lemma full_cover {B w i : ℕ} (hi : i<w) (hv : B % (2^w) == 2^w-1) :
    B.testBit i = true := by
  have h := all_set hi
  rw [beq_iff_eq] at hv
  rw [←hv,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at h
  exact h

lemma verify (lo : ℕ) (hl : 210 ≤ lo) (es : List ℕ) (hv : checked lo es = true) :
    Covered lo := by
  intro i hi hpr htop
  have h := full_cover (B := run lo 311112 es) hi hv
  rw [run,
      Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true,
      join_bit, join_bit, join_bit] at h
  rcases h with ((⟨e,_,he⟩|⟨v,hv,hc⟩)|⟨ku,hk,hu⟩)
  · exact extra_sound he
  · obtain ⟨ha,hb⟩ := (show ∀ a ∈ ps, 1 < a.1 ∧ a.1 < 210 by decide +kernel) v hv
    have hd := ray_sound hi (by omega : 0 < v.1) hc
    rw [add_comm] at hd
    rcases (Nat.dvd_prime hpr).mp hd with h1 | h1 <;> omega
  · exact layer_sound hk hl hi htop hu

lemma combine (lo : ℕ) (h₁ : Covered lo) (h₂ : Covered (lo+65333520))
    (h₃ : Covered (lo+130667040)) : Both lo := by
  intro i hi
  by_cases h : i < 311112
  · exact h₁ i h
  by_cases h' : i < 622224
  · rw [show lo+210*i = lo+65333520+210*(i-311112) by omega]
    exact h₂ _ (by omega)
  rw [show lo+210*i = lo+130667040+210*(i-622224) by omega]
  exact h₃ _ (by omega)

end Brennan.Grid

namespace Brennan.Grid

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma short_range (q : ℕ) (hq : q.Prime) (hl : 11 ≤ q) (hu : q ≤ 210) : Rep q := by
  have tab : ∀ p : Fin 211, p.val.Prime → 11 ≤ p.val → ∃ k : Fin 30,
      Squarefree (k.val*p.val-1) ∧ (∀ r ∈ (k.val*p.val-1).primeFactors, r < p.val) ∧
      p.val ∣ (k.val*p.val-1)+1 ∧ k.val*p.val-1 < p.val^2 := by decide +kernel
  obtain ⟨k,hk⟩ := tab ⟨q,by omega⟩ hq hl
  exact ⟨k.val*q-1,hk⟩

lemma finite_of (h : ∀ lo : ℕ, 210 ≤ lo → lo < 420 → lo.Coprime 210 → Both lo)
    (q : ℕ) (hq : q.Prime) (hl : 11 ≤ q) (htop : q < 196000000) : Rep q := by
  by_cases hs : q ≤ 210
  · exact short_range q hq hl hs
  have hc : q.Coprime 210 := hq.coprime_iff_not_dvd.mpr
    (fun hd => hs (Nat.le_of_dvd (by decide) hd))
  let lo := q%210 + 210
  let i := q/210-1
  have he : q = lo + 210*i := by unfold lo i; omega
  have hh : 210 ≤ lo := by unfold lo; omega
  have hu : lo < 420 := by unfold lo; omega
  have hi : i < 933336 := by unfold i; omega
  rw [he] at hc hq htop ⊢
  have := (Nat.coprime_add_mul_left_right 210 lo i).mp hc.symm
  exact h lo hh hu this.symm i hi hq htop

end Brennan.Grid

namespace Brennan.Grid
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem start (lo : ℕ) (h : 210 ≤ lo) (hu : lo < 420) (hc : Nat.Coprime lo 210) : Both lo := by
  have a : ∀ k : Fin 420, 210 ≤ k.val → k.val.Coprime 210 → k.val ∈ ([211,221,223,227,229,233,239,241,247,251,253,257,263,269,271,277,281,283,289,293,299,307,311,313,317,319,323,331,337,341,347,349,353,359,361,367,373,377,379,383,389,391,397,401,403,407,409,419] : List ℕ) := by decide +kernel
  have b := a ⟨lo,hu⟩ h hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at b
  change lo = 211 ∨ lo = 221 ∨ lo = 223 ∨ lo = 227 ∨ lo = 229 ∨ lo = 233 ∨ lo = 239 ∨ lo = 241 ∨ lo = 247 ∨ lo = 251 ∨ lo = 253 ∨ lo = 257 ∨ lo = 263 ∨ lo = 269 ∨ lo = 271 ∨ lo = 277 ∨ lo = 281 ∨ lo = 283 ∨ lo = 289 ∨ lo = 293 ∨ lo = 299 ∨ lo = 307 ∨ lo = 311 ∨ lo = 313 ∨ lo = 317 ∨ lo = 319 ∨ lo = 323 ∨ lo = 331 ∨ lo = 337 ∨ lo = 341 ∨ lo = 347 ∨ lo = 349 ∨ lo = 353 ∨ lo = 359 ∨ lo = 361 ∨ lo = 367 ∨ lo = 373 ∨ lo = 377 ∨ lo = 379 ∨ lo = 383 ∨ lo = 389 ∨ lo = 391 ∨ lo = 397 ∨ lo = 401 ∨ lo = 403 ∨ lo = 407 ∨ lo = 409 ∨ lo = 419 at b
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact combine _ (verify 211 (by decide) [119301,659973,679949,782085,1973250,2860293,3177493,4532229,4630786,4789000,5467148,6226071,6247173,7071237,7287813,7439389,8190217,8397573,8859917,9619732,9706253,10067985,10527234,11406242,11598101,11840517,11948304,13282070,13284882,13358102,13792776,13861125,14005270,14047492,14185493,14659345,14885654,15009318,15236357,15689230,15939337,16013069,16122889,16263428,16599572,16816389,17079846,17210376,17353492,17649173,17825545,18637573,18688017,18841353,19312392,19376901,20008205,20036628,20158746,20644114,20647980,20873993,21049613,21078806,21205928,21673516,22627873,23074828,24099226,26337286,27056145,27935509,28006965,28039962,28112968,28208133,28338709,28459269,29633808,30505236,30554381,30695689,31062801,31246231,31702550,31742623,31813125,32061465,32842246,32888882,33948204,34444329,34595341,34892951,35360533,35391362,35647237,35676960,36637961,37024017,38137105,38207508,39275021] (by decide +kernel)) (verify 65333731 (by decide) [171781,444165,707638,1053756,2050078,2385413,3164563,3669001,3841878,3906309,3956244,4830993,4835602,5569029,6018313,6180117,6302469,6304542,6802445,6905366,7143564,7174921,7240209,7435277,7704069,7795104,9190917,9263877,9268485,9667862,9862153,9988881,10278425,10630186,11103237,11702276,11885832,11963414,12289053,12916997,13456815,13786629,15167788,15470100,15676421,16619812,16636677,16651540,17336070,17480709,17882644,18218532,18615574,18702255,18787086,19178004,19263249,19393812,20127012,20201481,20578845,20868385,21334057,21671698,21793029,22319113,22431237,22471228,22567209,23637001,24043529,24511248,24615578,24653836,25176854,25485597,26063117,26614537,27748873,28261405,28466965,28526098,28588058,29716528,29943313,30556429,30961051,31826946,32252564,32827034,33071898,33101872,33130262,33187093,33422861,33662496,34366737,34401427,34689285,34771481,35107125,35214628,35538708,35858949,36298262,36936470,37095945,38150149,38685210,38903085,39487757] (by decide +kernel)) (verify 130667251 (by decide) [368133,1128490,1462061,1597701,2073100,2180617,2225226,2454926,2497049,2767400,2803221,5925389,6073759,6082838,6737934,7480581,7591685,7972360,8061469,8172573,9077005,9515028,9623321,9686298,10045708,10260021,10764821,10855198,11068420,11425545,11606285,12430372,12515856,12714505,12988933,13566741,14628373,14715150,15256338,15360314,15629890,15733540,16709681,17664935,18301713,18460684,18711813,18720261,18855177,19720212,19929877,20709917,20747014,21067418,21127986,21306377,22852105,23239194,23613701,23684630,24190354,24336926,24338197,24542469,24739077,24825617,24968974,25000994,25020941,25310387,25874460,26136852,26196485,26677789,27725850,27976201,28478738,29575193,30465628,31551509,31729429,34479632,34793245,35289356,35674654,35789076,36316169,36361294,36470296,37169442,37359438,37875460,38594244,38660617,39049220,39155982,39497750,39609090,39796509] (by decide +kernel))
  · exact combine _ (verify 221 (by decide) [192390,3727927,10919561,18028734,18287242,19062180] (by decide +kernel)) (verify 65333741 (by decide) [7589268,12865544,21438341,25482373,26996616,35300749] (by decide +kernel)) (verify 130667261 (by decide) [9840024,10916494,16272026,21025165,25528338,37266074] (by decide +kernel))
  · exact combine _ (verify 223 (by decide) [411397,4228357,5862690,6029325,7553814,7722757,12088069,17856528,22883077,26054917,29172997,31442583,35543578] (by decide +kernel)) (verify 65333743 (by decide) [6296633,7387140,8166661,20150676,21794850,34992905] (by decide +kernel)) (verify 130667263 (by decide) [2428165,11079704,18328116,28953349,33098262,35168020] (by decide +kernel))
  · exact combine _ (verify 227 (by decide) [22806021,24417548] (by decide +kernel)) (verify 65333747 (by decide) [36208275] (by decide +kernel)) (verify 130667267 (by decide) [1877143,23988229] (by decide +kernel))
  · exact combine _ (verify 229 (by decide) [5718925,11132037,24161165,26856857,32125317,34302601,38506649] (by decide +kernel)) (verify 65333749 (by decide) [5189253,22285032,38912930,39665554] (by decide +kernel)) (verify 130667269 (by decide) [5517189,9358729,11552161,14804641,16938932,27771529,33013132,39700877] (by decide +kernel))
  · exact combine _ (verify 233 (by decide) [10991254,16151322] (by decide +kernel)) (verify 65333753 (by decide) [] (by decide +kernel)) (verify 130667273 (by decide) [] (by decide +kernel))
  · exact combine _ (verify 239 (by decide) [] (by decide +kernel)) (verify 65333759 (by decide) [] (by decide +kernel)) (verify 130667279 (by decide) [] (by decide +kernel))
  · exact combine _ (verify 241 (by decide) [1121413,1781909,3089798,5254533,5891973,7287213,7332228,8038931,9425946,10045840,10137989,12755854,13683597,14039949,14118281,14658181,14720386,14748809,15461269,15523973,15664542,15805581,15847045,16294541,16328581,16548257,17342345,18115982,20103321,20849065,22386582,22891169,23408026,23616921,24092293,24252080,24453292,24596122,26130946,27082900,27241136,27975821,29651861,30307725,30454413,30730906,30935953,31263881,31479177,32218670,32219269,32245893,32330385,32430469,32663961,33748378,34080905,34406537,34457745,34564749,34570526,35256721,36214420,36826516,37132838,37144466,38566163,39610509] (by decide +kernel)) (verify 65333761 (by decide) [219044,1163398,1246609,1486212,1976968,2288773,3429282,3453826,3484073,3960206,4051349,4390028,4393105,4626220,4925333,5429133,5517453,6310025,6708613,6797737,7696309,8025741,8379025,9145485,9368980,9799045,10213773,10239877,11145605,11731377,12374914,13017481,13364244,13543130,15941048,17214235,17720965,17800077,17876101,18079621,18121093,18687930,18962061,20194718,20840648,21244566,21542444,21783689,23781265,24773058,26146705,26447252,27590569,28403081,28803993,28833925,29124371,29660349,30061244,30200977,30414213,30573498,31343383,32048801,33008545,33165442,33396381,33788293,34437266,34970264,35372697,36115158,36967842,37177261,38168981,38227368,38272146,38363285,39435394,39540059] (by decide +kernel)) (verify 130667281 (by decide) [539285,1791128,2037416,3008393,3136665,3502230,3507597,3557513,4361609,4503692,4626580,4656420,4820884,5655063,7190152,7393669,7799181,7958917,8853132,10016402,10049421,10749833,13441733,13941653,14198170,14801814,14827929,15495068,15955744,16269480,16506016,17108105,17574293,18274766,18615693,19001246,19432069,19801477,20200945,20805262,21577105,21768593,22059149,22849690,23891974,24745865,25201289,25794185,25891725,26193576,26381717,26844053,27967641,28041897,28498820,28772489,29384585,31115722,31202186,31835825,32240009,32811422,32838301,32960414,33527181,35297424,36435604,37115808,37334149,38106757] (by decide +kernel))
  · exact combine _ (verify 247 (by decide) [2276629,6238734,11477253,12625413,29750537,29774870,30043662,31172646,32089625,32812960,34344486,38860305,39352593] (by decide +kernel)) (verify 65333767 (by decide) [11208729,12585485,15085333,15437872,16778785,17211917,18015240,24765209,34600209,38013977] (by decide +kernel)) (verify 130667287 (by decide) [658693,2734365,9857541,11787808,12449580,18943072,27281168] (by decide +kernel))
  · exact combine _ (verify 251 (by decide) [5270,19302421,37588895] (by decide +kernel)) (verify 65333771 (by decide) [246422,16681989,29933837] (by decide +kernel)) (verify 130667291 (by decide) [8309265,10522638,14138373,15633673,24918410] (by decide +kernel))
  · exact combine _ (verify 253 (by decide) [2133893,2441101,3001740,3980933,4112276,4906381,5406862,6265233,7028633,8551813,8792461,9712794,13991817,15919492,19467653,20384839,21172621,22000800,24417414,24636297,24816828,25127833,25227652,25915021,26095497,30150566,30415518,31267993,32435345,33879173,34743181,35570061,36567970] (by decide +kernel)) (verify 65333773 (by decide) [2358284,2873481,3898792,6053009,8054932,11017109,11283092,12262278,12726916,13379732,15795857,16229040,20065157,20237969,23824578,29515398,31427733,32987526,34864536,35571081,35993481] (by decide +kernel)) (verify 130667293 (by decide) [67520,283793,1846673,3981720,4745865,8547469,11646358,11856276,16829727,16834185,19314825,20602002,20643464,21876101,21891481,25078672,25885092,27666848,27697549,28070038,29199012,30105221,34989738,35254661,36194874,37033880,39770518] (by decide +kernel))
  · exact combine _ (verify 257 (by decide) [24546070,32231561] (by decide +kernel)) (verify 65333777 (by decide) [4427908,6713890,19668128] (by decide +kernel)) (verify 130667297 (by decide) [] (by decide +kernel))
  · exact combine _ (verify 263 (by decide) [2977690,26863625,33460016] (by decide +kernel)) (verify 65333783 (by decide) [10621594,11370642,20918036,23729425,24435728] (by decide +kernel)) (verify 130667303 (by decide) [1676720,36731662] (by decide +kernel))
  · exact combine _ (verify 269 (by decide) [17918740] (by decide +kernel)) (verify 65333789 (by decide) [] (by decide +kernel)) (verify 130667309 (by decide) [] (by decide +kernel))
  · exact combine _ (verify 271 (by decide) [446978,1405442,1539606,2078981,2737937,4554257,4607245,5992734,6197769,6781224,9072401,10349584,10715942,12902165,14038797,14383169,15571209,17229329,17444381,19438116,19544080,20263685,20409605,20981781,22890245,24650518,25716528,25728004,26099732,27142700,28080406,28800009,29544237,30197765,30984753,31425825,31757856,31761428,32182804,32382741,32745249,32858897,33492492,35089933,35904777,39242529,39392281,39624209,39662597] (by decide +kernel)) (verify 65333791 (by decide) [688901,719625,1276421,1444628,1538333,2462990,2934541,3803926,4224789,6645521,7319065,8552453,8716076,9120773,9241093,9728261,10744346,10985746,12386060,13968141,14206477,15485957,15829659,15838473,17065748,18837250,19239945,20726818,22519828,25727500,27089430,28694025,29222413,29353798,29666322,29751554,29978125,30199317,30520333,31556360,31885884,32062469,32953358,33083680,34016674,35302665,37929233,37934596,38931481] (by decide +kernel)) (verify 130667311 (by decide) [663573,976922,1258005,3429129,4082777,4163333,5464356,7180045,8471065,9416206,10141448,10149164,10587657,11332644,11784968,12465428,12695057,14022164,14916101,14985225,16985141,17415188,17728514,18267397,18365205,19910434,20807429,21538582,22019369,22141521,23712017,24357893,25194246,25998743,27433367,28823060,28855325,32402709,33179924,33390345,33715993,35312665,36970761,37916950,38952965] (by decide +kernel))
  · exact combine _ (verify 277 (by decide) [7797398,8676382,22758804] (by decide +kernel)) (verify 65333797 (by decide) [2868622] (by decide +kernel)) (verify 130667317 (by decide) [26336388,33912729] (by decide +kernel))
  · exact combine _ (verify 281 (by decide) [8999573,9204272,10357381,11701412,17859590,19676706,31079305,31138326,33320580,36404101] (by decide +kernel)) (verify 65333801 (by decide) [5720977,14971545,17294757,25735856,26687384,28810889,28910742,34951080] (by decide +kernel)) (verify 130667321 (by decide) [6008978,13820320,31570334,39203103] (by decide +kernel))
  · exact combine _ (verify 283 (by decide) [4777993,11713029,13933321,20128516,20994321,22460572,22599437,23181829,26680727,32115006,39488533] (by decide +kernel)) (verify 65333803 (by decide) [9415194,12049434,15940136,25700006,30274078,33472777] (by decide +kernel)) (verify 130667323 (by decide) [6587442,20154134,20422944,23395856,24101032,31455358,35111685] (by decide +kernel))
  · exact combine _ (verify 289 (by decide) [814478,1107842,1543301,1575560,2550160,4202893,4247433,4742025,7622786,10387604,12155540,14861193,19443098,23346053,25359010,25557893,28628377,29482389,29748894,30853310,30873222,31016085,33497989,33810053,39743380] (by decide +kernel)) (verify 65333809 (by decide) [1417373,2879622,3038601,4226737,6848665,11011985,16725893,17841036,19443730,21179529,24586389,24893573,31340162,34592657,36866697,37987973] (by decide +kernel)) (verify 130667329 (by decide) [2246076,2603141,2737545,3814277,3974021,5498509,6312593,10357693,15027077,15933352,16178309,24683913,25421961,27987108,30563724,31042210,33272729,33846925,34611900,34822280,36164744,38051721,38302098,38352012] (by decide +kernel))
  · exact combine _ (verify 293 (by decide) [15626653,17794972,24299917] (by decide +kernel)) (verify 65333813 (by decide) [3992476,10266651,35461765] (by decide +kernel)) (verify 130667333 (by decide) [36487320,38977188] (by decide +kernel))
  · exact combine _ (verify 299 (by decide) [] (by decide +kernel)) (verify 65333819 (by decide) [36631053] (by decide +kernel)) (verify 130667339 (by decide) [] (by decide +kernel))
  · exact combine _ (verify 307 (by decide) [618378,1085961,4315421,8540960,10145300,13660681,15180301,19100307,21251357,22062380,25233425,25916180,32136212,37243397,37754125,39684130] (by decide +kernel)) (verify 65333827 (by decide) [281093,377869,5243145,8024081,20570114,21420479,22231321,23876372,25564421,28341508,29876892,31478029,33332749,33644557,38816278] (by decide +kernel)) (verify 130667347 (by decide) [5047298,5412886,6031109,12342549,15057421,16390665,16756242,20428061,21384976,24090426,26051333] (by decide +kernel))
  · exact combine _ (verify 311 (by decide) [6296466,16342683,26760220] (by decide +kernel)) (verify 65333831 (by decide) [4813061,5170181,10651426,11460105,21697541,26155816,26286349,27832373,30045322,30402870,31749389,32196158] (by decide +kernel)) (verify 130667351 (by decide) [426658,2554885,7695365,19411237,21656474,29328776,35758089] (by decide +kernel))
  · exact combine _ (verify 313 (by decide) [191364,199046,859524,9146245,12245149,20474245,21822109,30431369,33265309,36391062] (by decide +kernel)) (verify 65333833 (by decide) [275101,1288857,5335441,10388913,10754949,12911753,15964553,24439445,25103757,32603273,34365846,36431784] (by decide +kernel)) (verify 130667353 (by decide) [4047501,5195665,11235988,14403977,17691057,22851981,24132997,29180301,31376802,35062457,35259808,35547057] (by decide +kernel))
  · exact combine _ (verify 317 (by decide) [] (by decide +kernel)) (verify 65333837 (by decide) [] (by decide +kernel)) (verify 130667357 (by decide) [] (by decide +kernel))
  · exact combine _ (verify 319 (by decide) [25720601] (by decide +kernel)) (verify 65333839 (by decide) [26047778] (by decide +kernel)) (verify 130667359 (by decide) [15196708,17991587] (by decide +kernel))
  · exact combine _ (verify 323 (by decide) [7292688,19313933,27021333,35258117] (by decide +kernel)) (verify 65333843 (by decide) [35283729] (by decide +kernel)) (verify 130667363 (by decide) [1493257,15841930,30435849] (by decide +kernel))
  · exact combine _ (verify 331 (by decide) [186381,675589,1647629,1697037,2170125,2945556,4643081,5262211,6992397,8003081,16819717,16991749,19861776,23308549,23985953,24679437,26470670,30461445,31434760,36506653,38484997,39044101] (by decide +kernel)) (verify 65333851 (by decide) [1412117,3386638,4183834,6417422,7520773,8452378,9179922,9656585,16646921,17832717,18446362,21847065,21989137,25655069,26553612,26846737,27333145,28465925,32154640,35385642,37015069,37407509,37584149,39517450,39547149] (by decide +kernel)) (verify 130667371 (by decide) [3089674,5079304,5853335,7084549,7482429,8397836,9426441,10745605,10813961,12164884,16501517,17958185,18829852,19126804,20664334,21132037,21466921,21731845,25051157,25814545,26481157,28464389,30292254,30872108,31004681,31344401,38292237,38829892] (by decide +kernel))
  · exact combine _ (verify 337 (by decide) [542102,3419021,7294869,7650726,8719765,11421589,12796293,15412621,18245250,21003142,21396118,22613904,23148173,24825477,24965268,26755461,29674648,30524038,34258070,35814081,37476013,37785742,38641825,39222409,39812935] (by decide +kernel)) (verify 65333857 (by decide) [3328645,4259997,7227542,7315101,9168261,9463961,10990737,13764745,15952777,16323734,16725657,18477958,19619213,21015564,21533089,21759388,22388365,26317720,28172421,28554160,30547110,33946761,34867098,35344004,37225609,39037316] (by decide +kernel)) (verify 130667377 (by decide) [870076,6139273,6610837,9445509,9488521,9708190,9867168,13770909,15879301,18217868,20460953,21867140,22686622,24992905,25227158,26590378,32858509,34201257,34903556,35890820,37717382] (by decide +kernel))
  · exact combine _ (verify 341 (by decide) [1802373,2455178,6101909,14738202,16229278,18176136,31671436] (by decide +kernel)) (verify 65333861 (by decide) [8958601,20229026,26611104] (by decide +kernel)) (verify 130667381 (by decide) [2828433,7797412,9617541,9686665,25622686,36164228,39469701] (by decide +kernel))
  · exact combine _ (verify 347 (by decide) [21780505,31484196] (by decide +kernel)) (verify 65333867 (by decide) [11069205,14878273,19601692,34346884,35120645] (by decide +kernel)) (verify 130667387 (by decide) [15813914] (by decide +kernel))
  · exact combine _ (verify 349 (by decide) [3241865,5100421,6087309,9266833,20109724,24473230,38749598] (by decide +kernel)) (verify 65333869 (by decide) [429445,1397176,3366289,3810205,11306889,16933765,26385684,28002965,36228233] (by decide +kernel)) (verify 130667389 (by decide) [255129,900289,1007761,4233413,10469513,11087757,16413858] (by decide +kernel))
  · exact combine _ (verify 353 (by decide) [11160453,21628310,28096649] (by decide +kernel)) (verify 65333873 (by decide) [12251304,37505050] (by decide +kernel)) (verify 130667393 (by decide) [] (by decide +kernel))
  · exact combine _ (verify 359 (by decide) [11639771] (by decide +kernel)) (verify 65333879 (by decide) [] (by decide +kernel)) (verify 130667399 (by decide) [] (by decide +kernel))
  · exact combine _ (verify 361 (by decide) [785298,5663881,10074272,12416645,16471686,17788805,19851397,22049294,22391055,24980129,34608532,34992005,35226808,35798405,36712333] (by decide +kernel)) (verify 65333881 (by decide) [9283477,14093198,15080581,16290185,17722005,19449238,25798297,25920392,28420246,29152910,29387913,38338993,39568269] (by decide +kernel)) (verify 130667401 (by decide) [1030789,4657556,8955298,9080453,12119689,20988297,22412961,26525577,28803222,30891806] (by decide +kernel))
  · exact combine _ (verify 367 (by decide) [352647,2541841,4492549,7384081,8087557,10198021,10727941,10942981,11428358,11846917,12484358,12794138,13174789,13862148,14990341,16100873,16418065,16520197,17007885,17118477,17944078,18385685,19138056,20033822,20843277,22650373,22898204,23927565,25086484,25279253,27583274,28102426,28608517,28979461,29926454,30093065,30947860,31404057,32554501,32696754,34331670,34809364,34868485,36292374,37317649,37917449,38061838,38602510,38792205,39433492,39619333,39725460] (by decide +kernel)) (verify 65333887 (by decide) [3253006,5093124,5927949,10701065,11350032,11614993,12307720,12442018,12453672,12988937,15516421,19990036,20147516,25078789,26694682,29300636,29958673,31021581,31222191,31801128,32327206,33062149,33436977,33616669,33936158,34435348,35489809,36447522,36558896,36601885,36779273,37200921,38085653,38578782] (by decide +kernel)) (verify 130667407 (by decide) [2769229,3064857,3779848,3825924,4567582,6526997,6554629,7424008,7731213,9268744,9532173,9646601,11029915,11187248,12200197,13352228,13402126,13839921,14802201,15123225,15391254,17807373,18617622,19089929,20117513,20725024,21469204,22833952,23450649,25971970,26176261,26271505,28138498,28270658,30616857,31255817,32202757,33012229,33661957,33777929,34223386,35171853,35525162,36037638,36203411,36476685,36485146,36806924,37402137,38622494,39092493,39180826,39229973] (by decide +kernel))
  · exact combine _ (verify 373 (by decide) [11581353,17978773,19752846,31503254,31516041,32255901,34475401] (by decide +kernel)) (verify 65333893 (by decide) [10976916,15573418,16406673,22508422,26755461,28959621,32384954,33582998] (by decide +kernel)) (verify 130667413 (by decide) [1855373,15103374,15918228,17759133,26965129,31419586,33441940,38408326] (by decide +kernel))
  · exact combine _ (verify 377 (by decide) [] (by decide +kernel)) (verify 65333897 (by decide) [] (by decide +kernel)) (verify 130667417 (by decide) [] (by decide +kernel))
  · exact combine _ (verify 379 (by decide) [2133635,2801922,3114253,3512858,6369800,10678281,11720071,14817033,14916101,15289349,15473693,18370844,20401165,25946117,28353808,29102609,33476361,33864205,35876377,37218842,38600713,39105805,39643434] (by decide +kernel)) (verify 65333899 (by decide) [4601865,9070994,9386518,9991709,11878672,12743948,12782145,18752265,19631705,20155173,21966357,25282057,28811525,29490697,31892752,33712898,34826502,35352598,37933089] (by decide +kernel)) (verify 130667419 (by decide) [2086661,13082918,15027721,17402129,19357476,19883564,20190729,20452108,22252044,22471712,22507542,28572802,29134346,29913605,30496679,31902737,33634569,35457923,38656680] (by decide +kernel))
  · exact combine _ (verify 383 (by decide) [6577169,14202004,23758751,26464781,29392933] (by decide +kernel)) (verify 65333903 (by decide) [5899781] (by decide +kernel)) (verify 130667423 (by decide) [12426282,27785864,32275726] (by decide +kernel))
  · exact combine _ (verify 389 (by decide) [4338199,6597513] (by decide +kernel)) (verify 65333909 (by decide) [] (by decide +kernel)) (verify 130667429 (by decide) [] (by decide +kernel))
  · exact combine _ (verify 391 (by decide) [653187,2298633,2321924,5284126,5304834,7921312,11907333,12321296,12982564,13389581,16908562,17670413,17923870,18777877,18853133,18932244,19415822,19754005,20509728,22628759,23243798,23653902,24742165,24819725,26070789,26327577,26569371,26610693,27218965,27481629,27849993,30919985,31599641,32376077,32379150,32679429,32793093,33217082,34358812,35786006,36557081,37506053,38480913] (by decide +kernel)) (verify 65333911 (by decide) [633110,863497,1347333,1589265,5512965,6776334,7819284,9518109,9941009,9963558,10024457,11695396,12494853,12663049,13217874,16123680,18832012,19353108,20888341,22726932,24726804,24832525,25995552,28933893,30097413,30358545,31901957,34563108,34574082,35039508,35134733,36107829,36129300,37564681] (by decide +kernel)) (verify 130667431 (by decide) [343574,870292,2279682,2704389,2935572,4997680,5700372,6979094,7790093,7931414,8297250,8795396,9901061,13641476,17212472,17572869,17821730,18141981,19083793,19122690,20800022,24063887,25339409,26263572,26321157,26517018,28183584,29241110,29347081,31252610,31360280,31478274,32176794,32541709,32987412,33405960,34933509,35033861,35552525,39229870,39608215,39713694] (by decide +kernel))
  · exact combine _ (verify 397 (by decide) [896642,984969,2406660,3774853,4093068,7697302,13965702,14725256,15163021,15584645,16053133,16116121,17010082,19582093,19857422,19947677,22228642,25547141,25815188,26369669,27350445,28321956,29036182,30009248,30824853,31208864,31967625,34566557,35922086,37627778,38352042,38376602,38825093,38874245,39546262,39565453] (by decide +kernel)) (verify 65333917 (by decide) [451220,761481,951949,3490970,3815829,4318484,4459404,5691269,6657429,7520660,11005451,12432794,15229061,16162957,16623773,17319565,17904005,17904774,19830176,20540564,21358473,23478917,24941957,26051734,26883474,27906441,28307349,28405645,29715112,29844176,30086789,31887770,32031748,34369933,35762329,36587149,36640928,36951942,38888113,39159961] (by decide +kernel)) (verify 130667437 (by decide) [1292958,1497228,2581681,3644553,3788173,3969410,6478477,6703508,7797936,8063656,9441438,11143305,13014149,13714630,14302865,14652310,16415624,19285652,19564429,19683486,20403597,20676493,20881542,20983689,22340790,25385097,26409626,26614673,27070865,28450980,30777265,31235716,33720977,34259330,39267998,39474065] (by decide +kernel))
  · exact combine _ (verify 401 (by decide) [14266268,25082253] (by decide +kernel)) (verify 65333921 (by decide) [11645982,36211612] (by decide +kernel)) (verify 130667441 (by decide) [36989673] (by decide +kernel))
  · exact combine _ (verify 403 (by decide) [3907358,9082003,14894853,15993109,17494533,19328777,19927813,23126534,23664145,26510089,29897745,32346401,36781581,37421357,38404495] (by decide +kernel)) (verify 65333923 (by decide) [375062,2120209,5829644,10506769,13482010,15479574,17477905,23074313,25133341,26548146,30317361,34671877] (by decide +kernel)) (verify 130667443 (by decide) [1111955,12429078,14498833,15724569,17993230,21652741,25197070,25476755,28791301,29296405,33395474,34013705,34248717] (by decide +kernel))
  · exact combine _ (verify 407 (by decide) [4251397,26545188,27583254,28550933,36457566] (by decide +kernel)) (verify 65333927 (by decide) [3140109,3389347,21045654,23682846,24047113,34662678] (by decide +kernel)) (verify 130667447 (by decide) [3230729,8072965,8160914,18106502] (by decide +kernel))
  · exact combine _ (verify 409 (by decide) [933781,2363013,5062530,6395013,6932617,8507017,10976130,11173506,11824773,12297096,13037607,16024864,17112469,24327813,24571402,25404828,28434974,29134740,34883973,35813272,36193433,38620332,39801492] (by decide +kernel)) (verify 65333929 (by decide) [3371550,3924361,11251134,13585801,13988226,14436233,15128635,20735889,21419405,22300324,22582929,24230302,25044361,27156361,29022597,30930994,31076229,34647311,36840084,37343885,37398918,38453676] (by decide +kernel)) (verify 130667449 (by decide) [3018413,6772113,8085389,10212778,10785754,12973729,16093332,20884105,23184265,23856265,25831557,32051593,33030029,37568934,38075808] (by decide +kernel))
  · exact combine _ (verify 419 (by decide) [36361627] (by decide +kernel)) (verify 65333939 (by decide) [] (by decide +kernel)) (verify 130667459 (by decide) [208795] (by decide +kernel))

theorem bounded (q : ℕ) (hq : q.Prime) (hl : 11 ≤ q) (htop : q < 196000000) : Rep q :=
  finite_of start q hq hl htop
end Brennan.Grid

/-! ## Uniform representatives and the greedy sequence -/

namespace Brennan
open OMA.S_oeis_a359504

theorem uniform (q : ℕ) (hp : q.Prime) (hq : 11 ≤ q) : Rep q := by
  rcases lt_or_ge q 196000000 with h|h
  · exact Grid.bounded q hp hq h
  · let _ : Fact q.Prime := ⟨hp⟩
    exact large h

/- The next three lemmas are from the first reduction for this problem
by @Air-crypto (PR #143255). -/
private theorem least_missing (l : List ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∉ l ∧ ∀ p < q, p.Prime → p ∈ l := by
  have h : ∃ q : ℕ, q.Prime ∧ q ∉ l := by
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (l.toFinset.sup id + 1)
    refine ⟨p, hprime, ?_⟩
    intro hm
    have hle := Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)
    simp only [id_eq] at hle
    omega
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro p hp hprime
  by_contra hm
  exact (not_le_of_gt hp) (Nat.find_min' h ⟨hprime, hm⟩)

private theorem pair_factor_bound (l : List ℕ) (m q : ℕ)
    (hq : ∀ p < q, p.Prime → p ∈ l)
    (hm : 1 < (m.primeFactors.filter (fun p => p ∉ l)).card) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u ∉ l ∧ v ∉ l ∧
      u * v ∣ m ∧ q * (q + 1) ≤ u * v := by
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hm
  obtain ⟨hu, hul⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv, hvl⟩ := Finset.mem_filter.mp hv
  obtain ⟨hup, hud, _⟩ := Nat.mem_primeFactors.mp hu
  obtain ⟨hvp, hvd, _⟩ := Nat.mem_primeFactors.mp hv
  have hqu : q ≤ u := le_of_not_gt fun h => hul (hq u h hup)
  have hqv : q ≤ v := le_of_not_gt fun h => hvl (hq v h hvp)
  refine ⟨u, v, hup, hvp, hne, hul, hvl, ?_, ?_⟩
  · have hcop : Nat.Coprime u v :=
      hup.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hup hvp).mp hd))
    exact hcop.mul_dvd_of_dvd_of_dvd hud hvd
  · rcases lt_or_gt_of_ne hne with h | h
    · exact Nat.mul_le_mul hqu (by omega)
    · rw [Nat.mul_comm u v]
      exact Nat.mul_le_mul hqv (by omega)

theorem safe_step_of_small_product (l : List ℕ) (q P : ℕ)
    (hq : ∀ p < q, p.Prime → p ∈ l)
    (hP : P ∈ prods l)
    (hnew : ∃ r : ℕ, r.Prime ∧ r ∣ P + 1 ∧ r ∉ l)
    (hsmall : P + 1 < q * (q + 1)) :
    ((firstP l + 1).primeFactors.filter (fun p => p ∉ l)).card ≤ 1 := by
  have hle : firstP l ≤ P := Nat.sInf_le ⟨hP, hnew⟩
  by_contra! hm
  obtain ⟨u,v,_,_,_,_,_,hd,hb⟩ := pair_factor_bound l (firstP l + 1) q hq hm
  have hh := Nat.le_of_dvd (Nat.succ_pos (firstP l)) hd
  omega

/- The next two lemmas are from the second reduction by @vick33.
The choices 6 and 14 account for the exceptional least missing prime 5. -/
private theorem from_rep (l : List ℕ) {q u : ℕ} (hp : q.Prime) (hm : q ∉ l)
    (hprev : ∀ r < q, r.Prime → r ∈ l)
    (hr : (Squarefree u ∧ (∀ r ∈ u.primeFactors, r < q) ∧ q ∣ u+1)) :
    (u ∈ prods l ∧ ∃ q : ℕ, q.Prime ∧ q ∣ u+1 ∧ q ∉ l) := by
  refine ⟨Finset.mem_image.mpr ⟨u.primeFactors, Finset.mem_powerset.mpr ?_,
    Nat.prod_primeFactors_of_squarefree hr.1⟩, q,hp,hr.2.2,hm⟩
  intro r hrf
  exact List.mem_toFinset.mpr (hprev r (hr.2.1 r hrf) (Nat.prime_of_mem_primeFactors hrf))

private theorem small_candidate (l : List ℕ) {q : ℕ} (hq : q.Prime)
    (hm : q ∉ l) (hprev : ∀ r < q, r.Prime → r ∈ l) (hsmall : q < 11) :
    ∃ u ≤ 14, (u ∈ prods l ∧ ∃ q : ℕ, q.Prime ∧ q ∣ u+1 ∧ q ∉ l) ∧ u < q^2 := by
  have hq' := hq.two_le
  interval_cases q <;> try norm_num at hq
  · refine ⟨1, by decide, from_rep l (by decide : Nat.Prime 2) hm hprev ?_, by decide⟩
    refine ⟨squarefree_one, ?_, by decide⟩
    intro r hr
    exact Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hr)
  · refine ⟨2, by decide, from_rep l (by decide : Nat.Prime 3) hm hprev ?_, by decide⟩
    refine ⟨Nat.squarefree_two, ?_, by decide⟩
    intro r hr
    exact Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hr)
  · by_cases h7 : 7 ∈ l
    · refine ⟨14,by decide,?_,by decide⟩
      have h2 := hprev 2 (by decide) (by decide)
      refine ⟨Finset.mem_image.mpr ⟨{2,7}, Finset.mem_powerset.mpr ?_, by decide⟩,
                5,by decide,by decide,hm⟩
      simp [Finset.insert_subset_iff, h2,h7]
    · refine ⟨6,by decide,?_,by decide⟩
      have h2 := hprev 2 (by decide) (by decide)
      have h3 := hprev 3 (by decide) (by decide)
      refine ⟨Finset.mem_image.mpr ⟨{2,3}, Finset.mem_powerset.mpr ?_, by decide⟩,
                7,by decide,by decide,h7⟩
      simp [Finset.insert_subset_iff,h2,h3]
  · refine ⟨6, by decide, from_rep l (by decide : Nat.Prime 7) hm hprev ?_, by decide⟩
    refine ⟨(Nat.squarefree_mul (m := 2) (n := 3) (by decide)).mpr
        ⟨Nat.squarefree_two, Nat.prime_three.squarefree⟩, ?_, by decide⟩
    intro r hr
    exact Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hr)

/-- The conclusion actually holds for every finite list l. -/
theorem safe (l : List ℕ) :
    ((firstP l + 1).primeFactors.filter (fun p => p ∉ l)).card ≤ 1 := by
  obtain ⟨q,hp,hm,hprev⟩ := least_missing l
  have hc : ∃ u, (u ∈ prods l ∧ ∃ r : ℕ, r.Prime ∧ r ∣ u+1 ∧ r ∉ l) ∧ u < q^2 := by
    rcases lt_or_ge q 11 with h|h
    · obtain ⟨u,_,hc,hu⟩ := small_candidate l hp hm hprev h
      exact ⟨u,hc,hu⟩
    · obtain ⟨u,hs,hf,hd,hu⟩ := uniform q hp h
      exact ⟨u,from_rep l hp hm hprev ⟨hs,hf,hd⟩,hu⟩
  obtain ⟨u,⟨hc,hn⟩,hu⟩ := hc
  exact safe_step_of_small_product l q u hprev hc hn (by nlinarith [hp.two_le])

end Brennan

theorem OMA.solution : type_of% @OMA.S_oeis_a359504.main := by
  intro j
  exact Brennan.safe (OMA.S_oeis_a359504.terms j)
