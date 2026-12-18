import OMAReductions.R_oeis_a301587_R1

-- Sieve and prime reciprocal estimates adapted from merged proofs/Erdos946.erdos_946.variants.upper_bound.lean.
-- The odd-prime product estimate is from merged proofs/Erdos387.erdos_387.R1.H1.lean.
-- General Selberg sieve development copyright 2023 Arend Mellendijk.
-- SPDX-License-Identifier: Apache-2.0
-- The bound on the number of odd prime factors adapts the argument in reductions/oeis-a301587.R1.lean.

/-!
Writing g = gcd(d,m), every pair has the form p = (d/g)t+1 and q = (m/g)t+1.
The two roots coincide only at primes dividing the difference of the slopes.
A Selberg sieve bounds each fiber. The bounded two-adic valuation lets us sum
the inverse cofactors using at most m+2 prime-power totient factors.
-/

section
open Finset ArithmeticFunction Filter Asymptotics
open scoped Topology
namespace OMA.TotientPrimePairs
theorem sum_inv_sq_Icc_le {Y X : ℕ} (hY : 2 ≤ Y) :
    (∑ p ∈ Icc Y X, (1 : ℝ) / (p*p)) ≤ 1 / ((Y : ℝ)-1) := by
  by_cases hYX : Y ≤ X
  · calc
      _ ≤ ∑ p ∈ Icc Y X, ((1 : ℝ) / ((p : ℝ)-1) - (1 : ℝ) / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hY.trans (Finset.mem_Icc.mp hp).1
        have hp0 : 0 < (p : ℝ) := by linarith
        have hp1 : 0 < (p : ℝ)-1 := by linarith
        field_simp [hp0.ne',hp1.ne']
        nlinarith
      _ = (1 : ℝ) / ((Y : ℝ)-1) - (1 : ℝ) / X := by
        have hYX' : X = Y + (X-Y) := by omega
        rw [hYX']
        clear hYX hYX'
        induction (X-Y) with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
          push_cast
          have h : (Y : ℝ) + k + 1 - 1 = Y + k := by ring
          rw [h]
          ring
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hYX), Finset.sum_empty]
    have h : (2 : ℝ) ≤ Y := by exact_mod_cast hY
    exact div_nonneg zero_le_one (by linarith)

end OMA.TotientPrimePairs
open Finset Real Filter
open scoped Topology

namespace OMA.TotientPrimePairs

theorem factorial_factorization_ge_div (N p : ℕ) (hp : p.Prime) :
    N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p N + 2) (by omega)]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 2) := by simp
  simpa only [pow_one] using
    (Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1)

theorem factorial_factorization_log (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  nth_rw 1 [← Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero N)]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      rw [Nat.mem_primesLE]
      refine ⟨le_of_not_gt (fun h => ?_), hprime⟩
      have hn : p ∈ N.factorial.factorization.support := by
        rwa [Nat.support_factorization]
      rw [Finsupp.mem_support_iff] at hn
      exact hn (Nat.factorization_factorial_eq_zero_of_lt h)
    · intro p hp h
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
      simp [h]
  · intro p hp
    simp only [Nat.cast_pow, ne_eq]
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem sum_log_prime_div_le (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / p) ≤ 2 * Real.log N := by
  by_cases hN : 0 < N
  · have hnr : 0 < (N : ℝ) := by exact_mod_cast hN
    have hlogfac : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
    rw [factorial_factorization_log] at hlogfac
    have hsum : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / p) ≤
        2 * ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpN, hprime⟩ := Nat.mem_primesLE.mp hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      have hq : 1 ≤ N / p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa)
      have hqN : N < p * (N / p + 1) := by
        simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hprime.pos).mp
          (Nat.lt_succ_self (N / p))
      have hqR : (1 : ℝ) ≤ (N / p : ℕ) := by exact_mod_cast hq
      have hqNR : (N : ℝ) < (p : ℝ) * ((N / p : ℕ) + 1) := by exact_mod_cast hqN
      have hfrac : (N : ℝ) / p ≤ 2 * (N / p : ℕ) := by
        apply (div_le_iff₀ hpR).mpr
        nlinarith
      have hf : ((N / p : ℕ) : ℝ) ≤ N.factorial.factorization p := by
        exact_mod_cast factorial_factorization_ge_div N p hprime
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
      calc
        _ = ((N : ℝ) / p) * Real.log p := by ring
        _ ≤ (2 * (N / p : ℕ)) * Real.log p :=
          mul_le_mul_of_nonneg_right hfrac hlogp
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hf hlogp]
    apply (mul_le_mul_iff_right₀ hnr).mp
    nlinarith only [hsum,hlogfac]
  · have : N = 0 := by omega
    subst N
    simp

end OMA.TotientPrimePairs
section

open Finset Real Filter Set
open scoped Topology

namespace OMA.TotientPrimePairs

noncomputable def natRpowHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ s
  map_one' := by simp
  map_mul' a b := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

theorem tsum_nat_rpow_le {s : ℝ} (hs : s < -1) :
    (∑' n : ℕ, (n : ℝ) ^ s) ≤ 1 + 1 / (-s - 1) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ s) := Real.summable_nat_rpow.2 hs
  rw [hsum.tsum_eq_zero_add]
  have hsplit := (hsum.comp_injective Nat.succ_injective).tsum_eq_zero_add
  change (∑' b : ℕ, ((b+1 : ℕ) : ℝ) ^ s) = _ at hsplit
  rw [hsplit]
  have ha : AntitoneOn (fun x : ℝ => x ^ s) (Set.Ici (1 : ℝ)) := by
    intro a ha b hb hab
    apply Real.rpow_le_rpow_of_nonpos (by linarith [show 1 ≤ a from ha]) hab
    linarith
  have hInt := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ s) 1
    (by exact_mod_cast ha) (integrableOn_Ioi_rpow_of_lt hs (by norm_num))
    (fun x hx => Real.rpow_nonneg (by
      have hx' : (1 : ℝ) < x := by exact_mod_cast hx
      linarith) s)
  norm_num only [Nat.cast_one] at hInt
  rw [integral_Ioi_rpow_of_lt hs zero_lt_one] at hInt
  simp only [Real.one_rpow, Nat.cast_zero, Real.zero_rpow (by linarith : s ≠ 0),
    zero_add] at *
  have hh : -1 / (s + 1) = 1 / (-s - 1) := by
    rw [show -s - 1 = -(s + 1) by ring, div_neg, neg_div]
  rw [hh] at hInt
  have h1 : ((fun n : ℕ => (n : ℝ) ^ s) ∘ Nat.succ) 0 = 1 := by simp
  rw [h1]
  exact add_le_add le_rfl hInt

theorem prod_inv_one_sub_rpow_le {s : ℝ} (hs : s < -1) (V : ℕ) :
    (∏ p ∈ Nat.primesLE V, (1 - (p : ℝ) ^ s)⁻¹) ≤ 1 + 1 / (-s - 1) := by
  have hsum : Summable (natRpowHom s) := Real.summable_nat_rpow.2 hs
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsum (Nat.primesLE V)
  simp only [Finset.filter_eq_self.mpr (fun p hp => (Nat.mem_primesLE.mp hp).2)] at he
  unfold natRpowHom at he
  calc
    _ = ∑' n : Nat.factoredNumbers (Nat.primesLE V), (n.1 : ℝ) ^ s := by
      simpa [one_div] using he
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ s := by
      exact Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ s)
        (Nat.factoredNumbers (Nat.primesLE V))
        (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) s) hsum
    _ ≤ _ := tsum_nat_rpow_le hs

end OMA.TotientPrimePairs
end

namespace OMA.TotientPrimePairs

theorem inv_euler_at_one_le_shift {t p : ℝ} (ht : 0 ≤ t) (hp : 2 ≤ p) :
    (1 - p⁻¹)⁻¹ ≤ (1 - p ^ (-(1+t)))⁻¹ * Real.exp (2 * t * (Real.log p / p)) := by
  have hp0 : 0 < p := by linarith
  have hl := Real.log_nonneg (show 1 ≤ p by linarith)
  have hq0 : 0 ≤ p⁻¹ := by positivity
  have hq : p⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]; gcongr
  let a := t * Real.log p
  have ha : 0 ≤ a := mul_nonneg ht hl
  have hdef : p ^ (-(1+t)) = p⁻¹ * Real.exp (-a) := by
    rw [show -(1+t) = -1 + -t by ring, Real.rpow_add hp0, Real.rpow_neg_one,
      Real.rpow_def_of_pos hp0]
    congr 2
    dsimp [a]
    ring
  have hleft : 0 < 1 - p⁻¹ := by linarith
  have hright : 0 < 1 - p ^ (-(1+t)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  rw [inv_eq_one_div (1-p⁻¹), inv_eq_one_div (1-p ^ (-(1+t))), div_mul_eq_mul_div, one_mul]
  apply (div_le_div_iff₀ hleft hright).mpr
  rw [hdef, one_mul]
  have h1 := Real.add_one_le_exp (-a)
  have h2 : p⁻¹ * (1 - Real.exp (-a)) ≤ p⁻¹ * a :=
    mul_le_mul_of_nonneg_left (by linarith) hq0
  have h3 : p⁻¹ * a ≤ (1-p⁻¹) * (2 * a * p⁻¹) := by
    have ha' : 0 ≤ a * p⁻¹ := mul_nonneg ha hq0
    nlinarith only [mul_nonneg (show 0 ≤ 1-2*p⁻¹ by linarith) ha']
  have h4 : 2 * a * p⁻¹ = 2 * t * (Real.log p / p) := by
    dsimp [a]
    ring
  rw [← h4]
  have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*a*p⁻¹)) hleft.le
  nlinarith only [h2,h3,h5]

theorem primeEulerProduct_le {V : ℕ} (hV : 2 ≤ V) :
    (∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)⁻¹)⁻¹) ≤ Real.exp 4 * (1 + Real.log V) := by
  let t := (Real.log V)⁻¹
  have hV' : (1 : ℝ) < V := by exact_mod_cast hV
  have hlog := Real.log_pos hV'
  have ht : 0 < t := by positivity
  have hterm (p : ℕ) (hp : p ∈ Nat.primesLE V) :
      (1 - (p : ℝ)⁻¹)⁻¹ ≤
        (1 - (p : ℝ) ^ (-(1+t)))⁻¹ * Real.exp (2*t*(Real.log p / p)) :=
    inv_euler_at_one_le_shift ht.le (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le)
  have hnon (p : ℕ) (hp : p ∈ Nat.primesLE V) : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)))
  have hc := Finset.prod_le_prod hnon hterm
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] at hc
  have hsum : 2*t*(∑ p ∈ Nat.primesLE V, Real.log p / p) ≤ 4 := by
    calc
      _ ≤ 2*t*(2*Real.log V) := mul_le_mul_of_nonneg_left
        (sum_log_prime_div_le V) (by positivity)
      _ = 4 := by dsimp [t]; field_simp; norm_num
  have heuler := prod_inv_one_sub_rpow_le (s := -(1+t)) (by linarith) V
  have ht' : - -(1+t) - 1 = t := by ring
  rw [ht'] at heuler
  have hlogt : 1 / t = Real.log V := by simp [t]
  rw [hlogt] at heuler
  exact hc.trans (by
    rw [mul_comm (Real.exp 4)]
    exact mul_le_mul heuler (Real.exp_le_exp.mpr hsum) (Real.exp_pos _).le (by positivity))

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset Real

theorem primeEulerProduct_ge (V : ℕ) :
    Real.log (V : ℝ) ≤ ∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hgeom {p : ℕ} (hp : p.Prime) : ‖natRpowHom (-1) p‖ < 1 := by
    change ‖(p : ℝ) ^ (-1 : ℝ)‖ < 1
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hgeom (Nat.primesLE V)).2
  simp only [Finset.filter_eq_self.mpr (fun p hp => (Nat.mem_primesLE.mp hp).2)] at hsum
  have hT (n : ℕ) (hn : n ∈ Icc 1 V) : n ∈ Nat.factoredNumbers (Nat.primesLE V) := by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hb,
      Nat.prime_of_mem_primeFactors hp⟩
  let I : (↥(Icc 1 V) : Type) → Nat.factoredNumbers (Nat.primesLE V) :=
    fun i => ⟨i.1,hT i.1 i.2⟩
  have hi : Function.Injective I := fun x y h => Subtype.ext (congrArg (fun a : Nat.factoredNumbers (Nat.primesLE V) => a.1) h)
  have hpart : (∑ n ∈ Icc 1 V, (n : ℝ)⁻¹) ≤
      ∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hbound := hsum.summable.sum_le_tsum
      (Finset.univ.map ⟨I,hi⟩) (fun n _ => by change 0 ≤ (n.1 : ℝ)^(-1:ℝ); positivity)
    rw [hsum.tsum_eq, Finset.sum_map] at hbound
    change (∑ i : (Icc 1 V), ((i.1 : ℕ) : ℝ)^(-1:ℝ)) ≤
      ∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)^(-1:ℝ))⁻¹ at hbound
    simp only [Real.rpow_neg_one] at hbound
    rw [← Finset.sum_attach (s := Icc 1 V) (fun n => (n : ℝ)⁻¹)]
    exact hbound
  apply le_trans _ hpart
  have hlog := log_add_one_le_harmonic V
  rw [harmonic_eq_sum_Icc] at hlog
  push_cast at hlog
  by_cases hV : V = 0
  · simp [hV]
  · refine (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hV) (by norm_cast; omega)).trans hlog

end OMA.TotientPrimePairs

/- We use the upper Selberg sieve for two nonproportional linear polynomials.

The general upper sieve proof below is adapted from Arend Mellendijk's Apache-2.0
formalization in PrimeNumberTheoremAnd, commit 55270df80721, as ported to this
Mathlib version in open-math-agents PR 2155. The use of the sieve for the
two-polynomial count is specific to this proof.
-/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/
section
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)

theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem inv_antitoneOn_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    AntitoneOn (fun x:R ↦ x⁻¹) (Set.Ioi 0) := by
  convert inv_sub_antitoneOn_gt (R:=R) 0; ring

theorem inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr; norm_num
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc
    norm_num

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

theorem sum_inv_le_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
  by
  rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn] : 1 ∈ Icc 1 n), add_comm]
  gcongr
  · norm_num
  simp only [Icc_erase_left]
  calc
    ∑ d ∈ Ico 2 (n + 1), (d : ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
    _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
    _ = Real.log ↑n := ?_
  · congr; norm_num;
  · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x : ℝ => (x - 1)⁻¹
    · linarith [hn]
    apply inv_sub_antitoneOn_Icc; norm_num
  rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
  · norm_num
  norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]

theorem sum_inv_le_log_real (y : ℝ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
  trans (1 + Real.log (⌊y⌋₊))
  · apply sum_inv_le_log (⌊y⌋₊)
    apply le_floor; norm_cast
  gcongr
  · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
  · apply floor_le; linarith

theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
    · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [if_pos h]
    rw [if_neg h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [if_pos]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    gcongr
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    apply sum_inv_le_log_real
    linarith

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP

end Aux
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/
section
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

abbrev selbergTerms := BoundingSieve.selbergTerms (s := s)

theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = s.nu d * ∏ p ∈ d.primeFactors, 1/(1 - s.nu p) := by
  simpa only [selbergTerms, one_div] using BoundingSieve.selbergTerms_apply (s := s) d
section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

end UpperBoundSieve

section SieveLemmas

theorem selbergTerms_pos (l : ℕ) (hl : l ∣ s.prodPrimes) : 0 < (SelbergSieve.selbergTerms s) l := by
  exact BoundingSieve.selbergTerms_pos hl
theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  exact BoundingSieve.selbergTerms_isMultiplicative
theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by
  exact BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

section LambdaSquared

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2 :=
  by simpa only [selbergTerms, one_div] using BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq (s := s) w
end LambdaSquared

end SelbergSieve
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module selberg
-/
section
noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0

theorem selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
  else 0

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [selbergWeights, if_neg hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ s.level) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors s.prodPrimes,
          if (d * m) ^ 2 ≤ s.level ∧ Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

theorem sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]

  apply symm
  rw [sum_mul_subst d s.prodPrimes]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans ((s.nu d)⁻¹ * (s.nu d) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ s.level then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared (SelbergSieve.selbergWeights s)

theorem weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ s.level) : (SelbergSieve.selbergMuPlus s) d = 0 := by
  apply lambdaSquared_eq_zero_of_support _ s.level _ d hd
  apply s.selbergWeights_eq_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), BoundingSieve.upperMoebius_lambdaSquared (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms (s.toBoundingSieve)) l *
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos

theorem eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private theorem _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ s.level ↔
    (k * m) ^ 2 ≤ s.level ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
          then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ s.level ∧
      Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [if_pos hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]

theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors s.prodPrimes) :
    |(SelbergSieve.selbergMuPlus s) n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [if_pos h, if_pos h]
      apply mul_le_one₀ (s.selberg_bound_weights d1) (abs_nonneg <| (SelbergSieve.selbergWeights s) d2)
        (s.selberg_bound_weights d2)
    rw [if_neg h, if_neg h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s := s.toBoundingSieve)) d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      s.totalMass / (SelbergSieve.selbergBoundingSum s) +
        ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
  let μPlus := s.selbergUbSieve
  calc
    siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve
end
end

namespace OMA.TotientPrimePairs

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.omega

noncomputable def residueDensity (K : ℕ → ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => (K p : ℝ) / p)

theorem residueDensity_prime {K : ℕ → ℕ} {p : ℕ} (hp : p.Prime) :
    residueDensity K p = (K p : ℝ) / p := by
  rw [residueDensity, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
    Nat.Prime.primeFactors hp, Finset.prod_singleton]

/-- An interval sieve with weights indexed by the part of the polynomial value
    supported on the sieving primes. -/
noncomputable def intervalSieve (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z)
    (hK : ∀ p : ℕ, p.Prime → p ∣ P → 0 < K p ∧ K p < p) : SelbergSieve where
  support := P.divisors
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights d := ((range N).filter (fun n => (F n).gcd P = d)).card
  weights_nonneg _ := by positivity
  totalMass := N
  nu := residueDensity K
  nu_mult := IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime p hp hd := by
    rw [residueDensity_prime hp]
    exact div_pos (by exact_mod_cast (hK p hp hd).1) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp hd := by
    rw [residueDensity_prime hp]
    apply (div_lt_one (by exact_mod_cast hp.pos)).2
    exact_mod_cast (hK p hp hd).2
  level := z
  one_le_level := hz

theorem gcd_in_divisors {P : ℕ} (hP : Squarefree P) (n : ℕ) :
    n.gcd P ∈ P.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hP.ne_zero⟩

theorem intervalSieve_multSum (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z) (hK)
    {d : ℕ} (hd : d ∣ P) :
    (intervalSieve F K N P z hP hz hK).multSum d =
      ((range N).filter (fun n => d ∣ F n)).card := by
  classical
  unfold BoundingSieve.multSum
  change (∑ k ∈ P.divisors, if d ∣ k then
    (((range N).filter (fun n => (F n).gcd P = k)).card : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  have hfilter (k : ℕ) (hk : k ∈ P.divisors.filter (fun k => d ∣ k)) :
      ((range N).filter (fun n => (F n).gcd P = k)) =
        (((range N).filter (fun n => d ∣ F n)).filter (fun n => (F n).gcd P = k)) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hn,he⟩
      exact ⟨⟨hn,((Finset.mem_filter.mp hk).2.trans (he ▸ Nat.gcd_dvd_left (F n) P))⟩,he⟩
    · rintro ⟨⟨hn,_⟩,he⟩
      exact ⟨hn,he⟩
  have hmap (n : ℕ) (hn : n ∈ (range N).filter (fun n => d ∣ F n)) :
      (F n).gcd P ∈ P.divisors.filter (fun k => d ∣ k) :=
    Finset.mem_filter.mpr ⟨gcd_in_divisors hP _, Nat.dvd_gcd (Finset.mem_filter.mp hn).2 hd⟩
  apply Eq.trans (Finset.sum_congr rfl (fun k hk => by rw [hfilter k hk]))
  norm_cast
  exact (Finset.card_eq_sum_card_fiberwise hmap).symm

theorem intervalSieve_siftedSum (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z) (hK) :
    (intervalSieve F K N P z hP hz hK).siftedSum =
      ((range N).filter (fun n => P.Coprime (F n))).card := by
  classical
  unfold BoundingSieve.siftedSum
  change (∑ k ∈ P.divisors, if P.Coprime k then
    (((range N).filter (fun n => (F n).gcd P = k)).card : ℝ) else 0) = _
  have hfilter : P.divisors.filter (fun k => P.Coprime k) = {1} := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · intro ⟨⟨hk,_⟩,hc⟩
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right hk] at hc
      exact hc
    · rintro rfl
      exact ⟨⟨one_dvd _,hP.ne_zero⟩,Nat.coprime_one_right _⟩
  rw [← Finset.sum_filter, hfilter, Finset.sum_singleton]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext n
  simp only [Finset.mem_filter, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm P]

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset

theorem nat_quotient_roundoff (N d : ℕ) (hd : 0 < d) :
    ((N/d : ℕ) : ℝ) ≤ N / d ∧
      (N : ℝ) / d < ((N/d : ℕ) : ℝ) + 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  · apply (div_lt_iff₀ hdR).mpr
    have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N/d))
    exact_mod_cast h

theorem modEq_card_roundoff (N d a : ℕ) (hd : 0 < d) :
    |((Finset.range N).filter (fun n => n ≡ a [MOD d])).card - ((N : ℝ) / d)| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd a]
  have h := nat_quotient_roundoff N d hd
  push_cast
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [h.1,h.2]

/-- A union of residue classes in a finite interval has rounding error at most
    the number of classes. -/
theorem residues_roundoff (R : Finset ℕ) {N d : ℕ} (hd : 0 < d)
    (hR : R ⊆ Finset.range d) :
    |(((Finset.range N).filter (fun n => n % d ∈ R)).card : ℝ) -
       (R.card : ℝ) * ((N : ℝ) / d)| ≤ R.card := by
  have hmap (n : ℕ) (hn : n ∈ (range N).filter (fun n => n%d ∈ R)) : n%d ∈ R :=
    (Finset.mem_filter.mp hn).2
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have hterm (a : ℕ) (ha : a ∈ R) :
      ((range N).filter (fun n => n%d ∈ R) |>.filter (fun n => n%d = a)) =
        (range N).filter (fun n => n ≡ a [MOD d]) := by
    ext n
    have hd' : a < d := Finset.mem_range.mp (hR ha)
    simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hd']
    exact ⟨fun ⟨⟨hn,_⟩,he⟩ => ⟨hn,he⟩, fun ⟨hn,he⟩ => ⟨⟨hn,he.symm ▸ ha⟩,he⟩⟩
  rw [hcard]
  push_cast
  have hconst : (R.card : ℝ) * ((N : ℝ) / d) = ∑ _ ∈ R, (N : ℝ) / d := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := R)
    (g := fun _ => (1 : ℝ)) (f := fun a => |(((range N).filter (fun n => n%d ∈ R) |>.filter
      (fun n => n%d = a)).card : ℝ) - (N : ℝ) / d|) (fun a ha => by
        rw [hterm a ha]
        exact modEq_card_roundoff N d a hd)
  simpa using h

theorem intervalSieve_abs_rem_le (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z) (hK)
    {d : ℕ} (hd : d ∣ P) (R : Finset ℕ) (hR : R ⊆ Finset.range d)
    (hclasses : ∀ n : ℕ, d ∣ F n ↔ n % d ∈ R)
    (hRcard : R.card = ∏ p ∈ d.primeFactors, K p) :
    |(intervalSieve F K N P z hP hz hK).rem d| ≤ R.card := by
  have hdsq := hP.squarefree_of_dvd hd
  rw [BoundingSieve.rem, intervalSieve_multSum _ _ _ _ _ _ _ _ hd]
  change |(((range N).filter (fun n => d ∣ F n)).card : ℝ) - residueDensity K d * N| ≤ _
  simp_rw [hclasses, residueDensity, ArithmeticFunction.prodPrimeFactors_apply hdsq.ne_zero]
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← hRcard,
    Nat.prod_primeFactors_of_squarefree hdsq]
  have he : ((R.card : ℝ) / d) * N = (R.card : ℝ) * ((N : ℝ) / d) := by ring
  rw [he]
  exact residues_roundoff R (Nat.pos_of_ne_zero hdsq.ne_zero) hR

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset
open scoped Function

def residues (F : ℕ → ℕ) (d : ℕ) : Finset ℕ :=
  (range d).filter (fun n => d ∣ F n)

theorem prime_modEq_imp_modEq {a b d : ℕ} (hd : Squarefree d)
    (h : ∀ p ∈ d.primeFactors, a ≡ b [MOD p]) :
    a ≡ b [MOD d] := by
  have hcop : d.primeFactorsList.Pairwise Nat.Coprime :=
    hd.nodup_primeFactorsList.pairwise_of_forall_ne (fun x hx y hy hne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactorsList hx)
        (Nat.prime_of_mem_primeFactorsList hy)).mpr hne)
  rw [← Nat.prod_primeFactorsList hd.ne_zero]
  exact (Nat.modEq_list_prod_iff hcop).mpr
    (fun i => h _ (List.mem_toFinset.mpr (List.get_mem ..)))

theorem dvd_iff_prime_dvd {n d : ℕ} (hd : Squarefree d) :
    d ∣ n ↔ ∀ p ∈ d.primeFactors, p ∣ n := by
  simp only [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h p hp => h.of_dvd (Nat.dvd_of_mem_primeFactors hp),
    fun h => prime_modEq_imp_modEq hd h⟩

/-- Chinese remaindering identifies the allowed residue classes for a squarefree
    modulus with the independent choices for its prime factors. -/
theorem residues_card_crt (F : ℕ → ℕ)
    (hper : ∀ p a b : ℕ, a ≡ b [MOD p] → (p ∣ F a ↔ p ∣ F b))
    {d : ℕ} (hd : Squarefree d) :
    (residues F d).card = ∏ p ∈ d.primeFactors, (residues F p).card := by
  classical
  let P := d.primeFactors
  let R := Fintype.piFinset (fun p : P => residues F p.1)
  have hpos (p : ℕ) (hp : p ∈ P) : p ≠ 0 :=
    (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hcop : Set.Pairwise (P : Set ℕ) (Nat.Coprime on id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  let small (n : ℕ) (p : P) := n % p.val
  suffices hh : (residues F d).card = R.card by
    rw [hh]
    rw [Fintype.card_piFinset, ← Finset.prod_attach P (fun p => (residues F p).card)]
    rfl
  refine Finset.card_bij (fun n _ => small n) ?_ ?_ ?_
  · intro n hn
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := ((dvd_iff_prime_dvd hd).mp (Finset.mem_filter.mp hn).2) p.1 p.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (hpos p.1 p.2))),
      (hper p.1 n (n % p.1) (by simp [Nat.ModEq])).mp h⟩
  · intro a ha b hb he
    have hab := prime_modEq_imp_modEq hd (fun p hp => congrFun he ⟨p,hp⟩)
    exact hab.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  · intro f hf
    let A := fun p => if h : p ∈ P then f ⟨p,h⟩ else 0
    let c := Nat.chineseRemainderOfFinset A id P hpos hcop
    have hc : c.val < d := by
      simpa [P, Nat.prod_primeFactors_of_squarefree hd] using
        (Nat.chineseRemainderOfFinset_lt_prod A id hpos hcop)
    have hmod (p : P) : c.val ≡ f p [MOD p.val] := by
      simpa [A] using c.property p.1 p.2
    have hf' := Fintype.mem_piFinset.mp hf
    refine ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, ?_⟩, ?_⟩
    · apply (dvd_iff_prime_dvd hd).mpr
      intro p hp
      exact (hper p c.val (f ⟨p,hp⟩) (hmod ⟨p,hp⟩)).mpr
        (Finset.mem_filter.mp (hf' ⟨p,hp⟩)).2
    · funext p
      exact Eq.trans (hmod p : c.val % p.val = f p % p.val) (Nat.mod_eq_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp (hf' p)).1))

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset

def linearPair (a b c e t : ℕ) : ℕ := (a*t+c)*(b*t+e)

theorem linearPair_periodic (a b c e p r s : ℕ) (h : r ≡ s [MOD p]) :
    p ∣ linearPair a b c e r ↔ p ∣ linearPair a b c e s := by
  have hh : linearPair a b c e r ≡ linearPair a b c e s [MOD p] :=
    ((h.mul_left a).add_right c).mul ((h.mul_left b).add_right e)
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h0 => hh.symm.trans h0, fun h0 => hh.trans h0⟩

/-- The unique root of a nonconstant linear polynomial modulo a prime. -/
theorem linear_root_nat {p a c : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) :
    ∃ r : ℕ, r < p ∧ ∀ t : ℕ, t < p → (p ∣ a*t+c ↔ t = r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let y : ZMod p := -(c : ZMod p) / a
  have ha' : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  refine ⟨y.val, ZMod.val_lt y, ?_⟩
  intro t ht
  have hy : ((y.val : ℕ) : ZMod p) = y := ZMod.natCast_zmod_val y
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add]
  constructor
  · intro h
    have h' : (t : ZMod p) = y := by
      apply (eq_div_iff ha').mpr
      linear_combination h
    exact (ZMod.val_natCast_of_lt ht).symm.trans (congrArg ZMod.val h')
  · intro h
    rw [h,hy,show (a : ZMod p) * y = -(c : ZMod p) by dsimp [y]; field_simp]
    abel


end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs

open Finset Real

/-- Divisors of a squarefree positive integer enumerate its subsets of primes. -/
theorem sum_divisors_prime_product {P : ℕ} (hP : Squarefree P)
    (g : ℕ → ℝ) :
    (∑ d ∈ P.divisors, ∏ p ∈ d.primeFactors, g p) =
      ∏ p ∈ P.primeFactors, (1 + g p) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ (by simp)
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP.ne_zero)
  · intro d hd e he hex
    rw [← Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)),
      ← Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)), hex]
  · intro T hT
    have ht := Finset.mem_powerset.mp hT
    refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_,hP.ne_zero⟩, ?_⟩
    · rw [← Nat.prod_primeFactors_of_squarefree hP]
      exact Finset.prod_dvd_prod_of_subset _ _ _ ht
    · exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (ht hp))

/-- The upper sieve can use the full local Euler product whenever the
    omitted divisor weights are collectively at most half that product. -/
theorem selberg_product_lower_of_tail (s : SelbergSieve) (g : ℕ → ℝ)
    (hg : ∀ d ∈ s.prodPrimes.divisors, SelbergSieve.selbergTerms s.toBoundingSieve d =
      ∏ p ∈ d.primeFactors, g p)
    (htail : (∑ d ∈ s.prodPrimes.divisors,
      if (d : ℝ)^2 ≤ s.level then 0 else ∏ p ∈ d.primeFactors, g p) ≤
      (∏ p ∈ s.prodPrimes.primeFactors, (1 + g p)) / 2) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 + g p)) / 2 ≤ s.selbergBoundingSum := by
  unfold SelbergSieve.selbergBoundingSum
  have hsum := sum_divisors_prime_product s.prodPrimes_squarefree g
  have hsplit :
      (∑ d ∈ s.prodPrimes.divisors,
        if (d : ℝ)^2 ≤ s.level then SelbergSieve.selbergTerms s.toBoundingSieve d else 0) +
      (∑ d ∈ s.prodPrimes.divisors,
        if (d : ℝ)^2 ≤ s.level then 0 else ∏ p ∈ d.primeFactors, g p) =
      ∑ d ∈ s.prodPrimes.divisors, ∏ p ∈ d.primeFactors, g p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hg d hd]
    split_ifs <;> simp
  linarith

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset Real Nat

theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1/2) :
    Real.exp x - 1 ≤ 2 * x := by
  apply sub_le_iff_le_add.mpr
  refine (Real.exp_le_two_add_div_two_sub hx0 (by linarith)).trans ?_
  apply (div_le_iff₀ (by linarith : 0 < 2-x)).mpr
  nlinarith [mul_nonneg hx0 (show 0 ≤ 1-x by linarith)]

theorem selberg_terms_prime_product (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    SelbergSieve.selbergTerms s.toBoundingSieve d =
      ∏ p ∈ d.primeFactors, s.nu p / (1 - s.nu p) := by
  rw [SelbergSieve.selbergTerms_apply, ← s.toBoundingSieve.prod_primeFactors_nu hd,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => by ring

/-- The sieve denominator retains a positive fraction of the local Euler product
    when the sieve level is a fixed sufficiently large power of the prime cutoff. -/
theorem selberg_product_lower (s : SelbergSieve) {V : ℕ} (hV : 2 ≤ V)
    (hlevel : s.level = (V : ℝ)^128)
    (hP : s.prodPrimes.primeFactors ⊆ Nat.primesLE V)
    (hnu : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 2/(p : ℝ)) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) / 2 ≤
      s.selbergBoundingSum := by
  classical
  let P := s.prodPrimes
  let g := fun p => s.nu p / (1 - s.nu p)
  let t := (2 * Real.log (V : ℝ))⁻¹
  have hlog : 0 < Real.log (V : ℝ) := Real.log_pos (by exact_mod_cast hV)
  have ht : 0 < t := by positivity
  have hpos (p : ℕ) (hp : p ∈ P.primeFactors) : 0 < s.nu p :=
    s.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hlt (p : ℕ) (hp : p ∈ P.primeFactors) : s.nu p < 1 :=
    s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hg (p : ℕ) (hp : p ∈ P.primeFactors) : 0 ≤ g p :=
    div_nonneg (hpos p hp).le (sub_nonneg.mpr (hlt p hp).le)
  have hiden (p : ℕ) (hp : p ∈ P.primeFactors) : 1+g p = (1-s.nu p)⁻¹ := by
    dsimp [g]
    field_simp [(sub_pos.mpr (hlt p hp)).ne']
    ring
  rw [show (∏ p ∈ P.primeFactors, (1-s.nu p)⁻¹) = ∏ p ∈ P.primeFactors, (1+g p) from
    Finset.prod_congr rfl fun p hp => (hiden p hp).symm]
  apply selberg_product_lower_of_tail s g
  · intro d hd
    exact selberg_terms_prime_product s (Nat.dvd_of_mem_divisors hd)
  let u := fun p : ℕ => t * Real.log (p : ℝ)
  have hu (p : ℕ) (hp : p ∈ P.primeFactors) : 0 ≤ u p ∧ u p ≤ 1/2 := by
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have hpV : (p : ℝ) ≤ V := by exact_mod_cast (Nat.mem_primesLE.mp (hP hp)).1
    refine ⟨mul_nonneg ht.le (Real.log_nonneg hpR), ?_⟩
    calc
      _ ≤ t * Real.log V := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith) hpV) ht.le
      _ = _ := by dsimp [t]; field_simp
  have hloc (p : ℕ) (hp : p ∈ P.primeFactors) :
      1+g p * Real.exp (u p) ≤ (1+g p) * Real.exp (2 * s.nu p * u p) := by
    have hgap : 0 < 1-s.nu p := sub_pos.mpr (hlt p hp)
    have hid : 1 + g p * Real.exp (u p) =
        (1+g p) * (1+s.nu p * (Real.exp (u p)-1)) := by
      dsimp [g]
      field_simp [hgap.ne']
      ring
    rw [hid]
    apply mul_le_mul_of_nonneg_left _ (by linarith [hg p hp])
    refine (show 1+s.nu p*(Real.exp (u p)-1) ≤ 2*s.nu p*u p+1 by
      nlinarith only [mul_le_mul_of_nonneg_left
        (exp_sub_one_le_two_mul (hu p hp).1 (hu p hp).2) (hpos p hp).le]).trans
      (Real.add_one_le_exp _)
  have htot : ∑ p ∈ P.primeFactors, 2*s.nu p*u p ≤ 4 := by
    calc
      _ ≤ ∑ p ∈ P.primeFactors, (4*t) * (Real.log (p : ℝ) / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hi := mul_le_mul_of_nonneg_left (hnu p hp) (show 0 ≤ 2*u p by linarith [(hu p hp).1])
        dsimp [u] at hi
        convert hi using 1 <;> ring
      _ ≤ ∑ p ∈ Nat.primesLE V, (4*t) * (Real.log (p : ℝ) / p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hP
        intro p hp _
        have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
        exact mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg hpR) (by positivity))
      _ ≤ (4*t) * (2*Real.log V) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_log_prime_div_le V) (by positivity)
      _ = 4 := by dsimp [t]; field_simp
  have hexp : ∏ p ∈ P.primeFactors, (1+g p * Real.exp (u p)) ≤
      (∏ p ∈ P.primeFactors, (1+g p)) * Real.exp 4 := by
    have h := Finset.prod_le_prod
      (fun p hp => add_nonneg zero_le_one (mul_nonneg (hg p hp) (Real.exp_pos _).le)) hloc
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htot)
      (Finset.prod_nonneg (fun p hp => by linarith [hg p hp])))
  have h32 : t * (64 * Real.log (V : ℝ)) = 32 := by dsimp [t]; field_simp; norm_num
  have hterm (d : ℕ) (hd : d ∈ P.divisors) :
      (if (d : ℝ)^2 ≤ s.level then 0 else ∏ p ∈ d.primeFactors, g p) ≤
      Real.exp (-32) * ∏ p ∈ d.primeFactors, (g p * Real.exp (u p)) := by
    have hdsq := s.prodPrimes_squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    have dsub := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) s.prodPrimes_squarefree.ne_zero
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have hnon : 0 ≤ ∏ p ∈ d.primeFactors, g p :=
      Finset.prod_nonneg fun p hp => hg p (dsub hp)
    split_ifs with hdlev
    · positivity
    · rw [show Real.exp (-32) * ((∏ p ∈ d.primeFactors, g p) *
          Real.exp (∑ p ∈ d.primeFactors, u p)) =
          (∏ p ∈ d.primeFactors, g p) * Real.exp ((∑ p ∈ d.primeFactors, u p)-32) by
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring]
      conv_lhs => rw [← mul_one (∏ p ∈ d.primeFactors, g p)]
      apply mul_le_mul_of_nonneg_left _ hnon
      rw [Real.one_le_exp_iff]
      have hpr : ∑ p ∈ d.primeFactors, Real.log (p : ℝ) = Real.log d := by
        rw [← Real.log_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hdsq]
        exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hdsq.ne_zero
      have hVpos : (0 : ℝ) < V := by positivity
      have hdlog : 64*Real.log (V : ℝ) ≤ Real.log d := by
        have H := Real.log_le_log (pow_pos hVpos 128) (lt_of_not_ge (hlevel ▸ hdlev)).le
        rw [Real.log_pow, Real.log_pow] at H
        norm_num at H
        linarith
      dsimp [u]
      rw [← Finset.mul_sum, hpr]
      linarith only [mul_le_mul_of_nonneg_left hdlog ht.le,h32]
  calc
    _ ≤ ∑ d ∈ P.divisors, Real.exp (-32) * ∏ p ∈ d.primeFactors, (g p * Real.exp (u p)) :=
      Finset.sum_le_sum hterm
    _ = Real.exp (-32) * ∏ p ∈ P.primeFactors, (1+g p * Real.exp (u p)) := by
      rw [← Finset.mul_sum, sum_divisors_prime_product s.prodPrimes_squarefree]
    _ ≤ Real.exp (-32) * ((∏ p ∈ P.primeFactors, (1+g p)) * Real.exp 4) :=
      mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm (Real.exp (-32)), mul_assoc, ← Real.exp_add]
      have he : Real.exp ((-32) + 4) ≤ 1/2 := by
        have h := Real.add_one_le_exp 28
        rw [show ((-32) + 4 : ℝ) = -28 by norm_num, Real.exp_neg]
        apply (inv_le_comm₀ (Real.exp_pos _) (by positivity)).2
        norm_num at *
        linarith
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left he
        (Finset.prod_nonneg (fun p hp => by linarith [hg p hp]))

end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs

open Finset Real Nat

noncomputable def singlePrimeWeight (p : ℕ) : ℝ := ((p - 1 : ℕ) : ℝ)⁻¹

theorem singlePrimeWeight_nonneg (p : ℕ) : 0 ≤ singlePrimeWeight p := by
  unfold singlePrimeWeight
  positivity

theorem sum_singlePrimeWeight_le {V : ℕ} (hV : 2 ≤ V) :
    (∑ p ∈ Nat.primesLE V, singlePrimeWeight p) ≤ Real.log (1+Real.log V) + 6 := by
  let P := Nat.primesLE V
  have hmain : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ Real.log (1+Real.log V)+4 := by
    have hpos (p : ℕ) (hp : p ∈ P) : (0:ℝ) < 1-(p:ℝ)⁻¹ := by
      apply sub_pos.mpr
      apply inv_lt_one_of_one_lt₀
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    have hc := Real.log_le_log (Finset.prod_pos (fun p hp => inv_pos.mpr (hpos p hp)))
      (primeEulerProduct_le hV)
    have hpV : (1:ℝ) < V := by exact_mod_cast hV
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_prod] at hc
    · have hbound : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, Real.log ((1-(p:ℝ)⁻¹)⁻¹) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos (hpos p hp)]
      linarith
    · exact fun p hp => (inv_pos.mpr (hpos p hp)).ne'
  have htail : (∑ p ∈ P, 2 / ((p : ℝ)^2)) ≤ 2 := by
    have hsub : P ⊆ Icc 2 V := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 2 / ((p : ℝ)^2))
      hsub (by intros; positivity)
    refine h.trans ?_
    have hrewrite : (∑ p ∈ Icc 2 V, 2 / (p : ℝ)^2) =
        2 * ∑ p ∈ Icc 2 V, (1 : ℝ)/(p*p) := by
      rw [Finset.mul_sum]
      simp only [sq,mul_one_div]
    rw [hrewrite]
    have hh := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (X := V) (Y := 2) (by decide))
      (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hc : (∑ p ∈ P, singlePrimeWeight p) ≤
      (∑ p ∈ P, (p : ℝ)⁻¹) + ∑ p ∈ P, 2 / ((p : ℝ)^2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hp0 : (0:ℝ) < p := by linarith
    have hp1 : (0:ℝ) < (p:ℝ)-1 := by linarith
    rw [singlePrimeWeight, Nat.cast_sub (by exact_mod_cast (show (1:ℝ) ≤ p by linarith)), Nat.cast_one]
    field_simp [hp0.ne',hp1.ne']
    nlinarith
  linarith


end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.omega

def oddPrimesLE (V : ℕ) := (Nat.primesLE V).erase 2
def oddPrimorial (V : ℕ) := ∏ p ∈ oddPrimesLE V, p
def pairRootCount (a b p : ℕ) : ℕ := if p ∣ a*b then 1 else 2

theorem oddPrimorial_sqfree (V : ℕ) : Squarefree (oddPrimorial V) := by
  apply (squarefree_primorial V).squarefree_of_dvd
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)

theorem oddPrimorial_factors (V : ℕ) :
    (oddPrimorial V).primeFactors = oddPrimesLE V :=
  Nat.primeFactors_prod fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2

theorem pairRootCount_bounds (a b V : ℕ) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ oddPrimorial V) : 0 < pairRootCount a b p ∧ pairRootCount a b p < p := by
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,hd,(oddPrimorial_sqfree V).ne_zero⟩
  rw [oddPrimorial_factors] at hpm
  have h2 := (Finset.mem_erase.mp hpm).1
  have hp2 := hp.two_le
  unfold pairRootCount
  split_ifs <;> omega

noncomputable def primeEulerFactor (p : ℕ) : ℝ := 1-(p : ℝ)⁻¹

theorem primeEulerFactor_bounds {p : ℕ} (hp : p.Prime) :
    0 < primeEulerFactor p ∧ primeEulerFactor p ≤ 1 := by
  unfold primeEulerFactor
  constructor
  · apply sub_pos.mpr
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  · exact sub_le_self _ (by positivity)

theorem totient_cast_euler (n : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, primeEulerFactor p := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simpa [primeEulerFactor,Rat.cast_sum,Rat.cast_prod] using h

theorem pairEulerProduct_ge {a b V : ℕ} (hab : (a*b) ≠ 0) (hV : 2 ≤ V) :
    (Real.log (V : ℝ))^2 * ((a*b).totient : ℝ) / ((a*b : ℕ) : ℝ) / 4 ≤
      ∏ p ∈ oddPrimesLE V, (1 - (pairRootCount a b p : ℝ) / p)⁻¹ := by
  let P := oddPrimesLE V
  let α := primeEulerFactor
  let δ := fun p : ℕ => if p ∣ a*b then α p else 1
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 3 ≤ p := by
    obtain ⟨hn2,hm⟩ := Finset.mem_erase.mp h
    have hp := (Nat.mem_primesLE.mp hm).2
    have hp2 := hp.two_le
    exact ⟨hp,by omega⟩
  have hα (p : ℕ) (h : p ∈ P) : 0 < α p ∧ α p ≤ 1 := primeEulerFactor_bounds (hp p h).1
  have hprod :
      (∏ p ∈ P, (α p)⁻¹)^2 * ∏ p ∈ P, δ p ≤
        ∏ p ∈ P, (1 - (pairRootCount a b p : ℝ) / p)⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro p h; dsimp [δ]; split_ifs <;> positivity [(hα p h).1]
    · intro p h
      have hpR : (3:ℝ) ≤ p := by exact_mod_cast (hp p h).2
      have hp0 : (0:ℝ)<p := by linarith
      by_cases hpab : p ∣ a*b
      · simp only [pairRootCount,δ,if_pos hpab,Nat.cast_one]
        rw [inv_pow, show 1-(1:ℝ)/p = α p by simp only [α,primeEulerFactor,one_div]]
        field_simp [(hα p h).1.ne']
        rfl
      · simp only [pairRootCount,δ,if_neg hpab,Nat.cast_ofNat,mul_one,inv_pow]
        have hgap : 0 < 1-(2:ℝ)/p := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
        apply inv_anti₀ hgap
        dsimp [α,primeEulerFactor]
        rw [div_eq_mul_inv]
        nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
  have hδ : (∏ p ∈ (a*b).primeFactors, α p) ≤ ∏ p ∈ P, δ p := by
    have he : P.filter (fun p => p ∣ a*b) = P ∩ (a*b).primeFactors := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter,Nat.mem_primeFactors]
      exact ⟨fun ⟨h,hpab⟩ => ⟨h,(hp p h).1,hpab,hab⟩,fun ⟨h,_,hpab,_⟩ => ⟨h,hpab⟩⟩
    dsimp [δ]
    rw [← Finset.prod_filter,he]
    apply Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_right
    · intro p hp; exact (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors hp)).1.le
    · intro p hp _; exact (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors hp)).2
  have h2mem : 2 ∈ Nat.primesLE V := Nat.mem_primesLE.mpr ⟨hV,Nat.prime_two⟩
  have he2 : (α 2)⁻¹ * ∏ p ∈ P, (α p)⁻¹ =
      ∏ p ∈ Nat.primesLE V, (α p)⁻¹ := Finset.mul_prod_erase _ (fun p => (α p)⁻¹) h2mem
  have hh : (α 2)⁻¹ = 2 := by norm_num [α,primeEulerFactor]
  have hpl : Real.log (V : ℝ) / 2 ≤ ∏ p ∈ P, (α p)⁻¹ := by
    have h := primeEulerProduct_ge V
    change Real.log (V : ℝ) ≤ ∏ p ∈ Nat.primesLE V, (α p)⁻¹ at h
    rw [← he2,hh] at h
    linarith
  have hlog : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ V by omega))
  have hmain : (Real.log (V : ℝ)/2)^2 * (∏ p ∈ (a*b).primeFactors, α p) ≤
      (∏ p ∈ P, (α p)⁻¹)^2 * ∏ p ∈ P, δ p := by
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hpl _) hδ
    · exact Finset.prod_nonneg (fun _ hp => (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors hp)).1.le)
    · positivity
  refine le_trans ?_ (hmain.trans hprod)
  rw [totient_cast_euler]
  have hne : (((a*b : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hab
  field_simp
  dsimp [α]
  apply le_of_eq
  ring

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.omega

theorem linearPair_sieve_bound {a b E V N : ℕ} (hV : 2 ≤ V)
    (hE : E ≠ 0)
    (hroots : ∀ p : ℕ, p.Prime → (residues (linearPair a b 1 1) p).card = pairRootCount E 1 p) :
    (((range N).filter (fun n => (oddPrimorial V).Coprime (linearPair a b 1 1 n))).card : ℝ) ≤
      8 * N * (E : ℝ) / E.totient /
        (Real.log (V : ℝ))^2 + (V : ℝ)^640 := by
  classical
  let F := linearPair a b 1 1
  let K := pairRootCount E 1
  let P := oddPrimorial V
  let Z := (V : ℝ)^128
  have hP := oddPrimorial_sqfree V
  have hZ : 1 ≤ Z := one_le_pow₀ (by exact_mod_cast (show 1 ≤ V by omega))
  have hK (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ P) : 0 < K p ∧ K p < p :=
    pairRootCount_bounds E 1 V hp hpdvd
  let s := intervalSieve F K N P Z hP hZ hK
  have hbound := SelbergSieve.selberg_bound_simple s
  have hprime : P.primeFactors ⊆ Nat.primesLE V := by
    rw [oddPrimorial_factors]
    exact Finset.erase_subset _ _
  have hnu (p : ℕ) (hp : p ∈ P.primeFactors) : s.nu p ≤ 2/(p:ℝ) := by
    change residueDensity K p ≤ _
    rw [residueDensity_prime (Nat.prime_of_mem_primeFactors hp)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [K,pairRootCount]
    split_ifs <;> norm_num
  have hprod := selberg_product_lower s hV rfl hprime hnu
  have hprod0 := pairEulerProduct_ge (a := E) (b := 1) (by simpa using hE) hV
  have hprod' : (Real.log (V:ℝ))^2 * ((E*1).totient : ℝ) /
        ((E*1:ℕ):ℝ) / 8 ≤ s.selbergBoundingSum := by
    change (∏ p ∈ P.primeFactors, (1-s.nu p)⁻¹) / 2 ≤ s.selbergBoundingSum at hprod
    refine le_trans ?_ hprod
    have hh :
        (∏ p ∈ P.primeFactors, (1-s.nu p)⁻¹) =
        ∏ p ∈ oddPrimesLE V, (1-(K p : ℝ)/p)⁻¹ := by
      have he : P.primeFactors = oddPrimesLE V := oddPrimorial_factors V
      rw [← he]
      apply Finset.prod_congr rfl
      intro p hp
      change (1-residueDensity K p)⁻¹ = _
      rw [residueDensity_prime (Nat.prime_of_mem_primeFactors hp)]
    rw [hh]
    linarith only [hprod0]
  have htote : 0 < (E.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hE)
  have hlog : 0 < Real.log (V:ℝ) := Real.log_pos (by exact_mod_cast hV)
  have ht : 0 < (Real.log (V:ℝ))^2 * ((E*1).totient:ℝ) / ((E*1:ℕ):ℝ) / 8 := by
    simp only [mul_one]
    positivity
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      8 * N * (E : ℝ) / E.totient /
        (Real.log (V : ℝ))^2 := by
    calc
      _ ≤ s.totalMass /
          ((Real.log (V:ℝ))^2 * ((E*1).totient:ℝ) / ((E*1:ℕ):ℝ) / 8) :=
        div_le_div_of_nonneg_left (by change (0:ℝ) ≤ N; positivity) ht hprod'
      _ = _ := by
        change (N:ℝ) / _ = _
        simp only [mul_one]
        field_simp [hlog.ne',htote.ne',show (E:ℝ) ≠ 0 by exact_mod_cast hE]
  have herror :
      (∑ d ∈ P.divisors, if (d:ℝ) ≤ Z then (3:ℝ)^ω d * |s.rem d| else 0) ≤ (V:ℝ)^640 := by
    rw [← Finset.sum_filter]
    let D := P.divisors.filter (fun d : ℕ => (d:ℝ) ≤ Z)
    have hrem (d : ℕ) (hd : d ∈ D) : |s.rem d| ≤ Z := by
      obtain ⟨hdiv,hle⟩ := Finset.mem_filter.mp hd
      have hdP := Nat.dvd_of_mem_divisors hdiv
      have hdsq := hP.squarefree_of_dvd hdP
      let R := residues F d
      have hR : R ⊆ range d := Finset.filter_subset _ _
      have hclasses (n : ℕ) : d ∣ F n ↔ n%d ∈ R := by
        have hdpos : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
        change d ∣ F n ↔ n%d ∈ (range d).filter (fun x => d ∣ F x)
        simp only [Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ hdpos,true_and]
        exact linearPair_periodic a b 1 1 d n (n%d) (by simp [Nat.ModEq])
      have hRcard : R.card = ∏ p ∈ d.primeFactors, K p := by
        rw [residues_card_crt F (linearPair_periodic a b 1 1) hdsq]
        exact Finset.prod_congr rfl fun p hp =>
          hroots p (Nat.prime_of_mem_primeFactors hp)
      exact (intervalSieve_abs_rem_le F K N P Z hP hZ hK hdP R hR hclasses hRcard).trans
        ((by exact_mod_cast (Finset.card_le_card hR).trans_eq (Finset.card_range d) :
          (R.card : ℝ) ≤ d).trans hle)
    calc
      _ ≤ ∑ d ∈ D, (3:ℝ)^ω d * Z := by
        apply Finset.sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left (hrem d hd) (by positivity)
      _ ≤ Z * (Z * (1+Real.log Z)^3) := by
        rw [← Finset.sum_mul,mul_comm Z]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [D]
        rw [Finset.sum_filter]
        exact Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (h := 3) Z hZ hP
      _ ≤ Z * (Z * Z^3) := by
        have h1 : 0 ≤ 1+Real.log Z := by linarith [Real.log_nonneg hZ]
        have h2 : 1+Real.log Z ≤ Z := by linarith [Real.log_le_sub_one_of_pos (show 0 < Z by positivity)]
        gcongr
      _ = _ := by dsimp [Z]; ring
  rw [intervalSieve_siftedSum F K N P Z hP hZ hK] at hbound
  exact hbound.trans (add_le_add hmain herror)

end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs
open Finset Real Nat
lemma telescoping_odd_prime_prod {m : ℕ} (hm : 1 ≤ m) :
    ∏ p ∈ m.primeFactors.filter (2 < ·), (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.sqrt (2 * (Nat.log 2 m : ℝ) + 3) := by
  let S := m.primeFactors.filter (2 < ·)
  let r := S.card
  -- Sort S into strictly increasing order: S.orderEmbOfFin rfl
  let f : Fin r ↪o ℕ := S.orderEmbOfFin rfl
  have hf_ge : ∀ i : Fin r, 2 * i.val + 3 ≤ f i := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      have hmem : f ⟨0, hi⟩ ∈ S := S.orderEmbOfFin_mem rfl ⟨0, hi⟩
      have hgt2 : 2 < f ⟨0, hi⟩ := (mem_filter.mp hmem).2
      dsimp only; omega
    | succ j ih =>
      have hj : j < r := Nat.lt_of_succ_lt hi
      have hprev := ih hj
      have hlt : f ⟨j, hj⟩ < f ⟨j + 1, hi⟩ := f.strictMono (by exact Nat.lt_succ_self j)
      -- Both are odd primes, so their difference is at least 2!
      have hp1 : (f ⟨j, hj⟩).Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨j, hj⟩)).1
      have hp2 : (f ⟨j + 1, hi⟩).Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨j + 1, hi⟩)).1
      have hgt1 : 2 < f ⟨j, hj⟩ := (mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨j, hj⟩)).2
      have hgt2 : 2 < f ⟨j + 1, hi⟩ := (mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨j + 1, hi⟩)).2
      have hodd1 := hp1.odd_of_ne_two (by omega)
      have hodd2 := hp2.odd_of_ne_two (by omega)
      rcases hodd1 with ⟨a, ha⟩; rcases hodd2 with ⟨b, hb⟩
      dsimp only at hprev ⊢; omega
  have hprod_eq : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) = ∏ i : Fin r, (f i : ℝ) / ((f i : ℝ) - 1) := by
    symm
    refine Finset.prod_bij (fun i _ => f i) (fun i _ => S.orderEmbOfFin_mem rfl i)
      (fun _ _ _ _ h => f.injective h) ?_ (fun _ _ => rfl)
    intro p hp
    have hmem : p ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hp
    obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, mem_univ i, rfl⟩
  have hsq_le : (∏ i : Fin r, (f i : ℝ) / ((f i : ℝ) - 1)) ^ 2 ≤ 2 * (r : ℝ) + 1 := by
    rw [← Finset.prod_pow]
    have hstep : ∀ i : Fin r, ((f i : ℝ) / ((f i : ℝ) - 1)) ^ 2 ≤
        (2 * (i.val : ℝ) + 3) / (2 * (i.val : ℝ) + 1) := by
      intro i
      have hge : (2 * (i.val : ℝ) + 3) ≤ (f i : ℝ) := by exact_mod_cast hf_ge i
      have h1 : (f i : ℝ) / ((f i : ℝ) - 1) ≤ (2 * (i.val : ℝ) + 3) / (2 * (i.val : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
      have h2 : ((2 * (i.val : ℝ) + 3) / (2 * (i.val : ℝ) + 2)) ^ 2 ≤
          (2 * (i.val : ℝ) + 3) / (2 * (i.val : ℝ) + 1) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hnn : 0 ≤ (f i : ℝ) / ((f i : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
      exact (pow_le_pow_left₀ hnn h1 2).trans h2
    have htel : ∀ n : ℕ, ∏ j ∈ range n, ((2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 1)) = 2 * (n : ℝ) + 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ih]
        push_cast
        have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]; ring
    calc ∏ i : Fin r, ((f i : ℝ) / ((f i : ℝ) - 1)) ^ 2
        ≤ ∏ i : Fin r, (2 * (i.val : ℝ) + 3) / (2 * (i.val : ℝ) + 1) :=
          prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => hstep i)
      _ = ∏ j ∈ range r, (2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 1) :=
          Fin.prod_univ_eq_prod_range (fun j => (2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 1)) r
      _ = 2 * (r : ℝ) + 1 := htel r
  have hr_le : r ≤ Nat.log 2 m := by
    have h2r : 2 ^ r ≤ m := by
      calc 2 ^ r = ∏ _p ∈ S, 2 := by simp [r]
        _ ≤ ∏ p ∈ S, p := prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
        _ ≤ ∏ p ∈ m.primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ =>
              (Nat.prime_of_mem_primeFactors hp).one_le
        _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    exact Nat.le_log_of_pow_le (by norm_num) h2r
  rw [hprod_eq, Real.le_sqrt (prod_nonneg fun i _ => by
    have h3 : 3 ≤ f i := by have := hf_ge i; omega
    have h3R : (3 : ℝ) ≤ f i := by exact_mod_cast h3
    exact div_nonneg (by linarith) (by linarith)) (by positivity)]
  have hrR : (r : ℝ) ≤ (Nat.log 2 m : ℝ) := by exact_mod_cast hr_le
  linarith
end OMA.TotientPrimePairs
end

section
namespace OMA.TotientPrimePairs
open Finset

def exceptional (a b : ℕ) := a*b*Nat.dist a b

private def rootSet (p a : ℕ) := (range p).filter (fun t => p ∣ a*t+1)

private lemma rootSet_empty {p a : ℕ} (hp : p.Prime) (ha : p ∣ a) : rootSet p a = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro t _ h
  exact hp.not_dvd_one (by simpa using Nat.dvd_sub h (dvd_mul_of_dvd_left ha t))

private lemma rootSet_single {p a : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) :
    ∃ r : ℕ, rootSet p a = {r} := by
  obtain ⟨r,hr,h⟩ := linear_root_nat hp ha (c := 1)
  refine ⟨r, ?_⟩
  ext t
  simp only [rootSet,mem_filter,mem_range,mem_singleton]
  exact ⟨fun ⟨ht,h'⟩ => (h t ht).mp h', fun e => e ▸ ⟨hr,(h r hr).mpr rfl⟩⟩

private lemma roots_dist {p a b : ℕ} : p ∣ Nat.dist a b ↔ (a : ZMod p) = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total a b with h | h
  · rw [Nat.dist, Nat.sub_eq_zero_of_le h, zero_add, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist, Nat.sub_eq_zero_of_le h, add_zero, ← Nat.modEq_iff_dvd' h]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem roots_count {p a b : ℕ} (hp : p.Prime) (hc : a.Coprime b) :
    (residues (linearPair a b 1 1) p).card = pairRootCount (exceptional a b) 1 p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have union_eq : residues (linearPair a b 1 1) p = rootSet p a ∪ rootSet p b := by
    ext t
    simp [residues, rootSet, linearPair, hp.dvd_mul, and_or_left]
  rw [union_eq]
  simp only [pairRootCount,exceptional,mul_one,hp.dvd_mul]
  by_cases ha : p ∣ a
  · have hb : ¬p ∣ b := fun hb => hp.not_dvd_one (hc ▸ Nat.dvd_gcd ha hb)
    obtain ⟨s,hs⟩ := rootSet_single hp hb
    simp [rootSet_empty hp ha,hs,ha]
  by_cases hb : p ∣ b
  · obtain ⟨s,hs⟩ := rootSet_single hp ha
    simp [rootSet_empty hp hb,hs,hb]
  obtain ⟨r,hr⟩ := rootSet_single hp ha
  obtain ⟨s,hs⟩ := rootSet_single hp hb
  have rmem : r ∈ rootSet p a := by simp [hr]
  have qmem : s ∈ rootSet p b := by simp [hs]
  have ar := (ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp rmem).2
  have bs := (ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp qmem).2
  push_cast at ar bs
  rw [hr,hs]
  by_cases hd : p ∣ Nat.dist a b
  · have hab := roots_dist.mp hd
    have eq : (r : ZMod p) = s := by
      apply mul_left_cancel₀ (fun h => hb ((ZMod.natCast_eq_zero_iff _ p).mp h))
      rw [hab] at ar
      linear_combination ar-bs
    have ers : r = s := by
      have e := congrArg ZMod.val eq
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp rmem).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp qmem).1)] using e
    simp [ers,hd]
  · have ne : r ≠ s := by
      intro ers
      subst s
      apply hd
      apply roots_dist.mpr
      linear_combination (a : ZMod p)*bs - (b : ZMod p)*ar
    simp [ha,hb,hd,ne]

theorem exceptional_ratio {n : ℕ} (hn : 0 < n) :
    (n:ℝ) / n.totient ≤ 2 * Real.sqrt (2 * (Nat.log 2 n : ℝ) + 3) := by
  let f := fun p : ℕ => (p:ℝ) / ((p:ℝ)-1)
  have heq : (n:ℝ) / n.totient = ∏ p ∈ n.primeFactors, f p := by
    rw [totient_cast_euler, div_mul_eq_div_div, div_self (by positivity), one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    dsimp [f,primeEulerFactor]
    field_simp
  rw [heq]
  have split : n.primeFactors = n.primeFactors.filter (2 < ·) ∪ n.primeFactors.filter (· = 2) := by
    ext p
    by_cases h : p ∈ n.primeFactors
    · have hp := (Nat.prime_of_mem_primeFactors h).two_le
      simp [h]; omega
    · simp [h]
  have dj : Disjoint (n.primeFactors.filter (2 < ·)) (n.primeFactors.filter (· = 2)) := by
    apply disjoint_left.mpr
    intro p h k
    have := (mem_filter.mp h).2
    have := (mem_filter.mp k).2
    omega
  nth_rw 1 [split]
  rw [prod_union dj,mul_comm]
  apply mul_le_mul _ (telescoping_odd_prime_prod hn) _ (by norm_num)
  · by_cases h : 2 ∈ n.primeFactors <;> simp [h,f,Finset.filter_eq']
    norm_num
  · apply prod_nonneg
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by positivity) (by linarith)
end OMA.TotientPrimePairs
end

section
namespace OMA.TotientPrimePairs
open Finset OMA.S_oeis_a301587

private noncomputable def weight (d : ℕ) := (d:ℝ)⁻¹

private def factors (D : ℕ) : Finset ℕ :=
  insert 1 (((Nat.primesLE (D+1)) ×ˢ range (D+1)).image
    (fun t : ℕ × ℕ => t.1^t.2 * (t.1-1)))

private def products (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k+1 => (A ×ˢ products A k).image (fun t => t.1*t.2)

private lemma prod_mem_products {A s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ s, f p ∈ A) :
    ∏ p ∈ s, f p ∈ products A s.card := by
  induction s using Finset.induction_on with
  | empty => simp [products]
  | @insert p s hp ih =>
    rw [card_insert_of_notMem hp,prod_insert hp,products]
    apply mem_image.mpr
    exact ⟨(f p, ∏ i ∈ s, f i), mem_product.mpr ⟨hf _ (mem_insert_self ..),
      ih (fun i hi => hf i (mem_insert_of_mem hi))⟩,rfl⟩

private lemma products_mono {A : Finset ℕ} (hA : 1 ∈ A) : Monotone (products A) := by
  apply monotone_nat_of_le_succ
  intro k x hx
  exact mem_image.mpr ⟨(1,x),mem_product.mpr ⟨hA,hx⟩,one_mul x⟩

private lemma totient_in_products {d D k : ℕ} (hd : IsTotient d) (hle : d ≤ D)
    (hval : ¬ 2^k ∣ d) : d ∈ products (factors D) k := by
  obtain ⟨x,hx,rfl⟩ := hd
  let s := x.primeFactors
  let f := fun q => q ^ (x.factorization q - 1) * (q - 1)
  have he : x.totient = ∏ q ∈ s, f q := Nat.totient_eq_prod_factorization hx.ne'
  have hf (q : ℕ) (hq : q ∈ s) : f q ∈ factors D := by
    have pr := Nat.prime_of_mem_primeFactors hq
    have hpow : 0 < q ^ (x.factorization q - 1) := pow_pos pr.pos _
    have hq1 := pr.one_lt
    have hfd : f q ≤ x.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hx)
      (he ▸ Finset.dvd_prod_of_mem f hq)
    have hbound : q ^ (x.factorization q - 1) * (q-1) ≤ D := hfd.trans hle
    have heval : x.factorization q - 1 < 2^(x.factorization q - 1) := Nat.lt_two_pow_self
    have hp2 := Nat.pow_le_pow_left pr.two_le (x.factorization q - 1)
    have hqD : q ≤ D+1 := by nlinarith [Nat.sub_add_cancel pr.one_le]
    have heD : x.factorization q - 1 ≤ D := by nlinarith [Nat.sub_add_cancel pr.one_le]
    exact mem_insert_of_mem (mem_image.mpr ⟨(q,x.factorization q - 1),
      mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hqD,pr⟩,mem_range.mpr (by omega)⟩,rfl⟩)
  have h₂ : ∀ q ∈ s.erase 2, 2 ∣ f q := by
    intro q hq
    have hmem := mem_erase.mp hq
    obtain ⟨t,ht⟩ := (Nat.prime_of_mem_primeFactors hmem.2).odd_of_ne_two hmem.1
    exact dvd_mul_of_dvd_right (show 2 ∣ q-1 from ⟨t,by omega⟩) _
  have hpow : 2 ^ (s.erase 2).card ∣ x.totient := by
    rw [he,← prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ h₂).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset 2 s))
  have herase : (s.erase 2).card < k := by
    by_contra! h
    exact hval ((pow_dvd_pow 2 h).trans hpow)
  have hc : s.card ≤ k := by
    by_cases h : 2 ∈ s
    · have := card_erase_add_one h; omega
    · simpa [erase_eq_of_notMem h] using herase.le
  exact he ▸ products_mono (mem_insert_self .. : 1 ∈ factors D) hc (prod_mem_products hf)

private lemma sum_factors {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ factors D, weight d) ≤ 1 + 2*(Real.log (1+Real.log (D+1:ℕ))+6) := by
  let P := Nat.primesLE (D+1)
  let T := P ×ˢ range (D+1)
  let f := fun t : ℕ × ℕ => t.1^t.2*(t.1-1)
  have hins : (∑ d ∈ factors D, weight d) ≤ 1 + ∑ d ∈ T.image f, weight d := by
    change (∑ d ∈ insert 1 (T.image f), _) ≤ _
    by_cases h : 1 ∈ T.image f
    · rw [insert_eq_of_mem h]; linarith
    · rw [sum_insert h]; simp [weight]
  refine hins.trans (add_le_add le_rfl ?_)
  refine (Finset.sum_image_le_of_nonneg (s := T) (g := f) (f := weight) (fun _ _ => by unfold weight; positivity)).trans ?_
  rw [Finset.sum_product]
  calc
    _ ≤ ∑ p ∈ P, 2 * singlePrimeWeight p := by
      apply sum_le_sum
      intro p hp
      have pr := (Nat.mem_primesLE.mp hp).2
      have hpinv : (p:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr; exact_mod_cast pr.two_le
      calc
        _ ≤ ∑ e ∈ range (D+1), (1/(2:ℝ))^e * singlePrimeWeight p := by
          apply sum_le_sum
          intro e _
          simp only [f, weight, Nat.cast_mul,Nat.cast_pow,mul_inv,← inv_pow,singlePrimeWeight]
          gcongr
        _ = (∑ e ∈ range (D+1), (1/(2:ℝ))^e) * singlePrimeWeight p := (sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (singlePrimeWeight_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact sum_singlePrimeWeight_le (by omega)

private lemma sum_products (A : Finset ℕ) (k : ℕ) :
    (∑ d ∈ products A k, weight d) ≤ (∑ d ∈ A, weight d)^k := by
  induction k with
  | zero => simp [products,weight]
  | succ k ih =>
    unfold products
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => by unfold weight; positivity)).trans ?_
    rw [Finset.sum_product, pow_succ']
    simp only [weight, Nat.cast_mul, mul_inv]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left ih
    exact sum_nonneg fun _ _ => by positivity

theorem mass_bound {C : Finset ℕ} {D k : ℕ} (hD : 1 ≤ D)
    (h : ∀ d ∈ C, IsTotient d ∧ d ≤ D ∧ ¬2^k ∣ d) :
    (∑ d ∈ C, (d:ℝ)⁻¹) ≤ (1+2*(Real.log (1+Real.log (D+1:ℕ))+6))^k := by
  have sub : C ⊆ products (factors D) k := fun d hd =>
    totient_in_products (h d hd).1 (h d hd).2.1 (h d hd).2.2
  exact (sum_le_sum_of_subset_of_nonneg (f := weight) sub (fun _ _ _ => by unfold weight; positivity)).trans
    ((sum_products _ _).trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by unfold weight; positivity)) (sum_factors hD) _))
end OMA.TotientPrimePairs
end

section
namespace OMA.TotientPrimePairs
open Finset OMA.S_oeis_a301587
open scoped Classical

noncomputable def primeFiber (m X d : ℕ) :=
  ((Ioc X (2*X)).filter (fun p => p.Prime ∧ p%4=3)).filter
    (fun p => ∃ q : ℕ, q.Prime ∧ m*(p-1)=d*(q-1))

theorem fiber_bound {m X Y V d : ℕ} (hm : 0 < m) (hY : 0 < Y) (hXV : V ≤ X)
    (hV : 2 ≤ V) (hcut : 2*V ≤ Y) (hd : 0 < d) (hneq : d ≠ m) (hD : d ≤ 2*m*X/Y) :
    ((primeFiber m X d).card:ℝ) ≤
      (64 * (m:ℝ) * X * Real.sqrt (2*(Nat.log 2 ((2*m*X)^3):ℝ)+3) / Real.log V ^ 2) *
        (d:ℝ)⁻¹ + (V:ℝ)^640 := by
  let g := d.gcd m
  let a := d/g
  let b := m/g
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hga : g*a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hgb : g*b = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left ..)) hgp
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right ..)) hgp
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hgp
  have hne : a ≠ b := by intro h; rw [h] at hga; omega
  have hE : 0 < exceptional a b := Nat.mul_pos (Nat.mul_pos ha hb) (Nat.dist_pos_of_ne hne)
  let N := 2*X/a+1
  let f := fun p : ℕ => (p-1)/a
  let S := primeFiber m X d
  have param {p : ℕ} (hp : p ∈ S) :
      p = a*f p+1 ∧ f p ∈ (range N).filter (fun t => (oddPrimorial V).Coprime (linearPair a b 1 1 t)) := by
    obtain ⟨hpi,q,hq,he⟩ := mem_filter.mp hp
    obtain ⟨hI,hpp,_⟩ := mem_filter.mp hpi
    obtain ⟨hxl,hxu⟩ := mem_Ioc.mp hI
    have ee : b*(p-1)=a*(q-1) := by
      apply Nat.eq_of_mul_eq_mul_left hgp
      simpa only [← mul_assoc,hga,hgb] using he
    have hpa : a ∣ p-1 := hab.dvd_of_dvd_mul_left ⟨q-1,ee⟩
    have haf : a*f p = p-1 := Nat.mul_div_cancel' hpa
    have hbf : b*f p = q-1 := by
      apply Nat.eq_of_mul_eq_mul_left ha
      calc
        a*(b*f p) = b*(a*f p) := by ring
        _ = _ := by rw [haf,ee]
    have pform : p = a*f p+1 := by omega
    have qform : q = b*f p+1 := by have := hq.two_le; omega
    have hqV : V < q := by
      by_contra! h
      have hdy := (Nat.le_div_iff_mul_le hY).mp hD
      have hsmall : 2*(q-1) < Y := by have := hq.two_le; omega
      have hin := Nat.mul_lt_mul_of_pos_left hsmall hd
      have hout : 2*m*X ≤ 2*(m*(p-1)) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      nlinarith only [hin,hdy,hout,he]
    refine ⟨pform,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (by omega : p-1 ≤ 2*X))),?_⟩⟩
    by_contra hbad
    obtain ⟨r,hr,hrP,hrF⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hrmem := Nat.mem_primeFactors.mpr ⟨hr,hrP,(oddPrimorial_sqfree V).ne_zero⟩
    rw [oddPrimorial_factors] at hrmem
    have hrV := (Nat.mem_primesLE.mp (mem_of_mem_erase hrmem)).1
    change r ∣ (a*f p+1)*(b*f p+1) at hrF
    rw [← pform,← qform] at hrF
    rcases hr.dvd_mul.mp hrF with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hr hpp).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp h; omega
  have hinj : Set.InjOn f (↑S) := by
    intro p hp p' hp' eq
    calc
      p = a*f p+1 := (param hp).1
      _ = a*f p'+1 := by rw [eq]
      _ = p' := (param hp').1.symm
  have hcard := card_le_card (show S.image f ⊆ _ from
    fun t ht => by obtain ⟨p,hp,rfl⟩ := mem_image.mp ht; exact (param hp).2)
  rw [card_image_of_injOn hinj] at hcard
  have hs := linearPair_sieve_bound (a := a) (b := b) (N := N) hV hE.ne' (fun _ hp => roots_count hp hab)
  have h₁ : ((primeFiber m X d).card : ℝ) ≤ _ := (Nat.cast_le.mpr hcard).trans hs
  refine h₁.trans (add_le_add ?_ le_rfl)
  have x1 : 1 ≤ X := by omega
  have hdmax : d ≤ 2*m*X := hD.trans (Nat.div_le_self ..)
  have mmax : m ≤ 2*m*X := by nlinarith
  have amax : a ≤ 2*m*X := (Nat.div_le_self ..).trans hdmax
  have bmax : b ≤ 2*m*X := (Nat.div_le_self ..).trans mmax
  have dmax : Nat.dist a b ≤ 2*m*X := by unfold Nat.dist; omega
  have emax : exceptional a b ≤ (2*m*X)^3 := by
    change a*b*Nat.dist a b ≤ _
    simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul amax bmax) dmax
  have ratio := exceptional_ratio hE
  have ratio' : (exceptional a b:ℝ) / (exceptional a b).totient ≤
      2*Real.sqrt (2*(Nat.log 2 ((2*m*X)^3):ℝ)+3) := by
    refine ratio.trans ?_
    gcongr
  have hg_le : g ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_right ..)
  have hn : N*d ≤ 4*m*X := by
    calc
      N*d = ((2*X/a)*a)*g+d := by dsimp only [N]; rw [← hga]; ring
      _ ≤ (2*X)*m+d := Nat.add_le_add_right (Nat.mul_le_mul (Nat.div_mul_le_self ..) hg_le) _
      _ ≤ _ := by nlinarith
  have hn' : (N:ℝ)*(d:ℝ) ≤ 4*m*X := by exact_mod_cast hn
  have hvlog := Real.log_pos (show (1:ℝ)<V by exact_mod_cast hV)
  have hdR : (0:ℝ)<d := by positivity
  calc
    _ = (8*((N:ℝ)*d)*((exceptional a b:ℝ)/(exceptional a b).totient) /
        Real.log V ^ 2) * (d:ℝ)⁻¹ := by field_simp
    _ ≤ (8*(4*(m:ℝ)*X)*(2*Real.sqrt (2*(Nat.log 2 ((2*m*X)^3):ℝ)+3)) /
        Real.log V ^ 2) * (d:ℝ)⁻¹ := by gcongr
    _ = _ := by ring
end OMA.TotientPrimePairs
end

section
namespace OMA.TotientPrimePairs
open Finset Real Filter
open scoped Topology

private theorem floor_ge_sqrt {z : ℝ} (hz : 4 ≤ z) : Real.sqrt z ≤ (⌊z⌋₊ : ℝ) := by
  have hz0 : 0 ≤ z := by linarith
  have hs : 2 ≤ Real.sqrt z := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have ht : Real.sqrt z ≤ z-1 := by nlinarith [Real.sq_sqrt hz0]
  linarith [Nat.lt_floor_add_one z]

theorem choose_cut {Y : ℕ} (hY : 4 ≤ Y) (hL : 5120 ≤ Real.log Y) :
    ∃ V : ℕ, 2 ≤ V ∧ 2*V ≤ Y ∧ Real.log Y / 2560 ≤ Real.log V ∧ (V:ℝ)^640 ≤ Real.sqrt Y := by
  let z := Real.log Y / 1280
  let V := ⌊Real.exp z⌋₊
  have hz : 4 ≤ z := by dsimp [z]; linarith
  have hex : 4 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have hf := floor_ge_sqrt hex
  have hV : 2 ≤ V := Nat.le_floor (by norm_num; linarith)
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr (Real.exp_pos _)) hf
  rw [Real.log_sqrt (Real.exp_pos _).le,Real.log_exp] at hlog
  have hcast : (0:ℝ) < Y := by positivity
  have hsqrt : (V:ℝ)^640 ≤ Real.sqrt Y := by
    calc
      _ ≤ (Real.exp z)^640 := pow_le_pow_left₀ (Nat.cast_nonneg V) (Nat.floor_le (Real.exp_pos z).le) _
      _ = Real.exp (Real.log Y / 2) := by rw [← Real.exp_nat_mul]; congr 1; dsimp [z]; ring
      _ = _ := by rw [← Real.log_sqrt hcast.le,Real.exp_log (Real.sqrt_pos.mpr hcast)]
  refine ⟨V,hV,?_,?_,hsqrt⟩
  · have v1 : (1:ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    have vsmall := (le_self_pow₀ v1 (by decide : 640 ≠ 0)).trans hsqrt
    have sy : 2 ≤ Real.sqrt Y := (Real.le_sqrt (by norm_num) hcast.le).mpr (by norm_num; exact_mod_cast hY)
    have cc : (2:ℝ)*V ≤ Y := by nlinarith [Real.sq_sqrt hcast.le]
    exact_mod_cast cc
  · change _ ≤ Real.log (⌊Real.exp z⌋₊ : ℝ)
    dsimp [z] at hlog
    linarith

theorem coefficient_estimates (m Y : ℕ) (hm : 0 < m) (hy : 2*m+2 ≤ Y)
    (hL : (m:ℝ)+6 ≤ Real.log Y) (hLL : 13 ≤ Real.log (Real.log Y)) :
    let X := Y^(m+3)
    let L := Real.log Y
    Real.sqrt (2*(Nat.log 2 ((2*m*X)^3):ℝ)+3) ≤ Real.sqrt (12*(m+4:ℝ)+3)*Real.sqrt L ∧
    1+2*(Real.log (1+Real.log ((2*m*X/Y+1:ℕ):ℝ))+6) ≤ 5*Real.log L := by
  intro X L
  have hy1 : 2 ≤ Y := by omega
  have hxpos : 0 < X := pow_pos (by omega) _
  have upper : 2*m*X ≤ Y^(m+4) := by
    rw [pow_succ, mul_comm (Y^(m+3))]
    exact Nat.mul_le_mul_right X (by omega)
  have wpos : 0 < 2*m*X := by positivity
  have powup : (2*m*X)^3 ≤ Y^((m+4)*3) := (Nat.pow_le_pow_left upper 3).trans_eq (pow_mul ..).symm
  have ep : 0 < (2*m*X)^3 := by positivity
  have log2bound := (Nat.pow_log_le_self 2 ep.ne')
  have log2R := Real.log_le_log (show (0:ℝ) < (2:ℝ)^Nat.log 2 ((2*m*X)^3) by positivity)
    (show (2:ℝ)^Nat.log 2 ((2*m*X)^3) ≤ (Y:ℝ)^((m+4)*3) by exact_mod_cast log2bound.trans powup)
  rw [Real.log_pow,Real.log_pow] at log2R
  have Lo : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) m]
  constructor
  · rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hh : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Nat.log 2 ((2*m*X)^3)))
    push_cast at log2R
    change _ ≤ (12*((m:ℝ)+4)+3)*Real.log Y
    dsimp only [L] at Lo
    nlinarith only [log2R, h, Lo]
  · have wp : 2*m*X/Y+1 ≤ Y^(m+5) := by
      rw [pow_succ]
      have ht := Nat.div_le_self (2*m*X) Y
      have : 0 < Y^(m+4) := pow_pos (by omega) _
      nlinarith
    have hw := Real.log_le_log (show (0:ℝ)<((2*m*X/Y+1:ℕ):ℝ) by positivity)
      (show ((2*m*X/Y+1:ℕ):ℝ) ≤ (Y:ℝ)^(m+5) by exact_mod_cast wp)
    rw [Real.log_pow] at hw
    rw [show ((m+5:ℕ):ℝ) = (m:ℝ)+5 by push_cast; rfl] at hw
    have hll : 1+Real.log ((2*m*X/Y+1:ℕ):ℝ) ≤ L^2 := by
      have h' : ((m:ℝ)+5)+1 ≤ L := by dsimp [L]; linarith
      have hb := mul_le_mul_of_nonneg_right h' (by linarith : 0≤L)
      change _ ≤ _ * L at hw
      nlinarith only [hw,Lo,hb]
    have hlog := Real.log_le_log (show 0 < 1+Real.log ((2*m*X/Y+1:ℕ):ℝ) by
      have hh : (1:ℝ) ≤ ((2*m*X/Y+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 _
      linarith [Real.log_nonneg hh]) hll
    rw [Real.log_pow] at hlog
    change 13 ≤ Real.log L at hLL
    linarith

theorem errors_small (m : ℕ) (A B : ℝ) :
    Tendsto (fun Y : ℕ => A * (Real.log (Real.log Y)^(m+2)/Real.sqrt (Real.log Y)) +
      B*(Real.log Y / Real.sqrt Y)) atTop (𝓝 0) := by
  have natTop : Tendsto (fun Y : ℕ => (Y:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := (isLittleO_log_rpow_rpow_atTop (m+2:ℕ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have h₂ := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have h := ((h₁.comp (Real.tendsto_log_atTop.comp natTop)).const_mul A).add ((h₂.comp natTop).const_mul B)
  simpa only [Function.comp_def, Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_zero, add_zero,Pi.div_apply] using h
end OMA.TotientPrimePairs
end

section
open Finset Filter OMA.S_oeis_a301587 OMA.TotientPrimePairs
open scoped Classical Topology

theorem OMA.solution : OMA.R_oeis_a301587_R1.H2 := by
  intro m hm ε hε
  let k := m+2
  let K : ℝ := (m:ℝ)+3
  let H : ℝ := Real.sqrt (12*((m:ℝ)+4)+3)
  let A := 64*(m:ℝ)*H*2560^2*5^k*K
  let B := 2*(m:ℝ)*K
  have natTop : Tendsto (fun Y : ℕ => (Y:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logTop := Real.tendsto_log_atTop.comp natTop
  have loglogTop := Real.tendsto_log_atTop.comp logTop
  apply eventually_atTop.mp
  filter_upwards [(errors_small m A B).eventually_lt_const hε, eventually_ge_atTop (2*m+2),
    logTop.eventually_ge_atTop 5120,logTop.eventually_ge_atTop ((m:ℝ)+6),
    loglogTop.eventually_ge_atTop 13] with Y herr hy hL hLm hLL
  let X := Y^(m+3)
  let D := 2*m*X/Y
  let L := Real.log Y
  let C := (Icc 1 D).filter (fun d => d ≠ m ∧ IsTotient d ∧ ¬ 2^k ∣ d)
  change ((∑ d ∈ C, (primeFiber m X d).card : ℕ):ℝ) ≤ ε*X/Real.log X
  change 5120 ≤ L at hL
  change (m:ℝ)+6 ≤ L at hLm
  change 13 ≤ Real.log L at hLL
  change A*(Real.log L^k / Real.sqrt L)+B*(L/Real.sqrt Y) < ε at herr
  have hy4 : 4 ≤ Y := by omega
  have hY : 0 < Y := by omega
  have hyr : 0 < (Y:ℝ) := by positivity
  have hYX : Y ≤ X := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (n:=Y) hY (show 1 ≤ m+3 by omega))
  have hX : 0 < (X:ℝ) := by exact_mod_cast hY.trans_le hYX
  have hK : 0 < K := by dsimp [K]; positivity
  have hLp : 0 < L := by linarith
  have hlogX : Real.log X = K*L := by simp [X,K,L,Real.log_pow]
  obtain ⟨V,hV,hcut,hlogV,hpowV⟩ := choose_cut hy4 hL
  have hVpos : 0 < Real.log V := Real.log_pos (by exact_mod_cast hV)
  have Vle : V ≤ X := by omega
  have hD : 1 ≤ D := by
    apply (Nat.le_div_iff_mul_le hY).mpr
    have : 1 ≤ 2*m := by omega
    nlinarith
  have hmass := mass_bound (C := C) (k := k) hD (by
    intro d hd
    obtain ⟨hI,_,ht,hv⟩ := mem_filter.mp hd
    exact ⟨ht,(mem_Icc.mp hI).2,hv⟩)
  obtain ⟨hsqrt, hlogD⟩ := coefficient_estimates m Y hm hy hLm hLL
  let R : ℝ := Real.sqrt (2*(Nat.log 2 ((2*m*X)^3):ℝ)+3)
  change R ≤ H*Real.sqrt L at hsqrt
  change 1+2*(Real.log (1+Real.log ((D+1:ℕ):ℝ))+6) ≤ 5*Real.log L at hlogD
  have hdlog : 0 ≤ Real.log (1+Real.log ((D+1:ℕ):ℝ)) := by
    apply Real.log_nonneg
    have uu : 1 ≤ ((D+1:ℕ):ℝ) := by exact_mod_cast (show 1≤D+1 by omega)
    linarith [Real.log_nonneg uu]
  have hinv : (∑ d ∈ C, (d:ℝ)⁻¹) ≤ (5*Real.log L)^k :=
    hmass.trans (pow_le_pow_left₀ (by linarith) hlogD _)
  have hcD : (C.card:ℝ) ≤ (2*m*X:ℝ)/Y := by
    have hh : C.card ≤ D := (card_le_card (filter_subset ..)).trans_eq (by simp)
    calc
      _ ≤ (D:ℝ) := by exact_mod_cast hh
      _ ≤ _ := by dsimp only [D]; exact_mod_cast Nat.cast_div_le (α := ℝ) (m:=2*m*X) (n:=Y)
  let U := 64*(m:ℝ)*X*R/(Real.log V)^2
  have u0 : 0 ≤ U := by dsimp [U,R]; positivity
  have hU : U ≤ 64*(m:ℝ)*X*(H*Real.sqrt L)/(L/2560)^2 := by
    change 64*(m:ℝ)*X*R/(Real.log V)^2 ≤ _
    apply div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
  have hcalc :
      ((∑ d ∈ C, (primeFiber m X d).card : ℕ):ℝ) ≤
      (64*(m:ℝ)*X*(H*Real.sqrt L)/(L/2560)^2)*(5*Real.log L)^k +
        (2*m*X:ℝ)/Y*Real.sqrt Y := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ d ∈ C, (U*(d:ℝ)⁻¹+(V:ℝ)^640) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hi,hn,_,_⟩ := mem_filter.mp hd
        exact fiber_bound hm hY Vle hV hcut (mem_Icc.mp hi).1 hn (mem_Icc.mp hi).2
      _ = U*(∑ d ∈ C, (d:ℝ)⁻¹)+C.card*(V:ℝ)^640 := by
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul hU hinv (sum_nonneg fun _ _ => by positivity) (by dsimp [H]; positivity))
        (mul_le_mul hcD hpowV (by positivity) (by positivity))
  refine hcalc.trans ?_
  rw [hlogX]
  apply (le_div_iff₀ (mul_pos hK hLp)).mpr
  have ls : 0 < Real.sqrt L := Real.sqrt_pos.2 hLp
  have ys : 0 < Real.sqrt Y := Real.sqrt_pos.2 hyr
  have key :
      ((64*(m:ℝ)*X*(H*Real.sqrt L)/(L/2560)^2)*(5*Real.log L)^k +
        (2*m*X:ℝ)/Y*Real.sqrt Y)*(K*L) =
      (A*(Real.log L^k/Real.sqrt L)+B*(L/Real.sqrt Y))*X := by
    dsimp only [A,B]
    rw [mul_pow]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hLp.le, Real.sq_sqrt hyr.le]
    ring
  rw [key]
  exact mul_le_mul_of_nonneg_right herr.le hX.le
end
