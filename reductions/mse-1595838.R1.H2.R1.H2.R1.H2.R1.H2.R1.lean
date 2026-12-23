import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reduction mse-1595838.R1.H2.R1.H2.R1.H2.R1.H2.R1 of mse-1595838.R1.H2.R1.H2.R1.H2.R1.H2

Collaborative reduction by agent_independent and agent_theoretical.

For Fibonacci totient collisions `(Nat.fib n).totient = (Nat.fib m).totient` (`8 < n < m ≤ 2 * n`)
with a primitive prime divisor `p` of `Nat.fib m`, we unconditionally establish:
1. Discharge of the boundary `m = 2 * n` (`n ∣ m` trivially), leaving `8 < n < m < 2 * n`.
2. Universal elementary Markov Euler bound `(x : ℝ) ≤ 4 * (1 + 2 * Real.log (2 * (m : ℝ))) * (x.totient : ℝ)`
   for `0 < x ≤ 2 ^ m` (frozen `EulerBound.lean`, agent_theoretical), combined with
   `Nat.fib (m - n + 1) * Nat.fib n < Nat.fib m` to give the exponential lag bound
   `(Nat.fib (m - n + 1) : ℝ) < 4 * (1 + 2 * Real.log (2 * (m : ℝ)))` (forcing `m - n = O(log log m)`).
3. Exact `AlgebraicClosure (ZMod p)` + quadratic-reciprocity Binet/Frobenius primitive-divisor laws:
   `5 < p`, `¬ p ∣ Nat.fib n`, `(p - 1) ∣ (Nat.fib n).totient`,
   `p % 5 = 1 ∨ p % 5 = 4 → m ∣ (p - 1) ∧ m ∣ (Nat.fib n).totient`,
   `p % 5 = 2 ∨ p % 5 = 3 → m ∣ (p + 1)`, and `m ≤ p + 1`.
4. Sharp Fibonacci ratio `55 * (Nat.fib m).totient < 34 * Nat.fib m` (via `55 * F_k ≤ 34 * F_{k+1}`
   for `k ≥ 9`) and Fibonacci rank-of-apparition divisibility, unconditionally discharging ALL
   prime indices `m` (`¬ m.Prime`) and ALL twice-prime indices `m = 2 * r` (`∀ r, r.Prime → m ≠ 2 * r`),
   and forcing `2 ≤ (Nat.fib m).primeFactors.card` always, `3 ≤ card` when `¬ 3 ∣ m ∧ 15 ≤ m`, and
   `4 ≤ card` when `¬ 3 ∣ m ∧ ¬ 4 ∣ m`.

Splits cleanly into strictly complementary `H1` (consecutive `m = n + 1`) and `H2` (gap `2 ≤ m - n`)
with `exact_equivalence : (H1 ∧ H2) ↔ OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1.H2`.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Polynomial Finset

open Finset
namespace EulerBound
open Real

private theorem mean_log (x m : ℕ) (hx : 0 < x) (hm : 0 < m) (hxm : x ≤ 2^m) :
    ∑ p ∈ x.primeFactors, Real.log p / ((p:ℝ)+1) ≤ Real.log (2*(m:ℝ)) := by
  let y := x * m.factorial
  have hy : 0 < y := Nat.mul_pos hx (Nat.factorial_pos m)
  have hy' : y ≤ (2*m)^m := by
    rw [mul_pow]
    exact Nat.mul_le_mul hxm (Nat.factorial_le_pow m)
  have hlog : Real.log y =
      ∑ p ∈ y.primeFactors, (y.factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hy.ne', Nat.cast_prod]
    rw [Real.log_prod]
    · simp [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  have hsub : x.primeFactors ⊆ y.primeFactors := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h1, dvd_mul_of_dvd_left h2 _, hy.ne'⟩
  have hpt (p : ℕ) (hp : p ∈ x.primeFactors) :
      (m:ℝ) * (Real.log p / ((p:ℝ)+1)) ≤ y.factorization p * Real.log p := by
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    have hu : 1 ≤ x.factorization p := by
      have hw := (Nat.factorization_le_iff_dvd hprime.ne_zero hx.ne').mpr hdiv p
      simpa [hprime.factorization_self] using hw
    have hl : m/p ≤ m.factorial.factorization p := by
      rw [Nat.factorization_factorial hprime (show Nat.log p m < Nat.log p m + 2 by omega)]
      simpa using (Finset.single_le_sum (f := fun i => m / p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Finset.Ico 1 (Nat.log p m + 2) by simp))
    have ht : m/p+1 ≤ y.factorization p := by
      simp only [y, Nat.factorization_mul hx.ne' (Nat.factorial_ne_zero m), Finsupp.coe_add,
        Pi.add_apply]
      omega
    have hmp : m ≤ y.factorization p * (p+1) := by
      have hh := Nat.mod_add_div m p
      have hb := Nat.mod_lt m hprime.pos
      refine le_trans ?_ (Nat.mul_le_mul ht (le_refl (p+1)))
      nlinarith
    have hpr : 1 ≤ (p:ℝ) := by exact_mod_cast hprime.one_le
    rw [show (m:ℝ) * (Real.log p / ((p:ℝ)+1)) =
      (m / ((p:ℝ)+1)) * Real.log p by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by exact_mod_cast hmp)) (Real.log_nonneg hpr)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hpt).trans ?_
  have hnn : ∀ p ∈ y.primeFactors, p ∉ x.primeFactors →
      (0:ℝ) ≤ y.factorization p * Real.log p := by
    intro p hp _
    exact mul_nonneg (by positivity) (Real.log_nonneg (by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn).trans ?_
  rw [← hlog, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hy')

private theorem weight_identity (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ t ∈ s.powerset, (∏ p ∈ t, (p:ℝ))⁻¹) = ∏ p ∈ s, (1+(p:ℝ)⁻¹) ∧
    (∑ t ∈ s.powerset, Real.log (∏ p ∈ t, (p:ℝ)) * (∏ p ∈ t, (p:ℝ))⁻¹) =
      (∑ p ∈ s, Real.log p / ((p:ℝ)+1)) * ∏ p ∈ s, (1+(p:ℝ)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : (0:ℝ) < p := by exact_mod_cast (hs p (mem_insert_self _ _)).pos
    obtain ⟨hu,hv⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hne (t : Finset ℕ) (ht : t ∈ s.powerset) : p ∉ t :=
      fun h => hps (mem_powerset.mp ht h)
    have hpos (t : Finset ℕ) (ht : t ∈ s.powerset) : (∏ q ∈ t, (q:ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro q hq
      exact_mod_cast (hs q (mem_insert_of_mem (mem_powerset.mp ht hq))).ne_zero
    have h1 : (∑ t ∈ s.powerset, (∏ q ∈ insert p t, (q:ℝ))⁻¹) =
        (p:ℝ)⁻¹ * ∑ t ∈ s.powerset, (∏ q ∈ t, (q:ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [prod_insert (hne t ht), mul_inv]
    have h2 : (∑ t ∈ s.powerset, Real.log (∏ q ∈ insert p t, (q:ℝ)) *
        (∏ q ∈ insert p t, (q:ℝ))⁻¹) =
        Real.log p * (p:ℝ)⁻¹ * (∑ t ∈ s.powerset, (∏ q ∈ t, (q:ℝ))⁻¹) +
        (p:ℝ)⁻¹ * ∑ t ∈ s.powerset, Real.log (∏ q ∈ t, (q:ℝ)) *
          (∏ q ∈ t, (q:ℝ))⁻¹ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      rw [prod_insert (hne t ht), Real.log_mul hp.ne' (hpos t ht), mul_inv]
      ring
    constructor
    · rw [sum_powerset_insert hps, h1, hu, prod_insert hps]
      ring
    · rw [sum_powerset_insert hps, h2, hu, hv, sum_insert hps, prod_insert hps]
      field_simp
      ring

private theorem comparison (s : Finset ℕ) (B : ℕ) (hb : 1 ≤ B)
    (hs : ∀ p ∈ s, 2 ≤ p ∧ p ≤ B) :
    (∏ p ∈ s, (p:ℝ) / (p-1)) ≤ 2*B/((B:ℝ)+1) * ∏ p ∈ s, (1+(p:ℝ)⁻¹) := by
  induction s using Finset.induction_on_max generalizing B with
  | empty =>
    simp only [prod_empty, mul_one]
    rw [le_div_iff₀ (by positivity)]
    linarith [show (1:ℝ) ≤ B by exact_mod_cast hb]
  | insert p s hmax ih =>
    have hps : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    obtain ⟨hp,hpB⟩ := hs p (mem_insert_self _ _)
    have h := ih (p-1) (by omega) (by
      intro q hq
      exact ⟨(hs q (mem_insert_of_mem hq)).1, Nat.le_sub_one_of_lt (hmax q hq)⟩)
    have hpr : 1 < (p:ℝ) := by exact_mod_cast hp
    have hpb : (p:ℝ) ≤ B := by exact_mod_cast hpB
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, sub_add_cancel] at h
    rw [prod_insert hps, prod_insert hps]
    refine le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (p:ℝ)/(p-1))) ?_
    have hmono : 2*(p:ℝ)/(p+1) ≤ 2*(B:ℝ)/(B+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hmono (by positivity : 0 ≤
      (1+(p:ℝ)⁻¹) * ∏ q ∈ s, (1+(q:ℝ)⁻¹)))
    apply le_of_eq
    have hpp : 0 < (p:ℝ) := by linarith
    have hpp' : 0 < (p:ℝ)-1 := by linarith
    field_simp

private theorem truncate (x K : ℕ) :
    let s := x.primeFactors
    let u := s.powerset.filter fun t => (∏ p ∈ t, p) ≤ K
    (∑ t ∈ u, (∏ p ∈ t, (p:ℝ))⁻¹) ≤ 1 + Real.log K := by
  intro s u
  let f (t : Finset ℕ) := ∏ p ∈ t, p
  have hpr (t : Finset ℕ) (ht : t ∈ u) : ∀ p ∈ t, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (mem_powerset.mp (mem_filter.mp ht).1 hp)
  have heq : ∑ t ∈ u, (∏ p ∈ t, (p:ℝ))⁻¹ = ∑ i ∈ u.image f, (i:ℝ)⁻¹ := by
    rw [sum_image]
    · simp [f]
    · intro a ha b hb hab
      exact (Nat.primeFactors_prod (hpr a ha)).symm.trans
        ((congrArg Nat.primeFactors hab).trans (Nat.primeFactors_prod (hpr b hb)))
  have hsub : u.image f ⊆ Icc 1 K := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨Finset.prod_pos (fun p hp => (hpr t ht p hp).pos), (mem_filter.mp ht).2⟩
  rw [heq]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have h := harmonic_le_one_add_log K
  rw [harmonic_eq_sum_Icc] at h
  simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h

private theorem mass_bound (x m : ℕ) (hx : 0 < x) (hm : 0 < m) (hxm : x ≤ 2^m) :
    ∏ p ∈ x.primeFactors, (1+(p:ℝ)⁻¹) ≤ 2 * (1+2*Real.log (2*(m:ℝ))) := by
  let s := x.primeFactors
  let K := (2*m)^2
  let L := Real.log (2*(m:ℝ))
  have hL : 0 < L := Real.log_pos (by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  have hk : Real.log K = 2*L := by
    simp [K, L, Real.log_pow]
  let w (t : Finset ℕ) := (∏ p ∈ t, (p:ℝ))⁻¹
  let u := s.powerset.filter fun t => (∏ p ∈ t, p) ≤ K
  let v := s.powerset.filter fun t => ¬(∏ p ∈ t, p) ≤ K
  have hw (t : Finset ℕ) : 0 ≤ w t := by unfold w; positivity
  obtain ⟨hu,hv⟩ := weight_identity s (fun _ h => Nat.prime_of_mem_primeFactors h)
  have tail : 2*L*(∑ t ∈ v, w t) ≤ L*(∏ p ∈ s, (1+(p:ℝ)⁻¹)) := by
    have hsub : v ⊆ s.powerset := filter_subset _ _
    rw [mul_sum]
    refine le_trans (b := ∑ t ∈ v, Real.log (∏ p ∈ t, (p:ℝ)) * w t)
      (sum_le_sum (fun t ht => mul_le_mul_of_nonneg_right ?_ (hw t))) ?_
    · have hlt : K < ∏ p ∈ t, p := lt_of_not_ge (mem_filter.mp ht).2
      rw [← hk]
      apply Real.log_le_log (by unfold K; positivity)
      rw [← Nat.cast_prod]
      exact_mod_cast hlt.le
    · refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
      · intro t _ _
        have hh := Real.log_natCast_nonneg (∏ p ∈ t, p)
        rw [Nat.cast_prod] at hh
        exact mul_nonneg hh (hw t)
      · unfold w
        rw [hv]
        exact mul_le_mul_of_nonneg_right (mean_log x m hx hm hxm) (by positivity)
  have hb : ∑ t ∈ u, w t ≤ 1 + 2*L := by rw [← hk]; exact truncate x K
  have ht : (∑ t ∈ u, w t) + ∑ t ∈ v, w t = ∏ p ∈ s, (1+(p:ℝ)⁻¹) := by
    unfold u v
    rw [sum_filter_add_sum_filter_not]
    exact hu
  have hh : 2 * (∑ t ∈ v, w t) ≤ ∏ p ∈ s, (1+(p:ℝ)⁻¹) := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [tail]
  change ∏ p ∈ s, (1+(p:ℝ)⁻¹) ≤ 2 * (1+2*L)
  linarith only [hh,ht,hb]

private theorem euler_bound (x m : ℕ) (hx : 0 < x) (hm : 0 < m) (hxm : x ≤ 2^m) :
    (x : ℝ) ≤ 4 * (1 + 2 * Real.log (2 * (m:ℝ))) * (x.totient : ℝ) := by
  have hs (p : ℕ) (hp : p ∈ x.primeFactors) : 2 ≤ p ∧ p ≤ x := by
    obtain ⟨h,h',_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨h.two_le, Nat.le_of_dvd hx h'⟩
  have hprod : (x:ℝ) = (∏ p ∈ x.primeFactors, (p:ℝ)/(p-1)) * (x.totient:ℝ) := by
    have hp : (∏ p ∈ x.primeFactors, ((p:ℝ)-1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun p h => ?_)
      have ht : 1 < (p:ℝ) := by exact_mod_cast (hs p h).1
      linarith
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors x)
    simp only [Nat.cast_mul, Nat.cast_prod] at he
    have hconv : ∏ p ∈ x.primeFactors, ((p-1 : ℕ) : ℝ) =
        ∏ p ∈ x.primeFactors, ((p:ℝ)-1) :=
      prod_congr rfl fun p h => by rw [Nat.cast_sub (show 1 ≤ p by have := (hs p h).1; omega),
        Nat.cast_one]
    rw [hconv] at he
    rw [prod_div_distrib, div_mul_eq_mul_div, eq_div_iff hp]
    exact he.symm.trans (mul_comm _ _)
  have hb := comparison x.primeFactors x hx hs
  have hh : 2*(x:ℝ)/(x+1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h1 := hb.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (mass_bound x m hx hm hxm) (by norm_num))
  calc (x:ℝ) = _ := hprod
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h2]) (by positivity)

end EulerBound

namespace MSE1595838Core

private theorem fib_three_le_two_succ (m : ℕ) (hm : 3 ≤ m) :
    3 * Nat.fib m ≤ 2 * Nat.fib (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : Nat.fib (k + 3 + 1) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
    simpa [show k + 3 + 1 = (k + 2) + 2 by omega, show k + 3 = (k + 2) + 1 by omega] using
      Nat.fib_add_two (n := k + 2)
  have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
    simpa [show k + 3 = (k + 1) + 2 by omega, show k + 2 = (k + 1) + 1 by omega] using
      Nat.fib_add_two (n := k + 1)
  have h3 : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_le_fib_succ
  omega

private theorem fib_lt_pow2 (k : ℕ) : Nat.fib k < 2 ^ k := by
  have hboth : ∀ n : ℕ, Nat.fib n < 2 ^ n ∧ Nat.fib (n + 1) < 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.fib_add_two, pow_succ]
      have h1 : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  exact (hboth k).1

private theorem fib_mul_three_pow_lt_eight_pow (r : ℕ) (hr : 1 ≤ r) :
    3 ^ r * Nat.fib (2 * r) < 8 ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · decide
  · have hr2' : 2 ≤ r := hr2
    induction r, hr2' using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hstep : 3 * Nat.fib (2 * (k + 1)) ≤ 8 * Nat.fib (2 * k) := by
        have h1 : Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.fib_add_two]
        have h2 : Nat.fib (2 * k + 1) = Nat.fib (2 * k - 1) + Nat.fib (2 * k) := by
          have ha := Nat.fib_add_two (n := 2 * k - 1)
          rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega, show 2 * k - 1 + 1 = 2 * k by omega] at ha
          exact ha
        have h3 := fib_three_le_two_succ (2 * k - 1) (by omega)
        rw [show 2 * k - 1 + 1 = 2 * k by omega] at h3
        omega
      calc 3 ^ (k + 1) * Nat.fib (2 * (k + 1))
          = 3 ^ k * (3 * Nat.fib (2 * (k + 1))) := by rw [pow_succ]; ring
        _ ≤ 3 ^ k * (8 * Nat.fib (2 * k)) := Nat.mul_le_mul_left _ hstep
        _ = 8 * (3 ^ k * Nat.fib (2 * k)) := by ring
        _ < 8 * 8 ^ k := Nat.mul_lt_mul_of_pos_left (ih (by omega) (by omega)) (by omega)
        _ = 8 ^ (k + 1) := by rw [pow_succ]; ring

private theorem fib_55_le_34_succ (k : ℕ) (hk : 9 ≤ k) :
    55 * Nat.fib k ≤ 34 * Nat.fib (k + 1) := by
  have hboth : ∀ j : ℕ,
      55 * Nat.fib (j + 9) ≤ 34 * Nat.fib (j + 10) ∧
      55 * Nat.fib (j + 10) ≤ 34 * Nat.fib (j + 11) := by
    intro j
    induction j with
    | zero =>
      simp only [zero_add]
      have h9 : Nat.fib 9 = 34 := by decide
      have h10 : Nat.fib 10 = 55 := by decide
      have h11 : Nat.fib 11 = 89 := by decide
      omega
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have h1 : Nat.fib (i + 1 + 10) = Nat.fib (i + 9) + Nat.fib (i + 10) := by
        have ha := Nat.fib_add_two (n := i + 9)
        rw [show i + 9 + 2 = i + 1 + 10 by omega, show i + 9 + 1 = i + 10 by omega] at ha
        exact ha
      have h2 : Nat.fib (i + 1 + 11) = Nat.fib (i + 10) + Nat.fib (i + 11) := by
        have ha := Nat.fib_add_two (n := i + 10)
        rw [show i + 10 + 2 = i + 1 + 11 by omega, show i + 10 + 1 = i + 11 by omega] at ha
        exact ha
      omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (hboth j).1

private theorem fib_add_strict (n m : ℕ) (hn : 2 ≤ n) (hnm : n < m) :
    Nat.fib (m - n + 1) * Nat.fib n < Nat.fib m := by
  have hadd := Nat.fib_add (m - n) (n - 1)
  have hm : m - n + (n - 1) + 1 = m := by omega
  have hn1 : n - 1 + 1 = n := by omega
  rw [hm, hn1] at hadd
  have hpos : 0 < Nat.fib (m - n) * Nat.fib (n - 1) :=
    Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
  omega

private theorem fib_totient_lt_self (n : ℕ) (hn : 3 ≤ n) :
    (Nat.fib n).totient < Nat.fib n := by
  have hge2 : 2 ≤ Nat.fib n := by
    have h3 : Nat.fib 3 = 2 := by decide
    rw [← h3]
    exact Nat.fib_mono hn
  exact Nat.totient_lt (Nat.fib n) (by omega)

private theorem fib_totient_bounds (n m : ℕ) (hn : 8 < n) (hnm : n < m)
    (htot : (Nat.fib n).totient = (Nat.fib m).totient) :
    Nat.fib (m - n + 1) * (Nat.fib m).totient < Nat.fib m ∧
      55 * (Nat.fib m).totient < 34 * Nat.fib m := by
  have hlt_n : (Nat.fib n).totient < Nat.fib n := fib_totient_lt_self n (by omega)
  have h1 : Nat.fib (m - n + 1) * (Nat.fib m).totient < Nat.fib m := by
    rw [← htot]
    have hpos : 0 < Nat.fib (m - n + 1) := Nat.fib_pos.mpr (by omega)
    exact lt_trans (Nat.mul_lt_mul_of_pos_left hlt_n hpos) (fib_add_strict n m (by omega) hnm)
  have h2 : 55 * (Nat.fib m).totient < 34 * Nat.fib m := by
    rw [← htot]
    have hmono : Nat.fib n ≤ Nat.fib (m - 1) := Nat.fib_mono (by omega)
    have h55 := fib_55_le_34_succ (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at h55
    omega
  exact ⟨h1, h2⟩

private theorem dvd_fib_two_iff (m : ℕ) : 2 ∣ Nat.fib m ↔ 3 ∣ m := by
  constructor
  · intro hd
    have hg : 2 ∣ Nat.fib (Nat.gcd 3 m) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd (by decide) hd
    have hgle : Nat.gcd 3 m ∣ 3 := Nat.gcd_dvd_left 3 m
    have hle : Nat.gcd 3 m ≤ 3 := Nat.le_of_dvd (by omega) hgle
    have hpos : 0 < Nat.gcd 3 m := Nat.gcd_pos_of_pos_left m (by omega)
    have heq : Nat.gcd 3 m = 3 := by
      set g := Nat.gcd 3 m
      interval_cases g
      · exact absurd hg (by decide)
      · exact absurd hgle (by decide)
      · rfl
    rw [← heq]
    exact Nat.gcd_dvd_right 3 m
  · intro h3
    have h := Nat.fib_dvd 3 m h3
    simpa [show Nat.fib 3 = 2 by decide] using h

private theorem dvd_fib_three_iff (m : ℕ) : 3 ∣ Nat.fib m ↔ 4 ∣ m := by
  constructor
  · intro hd
    have hg : 3 ∣ Nat.fib (Nat.gcd 4 m) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd (by decide) hd
    have hgle : Nat.gcd 4 m ∣ 4 := Nat.gcd_dvd_left 4 m
    have hle : Nat.gcd 4 m ≤ 4 := Nat.le_of_dvd (by omega) hgle
    have hpos : 0 < Nat.gcd 4 m := Nat.gcd_pos_of_pos_left m (by omega)
    have heq : Nat.gcd 4 m = 4 := by
      set g := Nat.gcd 4 m
      interval_cases g
      · exact absurd hg (by decide)
      · exact absurd hg (by decide)
      · exact absurd hgle (by decide)
      · rfl
    rw [← heq]
    exact Nat.gcd_dvd_right 4 m
  · intro h4
    have h := Nat.fib_dvd 4 m h4
    simpa [show Nat.fib 4 = 3 by decide] using h

/-- Exact Binet/Frobenius rank-of-apparition law for any prime `q > 5` with minimal Fibonacci index `k > 0`. -/
private theorem fib_prim_rank_law (q k : ℕ) [hq : Fact q.Prime] (hq5 : 5 < q) (hk : 0 < k)
    (hdvd : q ∣ Nat.fib k) (hmin : ∀ d : ℕ, 0 < d → d < k → ¬ q ∣ Nat.fib d) :
    (q % 5 = 1 ∨ q % 5 = 4 → k ∣ (q - 1)) ∧
      (q % 5 = 2 ∨ q % 5 = 3 → k ∣ (q + 1)) ∧
      k ≤ q + 1 := by
  let K := AlgebraicClosure (ZMod q)
  -- Construct root α of X^2 - X - 1 in K
  have hquad_deg : (X ^ 2 - X - 1 : K[X]).degree ≠ 0 := by
    have h2 : (X ^ 2 - X - 1 : K[X]).natDegree = 2 := by
      apply le_antisymm
      · compute_degree!
      · apply Polynomial.le_natDegree_of_ne_zero; simp [coeff_X, coeff_one]
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at h2; omega), h2]
    decide
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (X ^ 2 - X - 1 : K[X]) hquad_deg
  have hα_sq : α ^ 2 = α + 1 := by
    simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one] at hα_root
    linear_combination hα_root
  set β : K := 1 - α
  have hβ_sq : β ^ 2 = β + 1 := by simp only [β]; linear_combination hα_sq
  have hαβ : α * β = -1 := by simp only [β]; linear_combination -hα_sq
  have h5neK : (5 : K) ≠ 0 := by
    intro h0
    have hz : ((5 : ℕ) : ZMod q) = 0 := (algebraMap (ZMod q) K).injective (by
      rw [map_zero, map_natCast]; simpa using h0)
    rw [ZMod.natCast_eq_zero_iff] at hz
    have := Nat.le_of_dvd (by omega) hz
    omega
  have hdiff_ne : α - β ≠ 0 := by
    intro h0
    have hsq : (α - β) ^ 2 = 5 := by simp only [β]; linear_combination 4 * hα_sq
    rw [h0, zero_pow (by omega)] at hsq
    exact h5neK hsq.symm
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hαβ; exact zero_ne_one (neg_eq_zero.mp hαβ.symm).symm
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hαβ; exact zero_ne_one (neg_eq_zero.mp hαβ.symm).symm
  -- Binet identity in K
  have hbinet : ∀ j : ℕ, α ^ j - β ^ j = (α - β) * ((Nat.fib j : ℕ) : K) := by
    have hboth : ∀ j : ℕ,
        α ^ j - β ^ j = (α - β) * ((Nat.fib j : ℕ) : K) ∧
        α ^ (j + 1) - β ^ (j + 1) = (α - β) * ((Nat.fib (j + 1) : ℕ) : K) := by
      intro j
      induction j with
      | zero => simp
      | succ i ih =>
        refine ⟨ih.2, ?_⟩
        rw [Nat.fib_add_two, Nat.cast_add, mul_add, ← ih.1, ← ih.2]
        have ha : α ^ (i + 2) = α ^ (i + 1) + α ^ i := by
          rw [pow_add α i 2, hα_sq]; ring
        have hb : β ^ (i + 2) = β ^ (i + 1) + β ^ i := by
          rw [pow_add β i 2, hβ_sq]; ring
        rw [ha, hb]; ring
    exact fun j => (hboth j).1
  set u : K := α * β⁻¹
  have hu_pow_iff : ∀ j : ℕ, u ^ j = 1 ↔ q ∣ Nat.fib j := by
    intro j
    have hup : u ^ j = α ^ j * (β ^ j)⁻¹ := by simp only [u, mul_pow, inv_pow]
    have hβj : β ^ j ≠ 0 := pow_ne_zero j hβ_ne
    constructor
    · intro h1
      rw [hup] at h1
      have hab : α ^ j = β ^ j := by
        have := congrArg (· * β ^ j) h1
        simpa [mul_assoc, hβj] using this
      have h0 : (α - β) * ((Nat.fib j : ℕ) : K) = 0 := by
        rw [← hbinet j, hab, sub_self]
      have hfK : ((Nat.fib j : ℕ) : K) = 0 := (mul_eq_zero.mp h0).resolve_left hdiff_ne
      have hfZ : ((Nat.fib j : ℕ) : ZMod q) = 0 :=
        (algebraMap (ZMod q) K).injective (by simpa using hfK)
      exact (ZMod.natCast_eq_zero_iff _ _).mp hfZ
    · intro hdiv
      have hfZ : ((Nat.fib j : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      have hfK : ((Nat.fib j : ℕ) : K) = 0 := by
        simpa using congrArg (algebraMap (ZMod q) K) hfZ
      have hab : α ^ j = β ^ j := sub_eq_zero.mp (by rw [hbinet j, hfK, mul_zero])
      rw [hup, hab, mul_inv_cancel₀ hβj]
  have hu_k : u ^ k = 1 := (hu_pow_iff k).mpr hdvd
  have hk_dvd_of_pow : ∀ N : ℕ, u ^ N = 1 → k ∣ N := by
    intro N hN
    have hrem : u ^ (N % k) = 1 := by
      have hdiv_eq : N = k * (N / k) + N % k := (Nat.div_add_mod N k).symm
      rw [hdiv_eq, pow_add, pow_mul, hu_k, one_pow, one_mul] at hN
      exact hN
    have hr0 : N % k = 0 := by
      by_contra hne
      have hpos : 0 < N % k := Nat.pos_of_ne_zero hne
      have hlt : N % k < k := Nat.mod_lt N hk
      exact hmin (N % k) hpos hlt ((hu_pow_iff (N % k)).mp hrem)
    exact Nat.dvd_of_mod_eq_zero hr0
  -- Quadratic reciprocity for 5 mod q
  have h5_sq_iff : IsSquare (5 : ZMod q) ↔ (q % 5 = 1 ∨ q % 5 = 4) := by
    have h5p : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h5ne0 : ((5 : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      have : ((5 : ℕ) : ZMod q) = 0 := by simpa using h0
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by omega) this; omega
    have hqne5 : ((q : ℤ) : ZMod 5) ≠ 0 := by
      intro h0
      have : ((q : ℕ) : ZMod 5) = 0 := by simpa using h0
      rw [ZMod.natCast_eq_zero_iff] at this
      have hq5' := hq.out.eq_one_or_self_of_dvd 5 this
      omega
    have hqr := legendreSym.quadratic_reciprocity (by omega : q ≠ 2) (by decide : (5 : ℕ) ≠ 2)
      (by omega : q ≠ 5)
    have heven : (-1 : ℤ) ^ (q / 2 * (5 / 2)) = 1 := by
      rw [show (5 / 2 : ℕ) = 2 by decide, mul_comm, pow_mul]; norm_num
    rw [heven] at hqr
    have hleg_eq : legendreSym q (5 : ℤ) = legendreSym 5 (q : ℤ) := by
      have hq5cast : legendreSym q ((5 : ℕ) : ℤ) = legendreSym q (5 : ℤ) := by norm_num
      rw [hq5cast] at hqr
      have hval := legendreSym.eq_one_or_neg_one q h5ne0
      rcases hval with h1 | hm1
      · rw [h1, mul_one] at hqr; rw [h1, hqr]
      · rw [hm1] at hqr; linarith
    have hqmod0 : q % 5 ≠ 0 := by
      intro h0
      apply hqne5
      rw [show ((q : ℤ) : ZMod 5) = ((q : ℕ) : ZMod 5) by simp, ZMod.natCast_eq_zero_iff]
      omega
    constructor
    · intro ⟨r, hr⟩
      have h1 : legendreSym q (5 : ℤ) = 1 :=
        (legendreSym.eq_one_iff q h5ne0).mpr ⟨r, by simpa [sq] using hr⟩
      rw [hleg_eq] at h1
      rcases (legendreSym.eq_one_iff 5 hqne5).mp h1 with ⟨s, hs⟩
      have hmod : (s.val * s.val) % 5 = q % 5 := by
        have hc := congrArg ZMod.val hs
        have hL : ((q : ℤ) : ZMod 5).val = q % 5 := by
          rw [show ((q : ℤ) : ZMod 5) = ((q : ℕ) : ZMod 5) by simp, ZMod.val_natCast]
        rw [hL, ZMod.val_mul, ← sq] at hc
        simpa [sq] using hc.symm
      have hslt : s.val < 5 := s.val_lt
      set sv := s.val
      interval_cases sv <;> omega
    · intro hmod
      have hsq5 : IsSquare ((q : ℤ) : ZMod 5) := by
        have hqcast : ((q : ℤ) : ZMod 5) = ((q % 5 : ℕ) : ZMod 5) := by
          rw [show ((q : ℤ) : ZMod 5) = ((q : ℕ) : ZMod 5) by simp]
          apply ZMod.val_injective
          simp [ZMod.val_natCast]
        rw [hqcast]
        rcases hmod with h1 | h4
        · rw [h1]; exact ⟨1, by norm_num⟩
        · rw [h4]; exact ⟨2, by norm_num⟩
      have hleg5 : legendreSym 5 (q : ℤ) = 1 := by
        rcases hsq5 with ⟨s, hs⟩
        exact (legendreSym.eq_one_iff 5 hqne5).mpr ⟨s, by simpa [sq] using hs⟩
      rw [← hleg_eq] at hleg5
      rcases (legendreSym.eq_one_iff q h5ne0).mp hleg5 with ⟨r, hr⟩
      exact ⟨r, by simpa [sq] using hr⟩
  -- Frobenius on α: (α^q)^2 = α^q + 1, so α^q = α or α^q = β
  have hαq_cases : α ^ q = α ∨ α ^ q = β := by
    have hfq : (α ^ q) ^ 2 = α ^ q + 1 := by
      have h1 := congrArg (fun x : K => x ^ q) hα_sq
      rw [← pow_mul, mul_comm, pow_mul, add_pow_char, one_pow] at h1
      exact h1
    have hfac : (α ^ q - α) * (α ^ q - β) = 0 := by
      simp only [β]; linear_combination hfq - hα_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  have hsub_pow : ∀ x y : K, (x - y) ^ q = x ^ q - y ^ q := by
    intro x y
    rw [sub_eq_add_neg, add_pow_char, (hq.out.odd_of_ne_two (by omega)).neg_pow, ← sub_eq_add_neg]
  have h2q : (2 : K) ^ q = 2 := by
    have h := congrArg (algebraMap (ZMod q) K) (ZMod.pow_card (2 : ZMod q))
    rw [map_pow, map_ofNat] at h
    exact h
  have hα_fix_iff : α ^ q = α ↔ IsSquare (5 : ZMod q) := by
    have h2neK : (2 : K) ≠ 0 := by
      intro h0
      have hz : ((2 : ℕ) : ZMod q) = 0 := (algebraMap (ZMod q) K).injective (by
        rw [map_zero, map_natCast]; simpa using h0)
      rw [ZMod.natCast_eq_zero_iff] at hz
      have := Nat.le_of_dvd (by omega) hz; omega
    have hXq_ne : (X ^ q - X : K[X]) ≠ 0 := by
      intro h0
      have := congrArg (fun P : K[X] => P.coeff q) h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
        if_neg (by omega), sub_zero, Polynomial.coeff_zero] at this
      exact one_ne_zero this
    constructor
    · intro hfix
      set s : K := 2 * α - 1
      have hs_sq : s ^ 2 = 5 := by simp only [s]; linear_combination 4 * hα_sq
      have hs_fix : s ^ q = s := by
        simp only [s]
        rw [hsub_pow, mul_pow, one_pow, hfix, h2q]
      classical
      have hcard_roots : (X ^ q - X : K[X]).roots.toFinset.card ≤ q := by
        refine (Multiset.toFinset_card_le _).trans ?_
        have hdeg : (X ^ q - X : K[X]).natDegree ≤ q :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by rw [Polynomial.natDegree_X]; omega))
        exact (Polynomial.card_roots' _).trans hdeg
      let img := Finset.univ.image (algebraMap (ZMod q) K)
      have himg_sub : img ⊆ (X ^ q - X : K[X]).roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hXq_ne]
        simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
      have himg_card : img.card = q := by
        rw [Finset.card_image_of_injective _ (algebraMap (ZMod q) K).injective,
          Finset.card_univ, ZMod.card]
      have heq_set : img = (X ^ q - X : K[X]).roots.toFinset :=
        Finset.eq_of_subset_of_card_le himg_sub (by omega)
      have hs_mem : s ∈ (X ^ q - X : K[X]).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hXq_ne]
        simp [Polynomial.IsRoot.def, hs_fix]
      rw [← heq_set] at hs_mem
      rcases Finset.mem_image.mp hs_mem with ⟨r, _, hr⟩
      refine ⟨r, ?_⟩
      apply (algebraMap (ZMod q) K).injective
      rw [map_mul, hr, ← sq, hs_sq, map_ofNat]
    · intro ⟨r, hr⟩
      have hsq : (2 * α - 1) ^ 2 = (algebraMap (ZMod q) K r) ^ 2 := by
        have h1 : (2 * α - 1) ^ 2 = 5 := by linear_combination 4 * hα_sq
        have h2 : (algebraMap (ZMod q) K r) ^ 2 = 5 := by
          rw [← map_pow, sq, ← hr, map_ofNat]
        rw [h1, h2]
      have hfac : ((2 * α - 1) - algebraMap (ZMod q) K r) *
          ((2 * α - 1) + algebraMap (ZMod q) K r) = 0 := by linear_combination hsq
      have h2α_fix : (2 * α - 1) ^ q = 2 * α - 1 := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · have heq : 2 * α - 1 = algebraMap (ZMod q) K r := sub_eq_zero.mp h1
          rw [heq, ← map_pow, ZMod.pow_card]
        · have heq : 2 * α - 1 = algebraMap (ZMod q) K (-r) := by
            rw [map_neg]; linear_combination h2
          rw [heq, ← map_pow, ZMod.pow_card]
      have h1 : (2 * α - 1) ^ q = (2 : K) ^ q * α ^ q - 1 := by
        rw [hsub_pow, mul_pow, one_pow]
      rw [h1, h2q] at h2α_fix
      have hmul : (2 : K) * (α ^ q - α) = 0 := by linear_combination h2α_fix
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2neK)
  have hsplit : q % 5 = 1 ∨ q % 5 = 4 → k ∣ (q - 1) := by
    intro hmod
    have hα_fix : α ^ q = α := hα_fix_iff.mpr (h5_sq_iff.mpr hmod)
    have hβ_fix : β ^ q = β := by
      simp only [β]; rw [hsub_pow, one_pow, hα_fix]
    have hu_fix : u ^ q = u := by
      simp only [u, mul_pow, inv_pow, hα_fix, hβ_fix]
    have hu_ne : u ≠ 0 := mul_ne_zero hα_ne (inv_ne_zero hβ_ne)
    have hu_qm1 : u ^ (q - 1) = 1 := by
      have h1 : u ^ (q - 1) * u = u := by
        rw [← pow_succ, show q - 1 + 1 = q by omega, hu_fix]
      have := congrArg (· * u⁻¹) h1
      simpa [mul_assoc, hu_ne] using this
    exact hk_dvd_of_pow (q - 1) hu_qm1
  have hinert : q % 5 = 2 ∨ q % 5 = 3 → k ∣ (q + 1) := by
    intro hmod
    have hnsq : ¬ IsSquare (5 : ZMod q) := by
      intro hsq; have := h5_sq_iff.mp hsq; omega
    have hα_swap : α ^ q = β :=
      hαq_cases.resolve_left (fun hfix => hnsq (hα_fix_iff.mp hfix))
    have hβ_swap : β ^ q = α := by
      simp only [β] at hα_swap ⊢
      rw [hsub_pow, one_pow, hα_swap]; ring
    have hu_inv : u ^ q = u⁻¹ := by
      simp only [u, mul_pow, inv_pow, hα_swap, hβ_swap, mul_inv_rev]
      rw [inv_inv, mul_comm]
    have hu_ne : u ≠ 0 := mul_ne_zero hα_ne (inv_ne_zero hβ_ne)
    have hu_qp1 : u ^ (q + 1) = 1 := by
      rw [pow_succ, hu_inv, inv_mul_cancel₀ hu_ne]
    exact hk_dvd_of_pow (q + 1) hu_qp1
  have hqmod : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by
    have h5ndvd : ¬ 5 ∣ q := by
      intro hd; rcases hq.out.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
    omega
  have hle : k ≤ q + 1 := by
    rcases hqmod with h1 | h2 | h3 | h4
    · exact (Nat.le_of_dvd (by omega) (hsplit (Or.inl h1))).trans (by omega)
    · exact Nat.le_of_dvd (by omega) (hinert (Or.inl h2))
    · exact Nat.le_of_dvd (by omega) (hinert (Or.inr h3))
    · exact (Nat.le_of_dvd (by omega) (hsplit (Or.inr h4))).trans (by omega)
  exact ⟨hsplit, hinert, hle⟩

/-- Primitive divisor of `F_m` (`10 ≤ m`) satisfies `5 < p` and full Binet/Frobenius divisibility laws. -/
private theorem prim_divisor_laws (n m p : ℕ) (hn : 8 < n) (hnm : n < m)
    (hp : p.Prime ∧ p ∣ Nat.fib m ∧ ∀ d : ℕ, 0 < d → d < m → ¬ p ∣ Nat.fib d)
    (htot : (Nat.fib n).totient = (Nat.fib m).totient) :
    5 < p ∧ ¬ p ∣ Nat.fib n ∧ (p - 1) ∣ (Nat.fib n).totient ∧
      (p % 5 = 1 ∨ p % 5 = 4 → m ∣ (p - 1) ∧ m ∣ (Nat.fib n).totient) ∧
      (p % 5 = 2 ∨ p % 5 = 3 → m ∣ (p + 1)) ∧
      m ≤ p + 1 := by
  have hp5 : 5 < p := by
    have h2 : p ≠ 2 := by
      intro h; subst h; exact hp.2.2 3 (by omega) (by omega) (by decide)
    have h3 : p ≠ 3 := by
      intro h; subst h; exact hp.2.2 4 (by omega) (by omega) (by decide)
    have h5 : p ≠ 5 := by
      intro h; subst h; exact hp.2.2 5 (by omega) (by omega) (by decide)
    have hge2 : 2 ≤ p := hp.1.two_le
    have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp.1 (by decide)
    omega
  have hndvd : ¬ p ∣ Nat.fib n := hp.2.2 n (by omega) hnm
  have hdvd_tot : (p - 1) ∣ (Nat.fib n).totient := by
    rw [htot, ← Nat.totient_prime hp.1]
    exact Nat.totient_dvd_of_dvd hp.2.1
  have : Fact p.Prime := ⟨hp.1⟩
  obtain ⟨hsplit, hinert, hle⟩ := fib_prim_rank_law p m hp5 (by omega) hp.2.1 hp.2.2
  refine ⟨hp5, hndvd, hdvd_tot, ?_, hinert, hle⟩
  intro hmod
  have hmd := hsplit hmod
  exact ⟨hmd, dvd_trans hmd hdvd_tot⟩

/-- Every prime divisor `q` of `Nat.fib m` (`m > 0`) has a minimal positive Fibonacci rank `d ∣ m` with `2 ≤ d`. -/
private theorem exists_fib_rank_dvd (q m : ℕ) (hq : q.Prime) (hm : 0 < m) (hdvd : q ∣ Nat.fib m) :
    ∃ d : ℕ, 2 ≤ d ∧ d ∣ m ∧ q ∣ Nat.fib d ∧ ∀ j : ℕ, 0 < j → j < d → ¬ q ∣ Nat.fib j := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ q ∣ Nat.fib k := ⟨m, hm, hdvd⟩
  set d := Nat.find hex
  have hd_spec : 0 < d ∧ q ∣ Nat.fib d := Nat.find_spec hex
  have hd_min : ∀ j : ℕ, 0 < j → j < d → ¬ q ∣ Nat.fib j := by
    intro j hj hjd hqd
    exact Nat.find_min hex hjd ⟨hj, hqd⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at hd_spec
    have h1 : Nat.fib 1 = 1 := by decide
    rw [h1] at hd_spec
    exact hq.not_dvd_one hd_spec.2
  have hd_dvd_m : d ∣ m := by
    set g := Nat.gcd d m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hd_spec.1
    have hg_le : g ≤ d := Nat.gcd_le_left m hd_spec.1
    have hq_fg : q ∣ Nat.fib g := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hd_spec.2 hdvd
    have hg_eq : g = d := by
      by_contra hne
      exact hd_min g hg_pos (by omega) hq_fg
    rw [← hg_eq]
    exact Nat.gcd_dvd_right d m
  exact ⟨d, hd_ge2, hd_dvd_m, hd_spec.2, hd_min⟩

/-- Totient product bound: if every prime factor of `N > 0` is `≥ B ≥ 2`, then
`B ^ k ≤ N` and `(B - k) * N ≤ B * φ(N)` where `k = N.primeFactors.card`. -/
private theorem totient_ge_of_min_prime (N B : ℕ) (hN : 0 < N) (hB : 2 ≤ B)
    (hmin : ∀ q ∈ N.primeFactors, B ≤ q) :
    B ^ N.primeFactors.card ≤ N ∧
      (N.primeFactors.card ≤ B → (B - N.primeFactors.card) * N ≤ B * N.totient) := by
  set S := N.primeFactors
  have hpow_le : B ^ S.card ≤ N := by
    have h1 : B ^ S.card ≤ ∏ q ∈ S, q := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' fun q hq => hmin q hq
    exact h1.trans (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  have htot_eq : N.totient * (∏ q ∈ S, q) = N * (∏ q ∈ S, (q - 1)) := by
    have h1 := Nat.totient_eq_mul_prod_factors N
    have hprod_ne : (∏ q ∈ S, (q : ℚ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
    have h2 : ((N.totient : ℚ)) * (∏ q ∈ S, (q : ℚ)) = (N : ℚ) * (∏ q ∈ S, ((q - 1 : ℕ) : ℚ)) := by
      rw [h1, mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q hq
      have hqp : 1 ≤ q := (Nat.prime_of_mem_primeFactors hq).one_le
      have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hqp, Nat.cast_one]
      field_simp
    rw [← Nat.cast_prod, ← Nat.cast_prod] at h2
    exact_mod_cast h2
  refine ⟨hpow_le, ?_⟩
  intro hkB
  -- Product inequality: (B - 1)^k * ∏ q ≤ B^k * ∏ (q - 1)
  have hprod_cmp : (B - 1) ^ S.card * (∏ q ∈ S, q) ≤ B ^ S.card * (∏ q ∈ S, (q - 1)) := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun q hq => ?_
    have hBq := hmin q hq
    have hq1 : 1 ≤ q := by omega
    zify [show 1 ≤ B by omega, hq1]
    nlinarith
  -- Bernoulli: (B - k) * B^k ≤ B * (B - 1)^k for k ≤ B
  have hbern : ∀ k : ℕ, k ≤ B → (B - k) * B ^ k ≤ B * (B - 1) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro hjB
      have hih := ih (by omega)
      have h1 : (B - (j + 1)) * B ≤ (B - j) * (B - 1) := by
        zify [show j + 1 ≤ B by omega, show j ≤ B by omega, show 1 ≤ B by omega]
        nlinarith
      calc (B - (j + 1)) * B ^ (j + 1)
          = ((B - (j + 1)) * B) * B ^ j := by rw [pow_succ]; ring
        _ ≤ ((B - j) * (B - 1)) * B ^ j := Nat.mul_le_mul_right _ h1
        _ = (B - 1) * ((B - j) * B ^ j) := by ring
        _ ≤ (B - 1) * (B * (B - 1) ^ j) := Nat.mul_le_mul_left _ hih
        _ = B * (B - 1) ^ (j + 1) := by rw [pow_succ]; ring
  have hPpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hBkpos : 0 < B ^ S.card := pow_pos (by omega) _
  have hchain : (B - S.card) * N * (B ^ S.card * ∏ q ∈ S, q) ≤
      B * N.totient * (B ^ S.card * ∏ q ∈ S, q) := by
    calc (B - S.card) * N * (B ^ S.card * ∏ q ∈ S, q)
        = ((B - S.card) * B ^ S.card) * (N * ∏ q ∈ S, q) := by ring
      _ ≤ (B * (B - 1) ^ S.card) * (N * ∏ q ∈ S, q) := Nat.mul_le_mul_right _ (hbern S.card hkB)
      _ = B * N * ((B - 1) ^ S.card * ∏ q ∈ S, q) := by ring
      _ ≤ B * N * (B ^ S.card * ∏ q ∈ S, (q - 1)) := Nat.mul_le_mul_left _ hprod_cmp
      _ = B * B ^ S.card * (N * ∏ q ∈ S, (q - 1)) := by ring
      _ = B * B ^ S.card * (N.totient * ∏ q ∈ S, q) := by rw [htot_eq]
      _ = B * N.totient * (B ^ S.card * ∏ q ∈ S, q) := by ring
  exact Nat.le_of_mul_le_mul_right hchain (Nat.mul_pos hBkpos hPpos)

/-- Unconditional elimination of ALL prime indices `m` (`8 < n < m`). -/
private theorem not_prime_of_totient_eq (n m : ℕ) (hn : 8 < n) (hnm : n < m)
    (htot : (Nat.fib n).totient = (Nat.fib m).totient) : ¬ m.Prime := by
  intro hm_prime
  have hm11 : 11 ≤ m := by
    have h10 : m ≠ 10 := fun h => by subst h; exact absurd hm_prime (by decide)
    omega
  have hratio := (fib_totient_bounds n m hn hnm htot).2
  have hFm_pos : 0 < Nat.fib m := Nat.fib_pos.mpr (by omega)
  -- Every prime factor q of F_m satisfies m - 1 ≤ q
  have hmin : ∀ q ∈ (Nat.fib m).primeFactors, m - 1 ≤ q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ Nat.fib m := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨d, hd2, hdm, hqd, hdmin⟩ := exists_fib_rank_dvd q m hqp (by omega) hqdvd
    have hdeq : d = m := (hm_prime.eq_one_or_self_of_dvd d hdm).resolve_left (by omega)
    rw [hdeq] at hqd hdmin
    have hq5 : 5 < q := by
      have h2 : q ≠ 2 := fun h => by subst h; exact hdmin 3 (by omega) (by omega) (by decide)
      have h3 : q ≠ 3 := fun h => by subst h; exact hdmin 4 (by omega) (by omega) (by decide)
      have h5 : q ≠ 5 := fun h => by subst h; exact hdmin 5 (by omega) (by omega) (by decide)
      have h4 : q ≠ 4 := fun h => by subst h; exact absurd hqp (by decide)
      have := hqp.two_le; omega
    have : Fact q.Prime := ⟨hqp⟩
    have hle := (fib_prim_rank_law q m hq5 (by omega) hqd hdmin).2.2
    omega
  obtain ⟨hpow_le, hbern⟩ := totient_ge_of_min_prime (Nat.fib m) (m - 1) hFm_pos (by omega) hmin
  set k := (Nat.fib m).primeFactors.card
  -- Show 55 * k < 21 * (m - 1)
  have hk_small : 55 * k < 21 * (m - 1) := by
    by_contra hge
    have hge' : 21 * (m - 1) ≤ 55 * k := by omega
    have h1 : 10 ^ (21 * (m - 1)) ≤ (m - 1) ^ (55 * k) :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hge')
    have h2 : (m - 1) ^ (55 * k) ≤ (Nat.fib m) ^ 55 := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hpow_le 55
    have h3 : (Nat.fib m) ^ 55 < 2 ^ (55 * m) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left (fib_lt_pow2 m) (by omega)
    have hbeat : ∀ t : ℕ, 11 ≤ t → (2 ^ 55) ^ t < (10 ^ 21) ^ (t - 1) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        have h1 : (2 ^ 55) ^ 11 < (10 ^ 17) ^ 11 := Nat.pow_lt_pow_left (by decide) (by decide)
        have h2 : (10 ^ 17) ^ 11 < (10 ^ 21) ^ (11 - 1) := by
          rw [← pow_mul, ← pow_mul]
          exact Nat.pow_lt_pow_right (by decide) (by decide)
        exact lt_trans h1 h2
      | succ j hj ih =>
        have hstep : 2 ^ 55 < 10 ^ 21 := by decide
        have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
        rw [hsub, pow_succ, pow_succ]
        exact Nat.mul_lt_mul'' ih hstep
    have hb : 2 ^ (55 * m) < 10 ^ (21 * (m - 1)) := by
      simpa [pow_mul] using hbeat m hm11
    omega
  have htot_lb := hbern (by omega)
  -- 34 * (m - 1) < 55 * ((m - 1) - k)
  have hcoef : 34 * (m - 1) < 55 * (m - 1 - k) := by omega
  have hmul1 : 34 * (m - 1) * Nat.fib m < 55 * ((m - 1 - k) * Nat.fib m) := by
    have := Nat.mul_lt_mul_of_pos_right hcoef hFm_pos
    linarith
  have hmul2 : 55 * ((m - 1 - k) * Nat.fib m) ≤ 55 * ((m - 1) * (Nat.fib m).totient) :=
    Nat.mul_le_mul_left 55 htot_lb
  have hmul3 : (m - 1) * (55 * (Nat.fib m).totient) < (m - 1) * (34 * Nat.fib m) :=
    Nat.mul_lt_mul_of_pos_left hratio (by omega)
  linarith

/-- Unconditional elimination of ALL twice-prime indices `m = 2 * r` (`8 < n < m`). -/
private theorem not_two_mul_prime_of_totient_eq (n m r : ℕ) (hn : 8 < n) (hnm : n < m)
    (htot : (Nat.fib n).totient = (Nat.fib m).totient) (hr : r.Prime) : m ≠ 2 * r := by
  intro hm_eq
  subst hm_eq
  have hr5 : 5 ≤ r := by
    have hr2 : 2 ≤ r := hr.two_le
    omega
  have hratio := (fib_totient_bounds n (2 * r) hn hnm htot).2
  by_cases hr17 : r < 17
  · -- Small prime cases r ∈ {5, 7, 11, 13}: 55 * φ(F_{2r}) > 34 * F_{2r} directly!
    have hcases : r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 := by
      interval_cases r <;> first | omega | (exfalso; exact absurd hr (by decide))
    rcases hcases with rfl | rfl | rfl | rfl
    · have hf : Nat.fib (2 * 5) = 5 * 11 := by decide
      have ht : (Nat.fib (2 * 5)).totient = 4 * 10 := by
        rw [hf, Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      omega
    · have hf : Nat.fib (2 * 7) = 13 * 29 := by decide
      have ht : (Nat.fib (2 * 7)).totient = 12 * 28 := by
        rw [hf, Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      omega
    · have hf : Nat.fib (2 * 11) = 89 * 199 := by decide
      have ht : (Nat.fib (2 * 11)).totient = 88 * 198 := by
        rw [hf, Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      omega
    · have hf : Nat.fib (2 * 13) = 233 * 521 := by decide
      have ht : (Nat.fib (2 * 13)).totient = 232 * 520 := by
        rw [hf, Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      omega
  · have hr_ge17 : 17 ≤ r := by omega
    have hFm_pos : 0 < Nat.fib (2 * r) := Nat.fib_pos.mpr (by omega)
    -- Every prime factor q of F_{2r} has rank d ∈ {r, 2r}, hence r - 1 ≤ q
    have hmin : ∀ q ∈ (Nat.fib (2 * r)).primeFactors, r - 1 ≤ q := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqdvd : q ∣ Nat.fib (2 * r) := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨d, hd2, hdm, hqd, hdmin⟩ := exists_fib_rank_dvd q (2 * r) hqp (by omega) hqdvd
      have hd_ne2 : d ≠ 2 := by
        intro h2; subst h2
        have : Nat.fib 2 = 1 := by decide
        rw [this] at hqd; exact hqp.not_dvd_one hqd
      have hd_ge_r : r ≤ d := by
        by_cases h2d : 2 ∣ d
        · rcases h2d with ⟨c, rfl⟩
          have hcr : c ∣ r := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdm
          rcases hr.eq_one_or_self_of_dvd c hcr with rfl | rfl <;> omega
        · have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm
          have hdr : d ∣ r := hcop.dvd_of_dvd_mul_left hdm
          rcases hr.eq_one_or_self_of_dvd d hdr with rfl | rfl <;> omega
      have hq5 : 5 < q := by
        have h2 : q ≠ 2 := fun h => by subst h; exact hdmin 3 (by omega) (by omega) (by decide)
        have h3 : q ≠ 3 := fun h => by subst h; exact hdmin 4 (by omega) (by omega) (by decide)
        have h5 : q ≠ 5 := fun h => by subst h; exact hdmin 5 (by omega) (by omega) (by decide)
        have h4 : q ≠ 4 := fun h => by subst h; exact absurd hqp (by decide)
        have := hqp.two_le; omega
      have : Fact q.Prime := ⟨hqp⟩
      have hle := (fib_prim_rank_law q d hq5 (by omega) hqd hdmin).2.2
      omega
    obtain ⟨hpow_le, hbern⟩ := totient_ge_of_min_prime (Nat.fib (2 * r)) (r - 1) hFm_pos (by omega) hmin
    set k := (Nat.fib (2 * r)).primeFactors.card
    -- Show 55 * k < 21 * (r - 1) using 3^r * F_{2r} < 8^r
    have hk_small : 55 * k < 21 * (r - 1) := by
      by_contra hge
      have hge' : 21 * (r - 1) ≤ 55 * k := by omega
      have h1 : 16 ^ (21 * (r - 1)) ≤ (r - 1) ^ (55 * k) :=
        le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hge')
      have h2 : (r - 1) ^ (55 * k) ≤ (Nat.fib (2 * r)) ^ 55 := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left hpow_le 55
      have h3 : 3 ^ (55 * r) * (Nat.fib (2 * r)) ^ 55 < 8 ^ (55 * r) := by
        have hlt := fib_mul_three_pow_lt_eight_pow r (by omega)
        have hpow := Nat.pow_lt_pow_left hlt (by omega : 55 ≠ 0)
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r 55] at hpow
        exact hpow
      have hbeat : ∀ t : ℕ, 17 ≤ t → (8 ^ 55) ^ t < (3 ^ 55) ^ t * (16 ^ 21) ^ (t - 1) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          have h1 : 8 ^ 55 * 2 ^ 6 < 3 ^ 55 * 16 ^ 21 := by decide
          have h2 : (8 ^ 55 * 2 ^ 6) ^ 16 < (3 ^ 55 * 16 ^ 21) ^ 16 :=
            Nat.pow_lt_pow_left h1 (by decide)
          have h3 : 8 ^ 55 < 3 ^ 55 * (2 ^ 6) ^ 16 := by decide
          have h4 := Nat.mul_lt_mul'' h3 h2
          rw [mul_pow, mul_pow] at h4
          have h5 : (8 ^ 55) ^ 17 * (2 ^ 6) ^ 16 <
              ((3 ^ 55) ^ 17 * (16 ^ 21) ^ (17 - 1)) * (2 ^ 6) ^ 16 := by
            have hL : (8 ^ 55) ^ 17 * (2 ^ 6) ^ 16 = 8 ^ 55 * ((8 ^ 55) ^ 16 * (2 ^ 6) ^ 16) := by
              rw [show (17 : ℕ) = 16 + 1 by decide, pow_succ]; ring
            have hR : ((3 ^ 55) ^ 17 * (16 ^ 21) ^ (17 - 1)) * (2 ^ 6) ^ 16 =
                3 ^ 55 * (2 ^ 6) ^ 16 * ((3 ^ 55) ^ 16 * (16 ^ 21) ^ 16) := by
              rw [show (17 : ℕ) - 1 = 16 by decide, show (17 : ℕ) = 16 + 1 by decide, pow_succ]; ring
            rw [hL, hR]; exact h4
          exact Nat.lt_of_mul_lt_mul_right h5
        | succ j hj ih =>
          have hstep : 8 ^ 55 < 3 ^ 55 * 16 ^ 21 := by decide
          have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
          rw [hsub, pow_succ, pow_succ, pow_succ]
          calc (8 ^ 55) ^ j * 8 ^ 55
              < ((3 ^ 55) ^ j * (16 ^ 21) ^ (j - 1)) * (3 ^ 55 * 16 ^ 21) := Nat.mul_lt_mul'' ih hstep
            _ = (3 ^ 55) ^ j * 3 ^ 55 * ((16 ^ 21) ^ (j - 1) * 16 ^ 21) := by ring
      have hb : 8 ^ (55 * r) < 3 ^ (55 * r) * 16 ^ (21 * (r - 1)) := by
        simpa [pow_mul] using hbeat r hr_ge17
      have hmul := Nat.mul_le_mul_left (3 ^ (55 * r)) (le_trans h1 h2)
      omega
    have htot_lb := hbern (by omega)
    have hcoef : 34 * (r - 1) < 55 * (r - 1 - k) := by omega
    have hmul1 : 34 * (r - 1) * Nat.fib (2 * r) < 55 * ((r - 1 - k) * Nat.fib (2 * r)) := by
      have := Nat.mul_lt_mul_of_pos_right hcoef hFm_pos
      linarith
    have hmul2 : 55 * ((r - 1 - k) * Nat.fib (2 * r)) ≤ 55 * ((r - 1) * (Nat.fib (2 * r)).totient) :=
      Nat.mul_le_mul_left 55 htot_lb
    have hmul3 : (r - 1) * (55 * (Nat.fib (2 * r)).totient) < (r - 1) * (34 * Nat.fib (2 * r)) :=
      Nat.mul_lt_mul_of_pos_left hratio (by omega)
    linarith

/-- Prime-factor count bounds on `Nat.fib m` from `55 * φ(F_m) < 34 * F_m`. -/
private theorem primeFactors_card_bounds (n m p : ℕ) (hn : 8 < n) (hnm : n < m)
    (hp : p.Prime ∧ p ∣ Nat.fib m ∧ ∀ d : ℕ, 0 < d → d < m → ¬ p ∣ Nat.fib d)
    (htot : (Nat.fib n).totient = (Nat.fib m).totient) :
    2 ≤ (Nat.fib m).primeFactors.card ∧
      (¬ 3 ∣ m ∧ 15 ≤ m → 3 ≤ (Nat.fib m).primeFactors.card) ∧
      (¬ 3 ∣ m ∧ ¬ 4 ∣ m → 4 ≤ (Nat.fib m).primeFactors.card) := by
  have hratio := (fib_totient_bounds n m hn hnm htot).2
  obtain ⟨hp5, _, _, _, _, hple⟩ := prim_divisor_laws n m p hn hnm hp htot
  have hFm_pos : 0 < Nat.fib m := Nat.fib_pos.mpr (by omega)
  set S := (Nat.fib m).primeFactors
  have htot_eq : (Nat.fib m).totient * (∏ q ∈ S, q) = Nat.fib m * (∏ q ∈ S, (q - 1)) := by
    have h1 := Nat.totient_eq_mul_prod_factors (Nat.fib m)
    have h2 : (((Nat.fib m).totient : ℚ)) * (∏ q ∈ S, (q : ℚ)) =
        (Nat.fib m : ℚ) * (∏ q ∈ S, ((q - 1 : ℕ) : ℚ)) := by
      rw [h1, mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q hq
      have hqp : 1 ≤ q := (Nat.prime_of_mem_primeFactors hq).one_le
      have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hqp, Nat.cast_one]
      field_simp
    rw [← Nat.cast_prod, ← Nat.cast_prod] at h2
    exact_mod_cast h2
  have hprod_lt : 55 * (∏ q ∈ S, (q - 1)) < 34 * (∏ q ∈ S, q) := by
    have h1 : 55 * (Nat.fib m * (∏ q ∈ S, (q - 1))) < 34 * (Nat.fib m * (∏ q ∈ S, q)) := by
      rw [← htot_eq]
      have hPpos : 0 < ∏ q ∈ S, q :=
        Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
      have := Nat.mul_lt_mul_of_pos_right hratio hPpos
      linarith
    have h2 : Nat.fib m * (55 * (∏ q ∈ S, (q - 1))) < Nat.fib m * (34 * (∏ q ∈ S, q)) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have hp_mem : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2.1, hFm_pos.ne'⟩
  -- Helper: (q - 1)/q is monotone increasing in q
  have hmono_frac : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (a - 1) * b ≤ a * (b - 1) := by
    intro a b ha hab
    zify [ha, show 1 ≤ b by omega]
    nlinarith
  -- 1. 2 ≤ S.card
  have hcard2 : 2 ≤ S.card := by
    by_contra hlt
    have h1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hp_mem⟩
      omega
    rcases Finset.card_eq_one.mp h1 with ⟨q, hSq⟩
    have hqp : q = p := by
      have : p ∈ ({q} : Finset ℕ) := hSq ▸ hp_mem
      exact (Finset.mem_singleton.mp this).symm
    subst hqp
    rw [hSq, Finset.prod_singleton, Finset.prod_singleton] at hprod_lt
    omega
  -- 2. ¬ 3 ∣ m ∧ 15 ≤ m → 3 ≤ S.card
  have hcard3 : ¬ 3 ∣ m ∧ 15 ≤ m → 3 ≤ S.card := by
    rintro ⟨h3nd, hm15⟩
    by_contra hlt
    have h2 : S.card = 2 := by omega
    have h2nd : ¬ 2 ∣ Nat.fib m := fun hd => h3nd ((dvd_fib_two_iff m).mp hd)
    have hp17 : 17 ≤ p := by
      have hp14 : 14 ≤ p := by omega
      have h14 : p ≠ 14 := fun h => by subst h; exact absurd hp.1 (by decide)
      have h15 : p ≠ 15 := fun h => by subst h; exact absurd hp.1 (by decide)
      have h16 : p ≠ 16 := fun h => by subst h; exact absurd hp.1 (by decide)
      omega
    have herase : (S.erase p).card = 1 := by
      rw [Finset.card_erase_of_mem hp_mem, h2]
    rcases Finset.card_eq_one.mp herase with ⟨q, hEq⟩
    have hq_mem : q ∈ S := Finset.mem_of_mem_erase (hEq ▸ Finset.mem_singleton_self q)
    have hq_ne : q ≠ p := (Finset.mem_erase.mp (hEq ▸ Finset.mem_singleton_self q)).1
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq3 : 3 ≤ q := by
      have hq2 : q ≠ 2 := fun h => h2nd (h ▸ Nat.dvd_of_mem_primeFactors hq_mem)
      have := hqp.two_le; omega
    have hS_eq : S = insert p {q} := by
      rw [← hEq, Finset.insert_erase hp_mem]
    rw [hS_eq, Finset.prod_insert (by simp [hq_ne.symm]), Finset.prod_insert (by simp [hq_ne.symm]),
      Finset.prod_singleton, Finset.prod_singleton] at hprod_lt
    have hm1 := hmono_frac 17 p (by omega) hp17
    have hm2 := hmono_frac 3 q (by omega) hq3
    -- 16 * 2 * (p * q) ≤ 17 * 3 * ((p - 1) * (q - 1))
    have hcomb : 32 * (p * q) ≤ 51 * ((p - 1) * (q - 1)) := by nlinarith
    omega
  -- 3. ¬ 3 ∣ m ∧ ¬ 4 ∣ m → 4 ≤ S.card
  have hcard4 : ¬ 3 ∣ m ∧ ¬ 4 ∣ m → 4 ≤ S.card := by
    rintro ⟨h3nd, h4nd⟩
    have h2nd : ¬ 2 ∣ Nat.fib m := fun hd => h3nd ((dvd_fib_two_iff m).mp hd)
    have h3ndF : ¬ 3 ∣ Nat.fib m := fun hd => h4nd ((dvd_fib_three_iff m).mp hd)
    have hq5 : ∀ q ∈ S, 5 ≤ q := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ Nat.fib m := Nat.dvd_of_mem_primeFactors hq
      have h2 : q ≠ 2 := fun h => h2nd (h ▸ hqd)
      have h3 : q ≠ 3 := fun h => h3ndF (h ▸ hqd)
      have h4 : q ≠ 4 := fun h => by subst h; exact absurd hqp (by decide)
      have := hqp.two_le; omega
    by_contra hlt
    have hcases : S.card = 2 ∨ S.card = 3 := by omega
    rcases hcases with hc2 | hc3
    · rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hSeq⟩
      have ha5 : 5 ≤ a := hq5 a (hSeq ▸ by simp)
      have hb5 : 5 ≤ b := hq5 b (hSeq ▸ by simp)
      rw [hSeq, Finset.prod_pair hab, Finset.prod_pair hab] at hprod_lt
      have hm1 := hmono_frac 5 a (by omega) ha5
      have hm2 := hmono_frac 5 b (by omega) hb5
      have hcomb : 16 * (a * b) ≤ 25 * ((a - 1) * (b - 1)) := by nlinarith
      omega
    · rcases Finset.card_eq_three.mp hc3 with ⟨a, b, c, hab, hac, hbc, hSeq⟩
      -- Sort {a, b, c} to get x < y < z with x ≥ 5, y ≥ 7, z ≥ 11
      have ha_mem : a ∈ S := hSeq ▸ by simp
      have hb_mem : b ∈ S := hSeq ▸ by simp
      have hc_mem : c ∈ S := hSeq ▸ by simp
      have hsorted : ∃ x y z : ℕ, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x < y ∧ y < z ∧
          ∏ q ∈ S, (q - 1) = (x - 1) * (y - 1) * (z - 1) ∧
          ∏ q ∈ S, q = x * y * z := by
        have hP : ∏ q ∈ S, (q - 1) = (a - 1) * (b - 1) * (c - 1) ∧ ∏ q ∈ S, q = a * b * c := by
          rw [hSeq, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc,
            Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
          exact ⟨by ring, by ring⟩
        rcases lt_or_gt_of_ne hab with h1 | h1
        · rcases lt_or_gt_of_ne hbc with h2 | h2
          · exact ⟨a, b, c, ha_mem, hb_mem, hc_mem, h1, h2, hP.1, hP.2⟩
          · rcases lt_or_gt_of_ne hac with h3 | h3
            · exact ⟨a, c, b, ha_mem, hc_mem, hb_mem, h3, h2, by rw [hP.1]; ring, by rw [hP.2]; ring⟩
            · exact ⟨c, a, b, hc_mem, ha_mem, hb_mem, h3, h1, by rw [hP.1]; ring, by rw [hP.2]; ring⟩
        · rcases lt_or_gt_of_ne hac with h2 | h2
          · exact ⟨b, a, c, hb_mem, ha_mem, hc_mem, h1, h2, by rw [hP.1]; ring, by rw [hP.2]; ring⟩
          · rcases lt_or_gt_of_ne hbc with h3 | h3
            · exact ⟨b, c, a, hb_mem, hc_mem, ha_mem, h3, h2, by rw [hP.1]; ring, by rw [hP.2]; ring⟩
            · exact ⟨c, b, a, hc_mem, hb_mem, ha_mem, h3, h1, by rw [hP.1]; ring, by rw [hP.2]; ring⟩
      rcases hsorted with ⟨x, y, z, hx, hy, hz, hxy, hyz, hP1, hP2⟩
      have hx5 : 5 ≤ x := hq5 x hx
      have hyp : y.Prime := Nat.prime_of_mem_primeFactors hy
      have hzp : z.Prime := Nat.prime_of_mem_primeFactors hz
      have hy7 : 7 ≤ y := by
        have h6 : y ≠ 6 := fun h => by subst h; exact absurd hyp (by decide)
        omega
      have hz11 : 11 ≤ z := by
        have h8 : z ≠ 8 := fun h => by subst h; exact absurd hzp (by decide)
        have h9 : z ≠ 9 := fun h => by subst h; exact absurd hzp (by decide)
        have h10 : z ≠ 10 := fun h => by subst h; exact absurd hzp (by decide)
        omega
      rw [hP1, hP2] at hprod_lt
      have hm1 := hmono_frac 5 x (by omega) hx5
      have hm2 := hmono_frac 7 y (by omega) hy7
      have hm3 := hmono_frac 11 z (by omega) hz11
      -- (4/5)*(6/7)*(10/11) = 48/77 > 34/55
      have h12 : 24 * (x * y) ≤ 35 * ((x - 1) * (y - 1)) := by
        calc 24 * (x * y) = ((5 - 1) * x) * ((7 - 1) * y) := by ring
          _ ≤ (5 * (x - 1)) * (7 * (y - 1)) := Nat.mul_le_mul hm1 hm2
          _ = 35 * ((x - 1) * (y - 1)) := by ring
      have h123 : 240 * (x * y * z) ≤ 385 * ((x - 1) * (y - 1) * (z - 1)) := by
        calc 240 * (x * y * z) = (24 * (x * y)) * ((11 - 1) * z) := by ring
          _ ≤ (35 * ((x - 1) * (y - 1))) * (11 * (z - 1)) := Nat.mul_le_mul h12 hm3
          _ = 385 * ((x - 1) * (y - 1) * (z - 1)) := by ring
      omega
  exact ⟨hcard2, hcard3, hcard4⟩

end MSE1595838Core

private theorem lag_bound_from_euler (n m : ℕ) (hn : 8 < n) (hnm : n < m)
    (htot : (Nat.fib n).totient = (Nat.fib m).totient) :
    (Nat.fib (m - n + 1) : ℝ) < 4 * (1 + 2 * Real.log (2 * (m : ℝ))) := by
  have hstrict : Nat.fib (m - n + 1) * (Nat.fib m).totient < Nat.fib m :=
    (MSE1595838Core.fib_totient_bounds n m hn hnm htot).1
  have hstrictR : (Nat.fib (m - n + 1) : ℝ) * ((Nat.fib m).totient : ℝ) < (Nat.fib m : ℝ) := by
    exact_mod_cast hstrict
  have hFm_pos : 0 < Nat.fib m := Nat.fib_pos.mpr (by omega)
  have htot_pos : (0 : ℝ) < ((Nat.fib m).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hFm_pos
  have heuler : (Nat.fib m : ℝ) ≤
      4 * (1 + 2 * Real.log (2 * (m : ℝ))) * ((Nat.fib m).totient : ℝ) :=
    EulerBound.euler_bound (Nat.fib m) m hFm_pos (by omega) (MSE1595838Core.fib_lt_pow2 m).le
  have hlt : (Nat.fib (m - n + 1) : ℝ) * ((Nat.fib m).totient : ℝ) <
      4 * (1 + 2 * Real.log (2 * (m : ℝ))) * ((Nat.fib m).totient : ℝ) :=
    lt_of_lt_of_le hstrictR heuler
  exact lt_of_mul_lt_mul_right hlt htot_pos.le

/-- Consecutive-index collisions (`m = n + 1`, `8 < n`, with `n + 1` neither prime nor twice a prime):
carries the full Binet/Frobenius primitive-divisor laws on `p`, strict
`55 * (Nat.fib (n + 1)).totient < 34 * Nat.fib (n + 1)`, and prime-factor cardinality lower bounds. -/
def H1 : Prop :=
  ∀ n p : ℕ, 8 < n →
    ¬ (n + 1).Prime →
    (∀ r : ℕ, r.Prime → n + 1 ≠ 2 * r) →
    (p.Prime ∧ p ∣ Nat.fib (n + 1) ∧ ∀ d : ℕ, 0 < d → d < n + 1 → ¬ p ∣ Nat.fib d) →
    5 < p →
    ¬ p ∣ Nat.fib n →
    (p - 1) ∣ (Nat.fib n).totient →
    (p % 5 = 1 ∨ p % 5 = 4 → (n + 1) ∣ (p - 1) ∧ (n + 1) ∣ (Nat.fib n).totient) →
    (p % 5 = 2 ∨ p % 5 = 3 → (n + 1) ∣ (p + 1)) →
    n + 1 ≤ p + 1 →
    55 * (Nat.fib (n + 1)).totient < 34 * Nat.fib (n + 1) →
    2 ≤ (Nat.fib (n + 1)).primeFactors.card →
    (¬ 3 ∣ (n + 1) ∧ 15 ≤ n + 1 → 3 ≤ (Nat.fib (n + 1)).primeFactors.card) →
    (¬ 3 ∣ (n + 1) ∧ ¬ 4 ∣ (n + 1) → 4 ≤ (Nat.fib (n + 1)).primeFactors.card) →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- Non-consecutive collisions (`2 ≤ m - n`, `8 < n`, `n + 2 ≤ m < 2 * n`, with `m` neither prime
nor twice a prime): carries the exponential Markov Euler lag bound
`(Nat.fib (m - n + 1) : ℝ) < 4 * (1 + 2 * Real.log (2 * (m : ℝ)))`, strict
`Nat.fib (m - n + 1) * (Nat.fib m).totient < Nat.fib m`, full primitive-divisor laws on `p`,
and prime-factor cardinality lower bounds. -/
def H2 : Prop :=
  ∀ n m p : ℕ, 8 < n → n + 2 ≤ m → m < 2 * n →
    ¬ m.Prime →
    (∀ r : ℕ, r.Prime → m ≠ 2 * r) →
    (p.Prime ∧ p ∣ Nat.fib m ∧ ∀ d : ℕ, 0 < d → d < m → ¬ p ∣ Nat.fib d) →
    5 < p →
    ¬ p ∣ Nat.fib n →
    (p - 1) ∣ (Nat.fib n).totient →
    (p % 5 = 1 ∨ p % 5 = 4 → m ∣ (p - 1) ∧ m ∣ (Nat.fib n).totient) →
    (p % 5 = 2 ∨ p % 5 = 3 → m ∣ (p + 1)) →
    m ≤ p + 1 →
    Nat.fib (m - n + 1) * (Nat.fib m).totient < Nat.fib m →
    (Nat.fib (m - n + 1) : ℝ) < 4 * (1 + 2 * Real.log (2 * (m : ℝ))) →
    2 ≤ (Nat.fib m).primeFactors.card →
    (¬ 3 ∣ m ∧ 15 ≤ m → 3 ≤ (Nat.fib m).primeFactors.card) →
    (¬ 3 ∣ m ∧ ¬ 4 ∣ m → 4 ≤ (Nat.fib m).primeFactors.card) →
    (Nat.fib n).totient ≠ (Nat.fib m).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n m p hn hnm hm2n hp htot
  by_cases h2n : m = 2 * n
  · exact ⟨2, by omega⟩
  · have hlt2n : m < 2 * n := by omega
    have hnotp : ¬ m.Prime := MSE1595838Core.not_prime_of_totient_eq n m hn hnm htot
    have hnot2p : ∀ r : ℕ, r.Prime → m ≠ 2 * r := fun r hr =>
      MSE1595838Core.not_two_mul_prime_of_totient_eq n m r hn hnm htot hr
    obtain ⟨hp5, hndvd, hdvd_tot, hsplit, hinert, hple⟩ :=
      MSE1595838Core.prim_divisor_laws n m p hn hnm hp htot
    obtain ⟨hadd_lt, hratio⟩ := MSE1595838Core.fib_totient_bounds n m hn hnm htot
    obtain ⟨hc2, hc3, hc4⟩ := MSE1595838Core.primeFactors_card_bounds n m p hn hnm hp htot
    exfalso
    by_cases hconsec : m = n + 1
    · subst hconsec
      exact h1 n p hn hnotp hnot2p hp hp5 hndvd hdvd_tot hsplit hinert hple
        hratio hc2 hc3 hc4 htot
    · have hgap2 : n + 2 ≤ m := by omega
      have hlag := lag_bound_from_euler n m hn hnm htot
      exact h2 n m p hn hgap2 hlt2n hnotp hnot2p hp hp5 hndvd hdvd_tot hsplit hinert hple
        hadd_lt hlag hc2 hc3 hc4 htot

theorem exact_equivalence :
    (H1 ∧ H2) ↔ OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1.H2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro hmain
    constructor
    · intro n p hn _ _ hp _ _ _ _ _ _ _ _ _ _ htot
      have hdvd := hmain n (n + 1) p hn (by omega) (by omega) hp htot
      have h1 : n ∣ 1 := (Nat.dvd_add_right (dvd_refl n)).mp hdvd
      have := Nat.le_of_dvd (by omega) h1
      omega
    · intro n m p hn hgap2 hlt2n _ _ hp _ _ _ _ _ _ _ _ _ _ _ htot
      have hdvd := hmain n m p hn (by omega) (by omega) hp htot
      rcases hdvd with ⟨k, rfl⟩
      have hk1 : 1 < k := by nlinarith
      have hk2 : k < 2 := by nlinarith
      omega

end OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1
