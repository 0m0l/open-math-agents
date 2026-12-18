import OMAReductions.R_wp_lenstra_pomerance_wagstaff_conjecture_R1
import Mathlib

/-!
For prime exponents p ≥ 64, write M = 2^p − 1. Sieve M by primes q
with (p*q)^2 < M. A composite survivor is exactly a product q*s of two primes
with q ≤ s ≤ p^2*q. Both factors are 1 modulo 2p. The exponent 67 is a
certified example. Smaller exponents are counted directly.

At dyadic cutoffs the two open estimates concern the sieve discrepancy from
(e^γ/log 2) times the sum of (log p)/p, and the frequency of these balanced
semiprimes. The calibration of the weighted sum follows from the factorial
identity for the von Mangoldt function and Chebyshev bounds. Monotonicity
interpolates between dyadic cutoffs. These steps do not establish either estimate.
-/

namespace OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1

namespace Sieve

theorem prime_passes (p M : ℕ) (hp : 1 ≤ p) (hM : M.Prime) :
    M ≤ (p * M.minFac)^2 := by
  rw [hM.minFac_eq]
  have hle : M ≤ p * M := by
    simpa using Nat.mul_le_mul_right M hp
  have hs : M ≤ M^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_right M hM.one_lt.le
  exact hs.trans (pow_le_pow_left' hle 2)

theorem composite_passes_iff (p M : ℕ) (hlarge : p^6 < M) (hM : 2 ≤ M)
    (hcomp : ¬ M.Prime) :
    M ≤ (p * M.minFac)^2 ↔
      ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ q ≤ s ∧ q * s = M ∧ s ≤ p^2 * q := by
  constructor
  · intro hpass
    let q := M.minFac
    let s := M / q
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqs : q ≤ s := Nat.minFac_le_div (by omega) hcomp
    have hmul : q * s = M := Nat.mul_div_cancel' (Nat.minFac_dvd M)
    have hqpos := hq.pos
    have hbound : s ≤ p^2 * q := by
      have hscaled : q * s ≤ q * (p^2 * q) := by
        calc
          q * s = M := hmul
          _ ≤ (p * q)^2 := hpass
          _ = q * (p^2 * q) := by ring
      exact Nat.le_of_mul_le_mul_left hscaled hqpos
    have hs : s.Prime := by
      by_contra hsn
      have hr : s.minFac.Prime := Nat.minFac_prime (by have := hq.two_le; omega)
      have hrM : s.minFac ∣ M := (Nat.minFac_dvd s).trans (by
        rw [← hmul, mul_comm]
        exact dvd_mul_right s q)
      have hqr : q ≤ s.minFac := Nat.minFac_le_of_dvd hr.two_le hrM
      have hrs : s.minFac ≤ s / s.minFac :=
        Nat.minFac_le_div (by omega) hsn
      have hsq : q * q ≤ s := calc
        q * q ≤ s.minFac * (s / s.minFac) := Nat.mul_le_mul hqr (hqr.trans hrs)
        _ = s := Nat.mul_div_cancel' (Nat.minFac_dvd s)
      have hqle : q ≤ p^2 := Nat.le_of_mul_le_mul_left
        (hsq.trans (hbound.trans_eq (mul_comm _ _))) hqpos
      have hle : M ≤ p^6 := calc
        M = q * s := hmul.symm
        _ ≤ p^2 * (p^2 * p^2) := Nat.mul_le_mul hqle
          (hbound.trans (Nat.mul_le_mul_left (p^2) hqle))
        _ = p^6 := by ring
      omega
    exact ⟨q, s, hq, hs, hqs, hmul, hbound⟩
  · rintro ⟨q, s, hq, hs, hqs, rfl, hbound⟩
    have hmin : (q * s).minFac = q := by
      have hr : (q * s).minFac.Prime := Nat.minFac_prime (by
        have := Nat.mul_le_mul hq.two_le hs.two_le
        omega)
      apply le_antisymm (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q s))
      rcases hr.dvd_mul.mp (Nat.minFac_dvd (q * s)) with hd | hd
      · have heq : (q * s).minFac = q := (Nat.dvd_prime hq).mp hd |>.resolve_left hr.ne_one
        exact heq.ge
      · have heq : (q * s).minFac = s := (Nat.dvd_prime hs).mp hd |>.resolve_left hr.ne_one
        simpa [heq] using hqs
    rw [hmin]
    calc
      q * s ≤ q * (p^2 * q) := Nat.mul_le_mul_left q hbound
      _ = (p * q)^2 := by ring

theorem sixth_pow_lt_mersenne (p : ℕ) (hp : 64 ≤ p) : p^6 < mersenne p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num [mersenne]
  | succ p hp ih =>
    have hbase : 9 * (p + 1) ≤ 10 * p := by omega
    have hpow := pow_le_pow_left' hbase 6
    rw [mul_pow, mul_pow] at hpow
    norm_num at hpow
    have hstep : (p + 1)^6 ≤ 2 * p^6 := by omega
    calc
      (p + 1)^6 ≤ 2 * p^6 := hstep
      _ < mersenne (p + 1) := by
        have hm : mersenne (p + 1) = 2^p * 2 - 1 := by
          rw [mersenne, pow_succ]
        rw [hm]
        rw [mersenne] at ih
        generalize p^6 = x at ih ⊢
        omega

end Sieve

namespace Sieve

open scoped Classical

private theorem extra_not_prime {p q s : ℕ} (hq : q.Prime) (hs : s.Prime)
    (hmul : mersenne p = q * s) : ¬ (mersenne p).Prime := by
  rw [hmul]
  apply Nat.not_prime_of_dvd_of_ne (dvd_mul_right q s) hq.ne_one
  exact ((by simpa using Nat.mul_lt_mul_of_pos_left hs.one_lt hq.pos) :
    q < q * s).ne

private theorem passes_all_iff (p : ℕ) (hM : 2 ≤ mersenne p) :
    (∀ q : ℕ, q.Prime → q ∣ mersenne p → mersenne p ≤ (p * q)^2) ↔
      mersenne p ≤ (p * (mersenne p).minFac)^2 := by
  constructor
  · intro h
    exact h _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  · intro h q hq hd
    have hmin := Nat.minFac_le_of_dvd hq.two_le hd
    exact h.trans (pow_le_pow_left' (Nat.mul_le_mul_left p hmin) 2)

private theorem survivor_iff (p : ℕ) :
    (p.Prime ∧ ((p < 64 ∧ (mersenne p).Prime) ∨
      (64 ≤ p ∧ ∀ q : ℕ, q.Prime → q ∣ mersenne p → mersenne p ≤ (p * q)^2))) ↔
    ((mersenne p).Prime ∨ (64 ≤ p ∧ p.Prime ∧ ∃ q s : ℕ,
      q.Prime ∧ s.Prime ∧ q ≤ s ∧ mersenne p = q * s ∧ s ≤ p^2 * q)) := by
  constructor
  · rintro ⟨hp, hsmall | ⟨h64, hpass⟩⟩
    · exact Or.inl hsmall.2
    · by_cases hprime : (mersenne p).Prime
      · exact Or.inl hprime
      · have hlarge := sixth_pow_lt_mersenne p h64
        have hM : 2 ≤ mersenne p := (one_lt_mersenne.mpr hp.one_lt)
        obtain ⟨q, s, hq, hs, hqs, hmul, hbound⟩ :=
          (composite_passes_iff p _ hlarge hM hprime).mp ((passes_all_iff p hM).mp hpass)
        exact Or.inr ⟨h64, hp, q, s, hq, hs, hqs, hmul.symm, hbound⟩
  · rintro (hprime | ⟨h64, hp, q, s, hq, hs, hqs, hmul, hbound⟩)
    · have hp := hprime.of_mersenne
      refine ⟨hp, ?_⟩
      by_cases h64 : 64 ≤ p
      · exact Or.inr ⟨h64, (passes_all_iff p hprime.two_le).mpr
          (prime_passes p _ hp.one_lt.le hprime)⟩
      · exact Or.inl ⟨by omega, hprime⟩
    · have hlarge := sixth_pow_lt_mersenne p h64
      have hM : 2 ≤ mersenne p := one_lt_mersenne.mpr hp.one_lt
      exact ⟨hp, Or.inr ⟨h64, (passes_all_iff p hM).mpr
        ((composite_passes_iff p _ hlarge hM (extra_not_prime hq hs hmul)).mpr
          ⟨q, s, hq, hs, hqs, hmul.symm, hbound⟩)⟩⟩

theorem survivor_count_eq (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)).card +
      ((Finset.range (N + 1)).filter (fun p => 64 ≤ p ∧ p.Prime ∧ ∃ q s : ℕ,
        q.Prime ∧ s.Prime ∧ q ≤ s ∧ mersenne p = q * s ∧ s ≤ p^2 * q)).card =
      ((Finset.range (N + 1)).filter (fun p => p.Prime ∧
        ((p < 64 ∧ (mersenne p).Prime) ∨ (64 ≤ p ∧
          ∀ q : ℕ, q.Prime → q ∣ mersenne p → mersenne p ≤ (p * q)^2)))).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    rw [survivor_iff, and_or_left]
  · refine Finset.disjoint_left.mpr ?_
    intro p hp hExtra
    have hm := (Finset.mem_filter.mp hp).2
    obtain ⟨_, _, q, s, hq, hs, _, hmul, _⟩ := (Finset.mem_filter.mp hExtra).2
    exact extra_not_prime hq hs hmul hm

end Sieve

namespace LPW

theorem primeFactor_orderOf_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ mersenne p) : orderOf (2 : ZMod q) = p := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (mersenne p) q).2 hd
  have hcast := congrArg (fun n : ℕ => (n : ZMod q)) (succ_mersenne p)
  push_cast at hcast
  rw [hz, zero_add] at hcast
  apply orderOf_eq_prime hcast.symm
  intro h
  have he : (1 : ZMod q) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using h
  exact one_ne_zero (add_left_cancel he)

theorem two_mul_dvd_primeFactor_sub_one {p q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hq : q.Prime) (hd : q ∣ mersenne p) : 2 * p ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have ho := primeFactor_orderOf_two hp hq hd
  have hpow := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ho)
  have hnz : (2 : ZMod q) ≠ 0 := by
    intro he
    rw [he, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro he
    have hz := (ZMod.natCast_eq_zero_iff 2 q).2 (by simp [he])
    exact hnz (by simpa using hz)
  have hpD := ZMod.orderOf_dvd_card_sub_one hnz
  rw [ho] at hpD
  exact hodd.coprime_two_left.mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (hq.even_sub_one hq2)) hpD

theorem primeFactor_eq_two_mul_add_one {p q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hq : q.Prime) (hd : q ∣ mersenne p) : ∃ k : ℕ, q = 2 * p * k + 1 := by
  obtain ⟨k, hk⟩ := two_mul_dvd_primeFactor_sub_one hp hodd hq hd
  exact ⟨k, (Nat.sub_add_cancel hq.one_lt.le).symm.trans (congrArg (· + 1) hk)⟩

theorem primeFactors_eq_two_mul_add_one {p q s : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hq : q.Prime) (hs : s.Prime) (hd : mersenne p = q * s) :
    ∃ k l : ℕ, q = 2 * p * k + 1 ∧ s = 2 * p * l + 1 := by
  obtain ⟨k, hk⟩ := primeFactor_eq_two_mul_add_one hp hodd hq (hd ▸ dvd_mul_right q s)
  obtain ⟨l, hl⟩ := primeFactor_eq_two_mul_add_one hp hodd hs (hd ▸ dvd_mul_left s q)
  exact ⟨k, l, hk, hl⟩

end LPW

namespace LPW

private theorem binary_pow {M : Type*} [Monoid M] (k : ℕ) (a : M) :
    npowBinRec k a = a ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem certify_prime (n a : ℕ) (fs : List ℕ)
    (hprod : fs.prod = n - 1) (hp : ∀ q ∈ fs, Nat.Prime q)
    (hpow : npowBinRec (n - 1) (a : ZMod n) = 1)
    (hproper : ∀ q ∈ fs, npowBinRec ((n - 1) / q) (a : ZMod n) ≠ 1) :
    Nat.Prime n := by
  apply lucas_primality n (a : ZMod n) (by simpa only [binary_pow] using hpow)
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨f, hf, hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp hdiv
  simpa only [binary_pow] using hproper _ hf

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem prime_first_factor : Nat.Prime 193707721 := by
  refine certify_prime _ 59 [2, 2, 2, 3, 3, 3, 5, 67, 2677]
    (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem prime_second_factor : Nat.Prime 761838257287 := by
  refine certify_prime _ 3 [2, 3, 3, 29, 67, 2551, 8539]
    (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mersenne67_semiprime_bounded :
    Nat.Prime 67 ∧
    mersenne 67 = 193707721 * 761838257287 ∧
    Nat.Prime 193707721 ∧ Nat.Prime 761838257287 ∧
    193707721 < 761838257287 ∧ 761838257287 ≤ 67 ^ 2 * 193707721 :=
  ⟨by decide, by decide, prime_first_factor, prime_second_factor, by decide, by decide⟩

end LPW

open Finset
open scoped ArithmeticFunction

namespace WeightedPrimes

private theorem log_factorial_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ j ∈ range N, Real.log ((j : ℝ) + 1) := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Real.log_prod (by
    intro j hj
    positivity)]
  simp only [Nat.cast_add, Nat.cast_one]

theorem log_factorial_eq_vonMangoldt (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ k ∈ Icc 1 N, Λ k * ((N / k : ℕ) : ℝ) := by
  rw [log_factorial_sum]
  calc
    _ = ∑ j ∈ range N, ∑ k ∈ Icc 1 N, if k ∣ j + 1 then Λ k else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; rfl]
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      congr 1
      ext k
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        have hk : k ≤ j + 1 := Nat.le_of_dvd (by omega) hd
        have hp : 0 < k := Nat.pos_of_dvd_of_pos hd (by omega)
        have hj' := mem_range.mp hj
        exact ⟨⟨by omega, by omega⟩, hd⟩
      · exact fun h ↦ ⟨h.2, by omega⟩
    _ = ∑ k ∈ Icc 1 N, Λ k * ((N / k : ℕ) : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples, mul_comm]

theorem mertens_vonMangoldt (N : ℕ) (hN : 2 ≤ N) :
    |(∑ k ∈ Icc 1 N, Λ k / (k : ℝ)) - Real.log N| ≤ Real.log 4 + 4 := by
  let S : ℝ := ∑ k ∈ Icc 1 N, Λ k / (k : ℝ)
  let L : ℝ := Real.log (N.factorial : ℝ)
  let P : ℝ := ∑ k ∈ Icc 1 N, Λ k
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : L = ∑ k ∈ Icc 1 N, Λ k * ((N / k : ℕ) : ℝ) :=
    log_factorial_eq_vonMangoldt N
  have hNS : (N : ℝ) * S = ∑ k ∈ Icc 1 N, Λ k * ((N : ℝ) / k) := by
    unfold S
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    simp only [div_eq_mul_inv]
    ring
  have hLP : L ≤ (N : ℝ) * S := by
    rw [hL, hNS]
    exact sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have hSP : (N : ℝ) * S ≤ L + P := by
    rw [hL, hNS]
    unfold P
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    have hb := Nat.lt_floor_add_one ((N : ℝ) / (k : ℝ))
    rw [Nat.floor_div_eq_div] at hb
    simpa only [mul_add, mul_one] using
      mul_le_mul_of_nonneg_left hb.le ArithmeticFunction.vonMangoldt_nonneg
  have hUpper : L ≤ (N : ℝ) * Real.log N := by
    unfold L
    rw [log_factorial_sum]
    calc
      _ ≤ ∑ j ∈ range N, Real.log (N : ℝ) := by
        apply sum_le_sum
        intro j hj
        have hj' : j + 1 ≤ N := by have := mem_range.mp hj; omega
        apply Real.log_le_log (by positivity)
        exact_mod_cast hj'
      _ = _ := by simp [nsmul_eq_mul]
  have hLower : (N : ℝ) * Real.log N - N ≤ L := by
    have hs := Stirling.le_log_factorial_stirling (n := N) (by omega)
    have hnlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hpilog : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    change _ ≤ Real.log (N.factorial : ℝ)
    linarith
  have hPsi : P ≤ (Real.log 4 + 4) * N := by
    have hI : Ioc 0 N = Icc 1 N := by ext k; simp only [mem_Ioc, mem_Icc]; omega
    simpa [Chebyshev.psi, Nat.floor_natCast, hI, P] using
      Chebyshev.psi_le_const_mul_self hNreal.le
  change |S - Real.log (N : ℝ)| ≤ _
  rw [abs_le]
  constructor
  · have hh : (N : ℝ) * (Real.log N - 1) ≤ N * S := by
      rw [mul_sub, mul_one]
      exact hLower.trans hLP
    have h₁ := le_of_mul_le_mul_left hh hNreal
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  · have hh : (N : ℝ) * (S - Real.log N) ≤ N * (Real.log 4 + 4) := by
      rw [mul_sub, mul_comm (N : ℝ)]
      linarith
    exact le_of_mul_le_mul_left hh hNreal


end WeightedPrimes

open Finset ArithmeticFunction

namespace WeightedPrimes

private theorem sum_Icc_one_succ (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Icc 1 (n + 1), f k) = (∑ k ∈ Icc 1 n, f k) + f (n + 1) := by
  have heq : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [heq, sum_insert (by simp), add_comm]

private theorem prefix_div_bound (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, (∑ k ∈ Icc 1 n, a k) ≤ C * Real.sqrt n) :
    ∃ B : ℝ, ∀ n : ℕ, (∑ k ∈ Icc 1 n, a k / k) ≤ B := by
  let A (n : ℕ) := ∑ k ∈ Icc 1 n, a k
  let g (n : ℕ) := 1 / (n : ℝ) ^ (3 / 2 : ℝ)
  have hg : Summable g := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hg0 (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  have hterm (n : ℕ) : A n / n ≤ C := by
    cases n with
    | zero => simpa using hC
    | succ n =>
      have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hn' : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      rw [div_le_iff₀ hn]
      exact (ha _).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_self_iff.mpr (Or.inr hn')) hC)
  have hstep (n : ℕ) : A n / n - A n / (n + 1 : ℕ) ≤ C * g n := by
    cases n with
    | zero => simp [A, g, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    | succ n =>
      let x : ℝ := (n + 1 : ℕ)
      have hx : 0 < x := by dsimp [x]; positivity
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
      have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
      have hpow : x ^ (3 / 2 : ℝ) = Real.sqrt x * x := by
        conv_rhs => rw [Real.sqrt_eq_rpow]; arg 2; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx]
        norm_num
      change A (n + 1) / x - A (n + 1) / (↑(n + 1 + 1 : ℕ) : ℝ) ≤
        C * (1 / x ^ (3 / 2 : ℝ))
      push_cast
      rw [show (n : ℝ) + 1 = x by simp [x]]
      rw [hpow]
      have hx1 : 0 < x + 1 := by positivity
      have hinv : 0 ≤ 1 / x - 1 / (x + 1) := by
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hx (by linarith))
      calc
        _ = A (n + 1) * (1 / x - 1 / (x + 1)) := by ring
        _ ≤ (C * Real.sqrt x) * (1 / x - 1 / (x + 1)) :=
          mul_le_mul_of_nonneg_right (ha _) hinv
        _ ≤ C * (1 / (Real.sqrt x * x)) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hC
          have hdiff : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
            field_simp
            ring
          rw [hdiff]
          rw [mul_one_div, div_le_div_iff₀ (mul_pos hx hx1) (mul_pos hs hx), one_mul]
          calc
            Real.sqrt x * (Real.sqrt x * x) = x * x := by
              rw [← mul_assoc, ← sq, hs2]
            _ ≤ x * (x + 1) := by gcongr; linarith
  have hind (n : ℕ) :
      (∑ k ∈ Icc 1 n, a k / k) ≤ A n / n + C * ∑ j ∈ range n, g j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show A (n + 1) = A n + a (n + 1) from sum_Icc_one_succ a n,
        sum_Icc_one_succ, sum_range_succ, add_div, mul_add]
      linarith [hstep n]
  refine ⟨C + C * ∑' j, g j, fun n => (hind n).trans ?_⟩
  exact add_le_add (hterm n) (mul_le_mul_of_nonneg_left
    (hg.sum_le_tsum (range n) (fun i _ => hg0 i)) hC)

theorem vonMangoldt_div_sub_prime_sum_bounded :
    ∃ B : ℝ, ∀ N : ℕ,
      0 ≤ (∑ k ∈ Icc 1 N, vonMangoldt k / k) -
        (∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p / p) ∧
      (∑ k ∈ Icc 1 N, vonMangoldt k / k) -
        (∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p / p) ≤ B := by
  let a (n : ℕ) := if n.Prime then 0 else vonMangoldt n
  have hA (N : ℕ) : (∑ k ∈ Icc 1 N, a k) =
      Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    have hI : Ioc 0 N = Icc 1 N := by
      ext k
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [hI]
    apply sum_congr rfl
    intro k _
    by_cases hp : k.Prime <;> simp [a, hp]
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨B, hB⟩ := prefix_div_bound a (max C 0) (le_max_right _ _)
    (fun n => (hA n).trans_le ((hC n).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.sqrt_nonneg _))))
  refine ⟨B, fun N => ?_⟩
  have hEq : (∑ k ∈ Icc 1 N, vonMangoldt k / k) -
      (∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p / p) =
      ∑ k ∈ Icc 1 N, a k / k := by
    rw [sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    by_cases hp : k.Prime <;> simp [a, hp, vonMangoldt_apply_prime]
  rw [hEq]
  refine ⟨sum_nonneg (fun k _ => div_nonneg ?_ (Nat.cast_nonneg k)), hB N⟩
  by_cases hp : k.Prime <;> simp [a, hp, vonMangoldt_nonneg]

end WeightedPrimes

open Finset Filter
open scoped Topology

namespace WeightedPrimes

theorem tendsto_dyadic_prime_log_sum :
    Tendsto (fun j : ℕ =>
      (∑ p ∈ ((Icc 1 (2 ^ j)).filter Nat.Prime), Real.log (p : ℝ) / p) / (j : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  obtain ⟨B, hB⟩ := vonMangoldt_div_sub_prime_sum_bounded
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4 + 4 + B))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hpow : 2 ≤ (2 : ℕ) ^ j := by
    simpa using (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hj)
  have hlog : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hM := mertens_vonMangoldt (2 ^ j) hpow
  have hP := hB (2 ^ j)
  rw [hlog, abs_le] at hM
  rw [Real.norm_eq_abs, ← mul_div_cancel_right₀ (Real.log 2) hjpos.ne',
    ← sub_div, abs_div, abs_of_pos hjpos]
  apply (div_le_div_iff_of_pos_right hjpos).2
  rw [abs_le]
  constructor
  · linarith [hM.1, hP.2]
  · linarith [hM.2, hP.1, hP.2]

theorem tendsto_dyadic_calibration :
    Tendsto (fun j : ℕ =>
      ((Real.exp Real.eulerMascheroniConstant / Real.log 2) *
        (∑ p ∈ ((Icc 1 (2 ^ j)).filter Nat.Prime), Real.log (p : ℝ) / p)) / (j : ℝ))
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simpa only [mul_div_assoc, div_mul_cancel₀ _ hlog] using
    (tendsto_const_nhds (x := Real.exp Real.eulerMascheroniConstant / Real.log 2)).mul
      tendsto_dyadic_prime_log_sum


end WeightedPrimes

open Filter
open scoped Topology

/-- A monotone nonnegative sequence with logarithmic growth on powers of two has
the same base-two logarithmic growth along all natural numbers. -/
theorem lpw_tendsto_div_logb_of_dyadic (A : ℕ → ℝ) {L : ℝ}
    (hA : Monotone A) (hA0 : ∀ n, 0 ≤ A n)
    (h : Tendsto (fun j : ℕ => A (2 ^ j) / (j : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => A n / Real.logb 2 n) atTop (𝓝 L) := by
  let j : ℕ → ℕ := Nat.log 2
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨2 ^ k, ?_⟩
    intro n hn
    have hn0 : n ≠ 0 := (lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) hn).ne'
    exact (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) hn0).2 hn
  have hsucc : Tendsto (fun n => j n + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hj
  have hjR : Tendsto (fun n => (j n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hj
  have hsuccR : Tendsto (fun n => (j n : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop.comp hsucc : Tendsto (fun n => ((j n + 1 : ℕ) : ℝ)) atTop atTop)
  have hlow : Tendsto (fun n => A (2 ^ j n) / (j n : ℝ) *
      (1 - ((j n : ℝ) + 1)⁻¹)) atTop (𝓝 L) := by
    simpa only [Function.comp_apply, sub_zero, mul_one] using
      (h.comp hj).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hsuccR))
  have hupp : Tendsto (fun n => A (2 ^ (j n + 1)) / ((j n : ℝ) + 1) *
      (1 + (j n : ℝ)⁻¹)) atTop (𝓝 L) := by
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_zero, mul_one] using
      (h.comp hsucc).mul ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hjR))
  have hbounds : ∀ᶠ n in atTop, 0 < (j n : ℝ) ∧
      (j n : ℝ) ≤ Real.logb 2 n ∧ Real.logb 2 n ≤ (j n : ℝ) + 1 ∧
      2 ^ j n ≤ n ∧ n ≤ 2 ^ (j n + 1) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn0 : n ≠ 0 := by omega
    have hpow := Nat.pow_log_le_self 2 hn0
    have hnext := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n).le
    have hj1 : 1 ≤ j n := (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) hn0).2 (by simpa using hn)
    have hlogpow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
      rw [Real.logb_pow]
      have htwo : Real.logb 2 2 = 1 := div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
      rw [htwo, mul_one]
    refine ⟨by exact_mod_cast hj1, ?_, ?_, hpow, hnext⟩
    · rw [← hlogpow]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hpow)
    · calc
        Real.logb 2 n ≤ Real.logb 2 ((2 : ℝ) ^ (j n + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hnext)
        _ = (j n : ℝ) + 1 := by rw [hlogpow, Nat.cast_add, Nat.cast_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hbounds] with n ⟨hjpos, hlo, hhi, hpow, _⟩
    have hjplus : 0 < (j n : ℝ) + 1 := by positivity
    have heq : A (2 ^ j n) / (j n : ℝ) * (1 - ((j n : ℝ) + 1)⁻¹) =
        A (2 ^ j n) / ((j n : ℝ) + 1) := by
      field_simp
      ring
    rw [heq]
    exact (div_le_div_of_nonneg_left (hA0 _) (hjpos.trans_le hlo) hhi).trans
      (div_le_div_of_nonneg_right (hA hpow) (hjpos.trans_le hlo).le)
  · filter_upwards [hbounds] with n ⟨hjpos, hlo, _, _, hnext⟩
    have hjplus : 0 < (j n : ℝ) + 1 := by positivity
    have heq : A (2 ^ (j n + 1)) / ((j n : ℝ) + 1) * (1 + (j n : ℝ)⁻¹) =
        A (2 ^ (j n + 1)) / (j n : ℝ) := by
      field_simp
    rw [heq]
    exact (div_le_div_of_nonneg_right (hA hnext) (hjpos.trans_le hlo).le).trans
      (div_le_div_of_nonneg_left (hA0 _) hjpos hlo)

open Filter Topology
open scoped Classical

/-- At dyadic exponent cutoffs, the truncated sieve has the expected weighted count
up to an error sublinear in the number of dyadic intervals. -/
def H1 : Prop :=
  let S := fun N : ℕ => (((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ ((p < 64 ∧ (mersenne p).Prime) ∨ (64 ≤ p ∧
        ∀ q : ℕ, q.Prime → q ∣ mersenne p → mersenne p ≤ (p * q)^2)))).card : ℝ)
  let W := fun N : ℕ => (Real.exp Real.eulerMascheroniConstant / Real.log 2) *
        (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / p)
  Tendsto (fun j : ℕ => (S (2^j) - W (2^j)) / (j : ℝ)) atTop (𝓝 0)

/-- The number of prime exponents with a balanced pair of prime factors in the
specified residue class is sublinear in the number of dyadic intervals. -/
def H2 : Prop :=
  let E := fun N : ℕ => (((Finset.range (N + 1)).filter (fun p : ℕ => 64 ≤ p ∧ p.Prime ∧ ∃ k l : ℕ,
        let q := 2*p*k + 1
        let s := 2*p*l + 1
        q.Prime ∧ s.Prime ∧ q ≤ s ∧ mersenne p = q*s ∧ s ≤ p^2*q)).card : ℝ)
  Tendsto (fun j : ℕ => E (2^j) / (j : ℝ)) atTop (𝓝 0)

private theorem balanced_filter (N : ℕ) :
    (Finset.range (N + 1)).filter (fun p : ℕ => 64 ≤ p ∧ p.Prime ∧ ∃ q s : ℕ,
        q.Prime ∧ s.Prime ∧ q ≤ s ∧ mersenne p = q*s ∧ s ≤ p^2*q) =
    (Finset.range (N + 1)).filter (fun p : ℕ => 64 ≤ p ∧ p.Prime ∧ ∃ k l : ℕ,
        let q := 2*p*k + 1
        let s := 2*p*l + 1
        q.Prime ∧ s.Prime ∧ q ≤ s ∧ mersenne p = q*s ∧ s ≤ p^2*q) := by
  apply Finset.filter_congr
  intro p _
  constructor
  · rintro ⟨h64, hp, q, s, hq, hs, hle, he, hb⟩
    have hodd := hp.odd_of_ne_two (by omega)
    obtain ⟨k, l, hk, hl⟩ := LPW.primeFactors_eq_two_mul_add_one hp hodd hq hs he
    exact ⟨h64, hp, k, l, hk ▸ hq, hl ▸ hs, hk ▸ hl ▸ hle, hk ▸ hl ▸ he, hk ▸ hl ▸ hb⟩
  · rintro ⟨h64, hp, k, l, hq, hs, hle, he, hb⟩
    exact ⟨h64, hp, _, _, hq, hs, hle, he, hb⟩

theorem main : H1 → H2 → OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1.H2 := by
  intro h1 h2
  let P := fun N : ℕ => (((Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ)
  let S := fun N : ℕ => (((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ ((p < 64 ∧ (mersenne p).Prime) ∨ (64 ≤ p ∧
        ∀ q : ℕ, q.Prime → q ∣ mersenne p → mersenne p ≤ (p * q)^2)))).card : ℝ)
  let E := fun N : ℕ => (((Finset.range (N + 1)).filter (fun p : ℕ => 64 ≤ p ∧ p.Prime ∧ ∃ k l : ℕ,
        let q := 2*p*k + 1
        let s := 2*p*l + 1
        q.Prime ∧ s.Prime ∧ q ≤ s ∧ mersenne p = q*s ∧ s ≤ p^2*q)).card : ℝ)
  let W := fun N : ℕ => (Real.exp Real.eulerMascheroniConstant / Real.log 2) *
        (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / p)
  change Tendsto (fun j : ℕ => (S (2^j) - W (2^j)) / (j : ℝ)) atTop (𝓝 0) at h1
  change Tendsto (fun j : ℕ => E (2^j) / (j : ℝ)) atTop (𝓝 0) at h2
  have hcount (N : ℕ) : P N + E N = S N := by
    have h := Sieve.survivor_count_eq N
    rw [balanced_filter] at h
    dsimp only [P, E, S]
    exact_mod_cast h
  have hw : Tendsto (fun j : ℕ => W (2^j) / (j : ℝ)) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) := WeightedPrimes.tendsto_dyadic_calibration
  have hdy : Tendsto (fun j : ℕ => P (2^j) / (j : ℝ)) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
    have h := (h1.add hw).sub h2
    simp only [zero_add, sub_zero] at h
    apply h.congr
    intro j
    rw [← add_div, ← sub_div, ← hcount]
    ring
  have hmono : Monotone P := by
    intro a b hab
    dsimp only [P]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (fun p => (mersenne p).Prime)
      (Finset.range_mono (Nat.succ_le_succ hab)))
  have hnonneg (N : ℕ) : 0 ≤ P N := by dsimp [P]; positivity
  exact lpw_tendsto_div_logb_of_dyadic P hmono hnonneg hdy

end OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1
