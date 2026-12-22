import OMAStatements.S_oeis_a101292
import Mathlib
/-
# Reduction of OEIS A101292 (Fibonacci factoriangular numbers)

Target: `Set.range a ∩ Set.range Nat.fib = {1, 2, 5, 34}` with `a n = n! + (1 + 2 + ... + n)`.

The split follows C. A. Gómez Ruiz and F. Luca, *Fibonacci factoriangular numbers*,
Indag. Math. 28 (2017) 796-804. Everything elementary is proved in this file:

* the closed form `a n = n! + n (n + 1) / 2`;
* the four hits `a 0 = F 1`, `a 1 = F 3`, `a 2 = F 5`, `a 4 = F 9`;
* `a n` is not a Fibonacci number for `n = 3` and for every `5 ≤ n ≤ 100`
  (each value lies strictly between two consecutive Fibonacci numbers, checked by evaluation).

What is left is exactly the two non-elementary steps of the paper:

* `H1` (Lemma 1 of the paper): a solution of `F m = n! + n (n + 1) / 2` with `n ≥ 101` has
  `n < 1.4 · 10^8`. The paper proves it with the Bugeaud–Laurent upper bound for p-adic linear
  forms in two logarithms at a prime above 2, applied to `α^m - z` where `α` is the golden ratio
  and `z` a root of `z^2 - √5 · n (n + 1) / 2 · z - ε`, against `ord_2 (n!) > 3 n / 4`.
* `H2` (Section 5 of the paper): there is no solution with `101 ≤ n < 1.4 · 10^8`. The paper
  checks it by computer: last 20 digits for `n ≤ 2.8 · 10^5`, and a Legendre-symbol sieve modulo
  primes `p ≡ 1 (mod 5)` with `p - 1 ∣ 2^4 · 3^2 · 5^2 · 7 · 11` followed by a digit check above that.
-/

namespace OMA.R_oeis_a101292_R1

/-- Gauss: twice the sum `1 + 2 + ... + n` is `n (n + 1)`. -/
theorem two_mul_sum_Icc (n : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega), mul_add, ih]
    ring

/-- Closed form of the factoriangular numbers. -/
theorem a_eq (n : ℕ) : OMA.S_oeis_a101292.a n = n.factorial + n * (n + 1) / 2 := by
  have h := two_mul_sum_Icc n
  unfold OMA.S_oeis_a101292.a
  omega

/-- A number strictly between two consecutive Fibonacci numbers is not a Fibonacci number. -/
theorem not_fib_of_between {x k : ℕ} (h1 : Nat.fib k < x) (h2 : x < Nat.fib (k + 1)) (m : ℕ) :
    ¬ Nat.fib m = x := by
  intro hm
  subst hm
  rcases Nat.lt_or_ge k m with h | h
  · exact absurd (Nat.fib_mono (Nat.succ_le_of_lt h)) (not_le.mpr h2)
  · exact absurd (Nat.fib_mono h) (not_le.mpr h1)

-- Every solution of `F m = n! + n (n + 1) / 2` has `n ∈ {0, 1, 2, 4}`.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fib_eq_cases
    (h1 : ∀ n m : ℕ, 101 ≤ n → Nat.fib m = n.factorial + n * (n + 1) / 2 → n < 140000000)
    (h2 : ∀ n m : ℕ, 101 ≤ n → n < 140000000 → ¬ Nat.fib m = n.factorial + n * (n + 1) / 2)
    (n m : ℕ)
    (hm : Nat.fib m = n.factorial + n * (n + 1) / 2) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 := by
  by_cases hn : n ≤ 100
  · interval_cases n
    · decide
    · decide
    · decide
    · exact absurd hm (not_fib_of_between (k := 6) (by decide +kernel) (by decide +kernel) m)
    · decide
    · exact absurd hm (not_fib_of_between (k := 11) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 15) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 19) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 23) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 28) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 33) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 38) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 43) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 48) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 54) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 59) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 65) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 71) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 77) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 83) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 89) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 95) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 102) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 108) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 115) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 122) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 128) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 135) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 142) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 149) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 156) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 163) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 171) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 178) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 185) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 193) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 200) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 208) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 215) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 223) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 230) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 238) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 246) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 254) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 262) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 270) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 277) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 285) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 294) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 302) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 310) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 318) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 326) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 334) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 343) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 351) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 359) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 368) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 376) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 385) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 393) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 402) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 410) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 419) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 428) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 436) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 445) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 454) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 462) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 471) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 480) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 489) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 498) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 507) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 516) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 525) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 534) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 543) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 552) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 561) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 570) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 579) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 588) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 597) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 607) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 616) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 625) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 634) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 644) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 653) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 662) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 672) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 681) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 691) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 700) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 709) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 719) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 728) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 738) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 747) (by decide +kernel) (by decide +kernel) m)
    · exact absurd hm (not_fib_of_between (k := 757) (by decide +kernel) (by decide +kernel) m)
  · exact absurd hm (h2 n m (by omega) (h1 n m (by omega) hm))

/-- Analytic step (Gómez Ruiz–Luca, Lemma 1, via p-adic linear forms in two logarithms):
a solution with `n ≥ 101` has `n < 1.4 · 10^8`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 101 ≤ n → Nat.fib m = n.factorial + n * (n + 1) / 2 → n < 140000000

/-- Computational step (Gómez Ruiz–Luca, Section 5): no solution with `101 ≤ n < 1.4 · 10^8`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 101 ≤ n → n < 140000000 → ¬ Nat.fib m = n.factorial + n * (n + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a101292.main := by
  intro h1 h2
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩, m, hm⟩
    rw [a_eq] at hm ⊢
    rcases fib_eq_cases h1 h2 n m hm with rfl | rfl | rfl | rfl <;> decide +kernel
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨0, by rw [a_eq]; try decide +kernel⟩, 1, by decide +kernel⟩
    · exact ⟨⟨1, by rw [a_eq]; try decide +kernel⟩, 3, by decide +kernel⟩
    · exact ⟨⟨2, by rw [a_eq]; try decide +kernel⟩, 5, by decide +kernel⟩
    · exact ⟨⟨4, by rw [a_eq]; try decide +kernel⟩, 9, by decide +kernel⟩

end OMA.R_oeis_a101292_R1
namespace Sol_0
-- Step H1 of reduction oeis-a101292.R1.
-- Credit: @divmxnd0x
-- Elementary argument (no linear forms in logarithms). Put T = n (n + 1) / 2.
-- 1. F_{6j} = F_{2j} (L_{2j} - 1) (L_{2j} + 1) divides n! as soon as L_{2j} + 1 ≤ n, and j can be chosen with
--    F_{6j} > 3 T. Modulo F_k with k even every Fibonacci number is ± a Fibonacci number of smaller index, so
--    F_m = n! + T forces T = F_i for some i with the parity of m.
-- 2. Then n! = F_m - F_i is F_x L_y with 0 < x ≤ m. Since 8 never divides L_y, and 2^(J+3) | F_x forces 6·2^J | x,
--    the power of 2 in n! makes m exponentially large in n, while F_m ≤ 2 n! makes m about n log n.

namespace OMA.FacTri

open Nat

/-- Lucas numbers as integers. -/
def L (y : ℕ) : ℤ := 2 * (Nat.fib (y + 1) : ℤ) - Nat.fib y

/-- Cassini for a pair of consecutive Fibonacci numbers. -/
theorem cas (k : ℕ) :
    ((Nat.fib (k + 1) : ℤ)) ^ 2 - (Nat.fib (k + 1) : ℤ) * Nat.fib k - (Nat.fib k : ℤ) ^ 2 = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (Nat.fib (k + 1 + 1) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two
    have h2 : (-1 : ℤ) ^ (k + 1) = -(-1) ^ k := by rw [pow_succ]; ring
    rw [h, h2, ← ih]; ring

theorem fadd (m k : ℕ) :
    (Nat.fib (m + k) : ℤ) = Nat.fib m * (Nat.fib (k + 1) - Nat.fib k) + Nat.fib (m + 1) * Nat.fib k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have h1 := ih (m + 1)
    have e : m + (k + 1) = m + 1 + k := by ring
    rw [e, h1]
    have h2 : (Nat.fib (k + 1 + 1) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by exact_mod_cast Nat.fib_add_two
    have h3 : (Nat.fib (m + 1 + 1) : ℤ) = Nat.fib m + Nat.fib (m + 1) := by exact_mod_cast Nat.fib_add_two
    rw [h2, h3]; ring

/-- `F_{w+2s} = L_s F_{w+s} - (-1)^s F_w`. -/
theorem refl_id (w s : ℕ) :
    (Nat.fib (w + s + s) : ℤ) = L s * Nat.fib (w + s) - (-1) ^ s * Nat.fib w := by
  have h1 := fadd (w + s) s
  have h2 := fadd w s
  have h3 := fadd (w + 1) s
  have e : w + s + 1 = w + 1 + s := by ring
  rw [e, h3] at h1
  have h4 : (Nat.fib (w + 1 + 1) : ℤ) = Nat.fib w + Nat.fib (w + 1) := by exact_mod_cast Nat.fib_add_two
  rw [h4] at h1
  rw [h1, h2, ← cas s, L]; ring

/-- `F_{w+2s} - F_w = F_s L_{w+s}` for even `s`. -/
theorem even_id (w s : ℕ) (hs : Even s) :
    (Nat.fib (w + s + s) : ℤ) = Nat.fib w + Nat.fib s * L (w + s) := by
  have h1 := fadd (w + s) s
  have h2 := fadd w s
  have h3 := fadd (w + 1) s
  have e : w + s + 1 = w + 1 + s := by ring
  have h4 : (Nat.fib (w + 1 + 1) : ℤ) = Nat.fib w + Nat.fib (w + 1) := by exact_mod_cast Nat.fib_add_two
  have hc := cas s
  rw [hs.neg_one_pow] at hc
  rw [L, e]
  rw [e] at h1
  rw [h4] at h3
  rw [h1, h3, h2]
  linear_combination (Nat.fib w : ℤ) * hc

theorem fib_mod8 (x : ℕ) : Nat.fib (x + 12) % 8 = Nat.fib x % 8 := by
  have h : Nat.fib (x + 11 + 1) = Nat.fib x * Nat.fib 11 + Nat.fib (x + 1) * Nat.fib 12 := Nat.fib_add x 11
  have h11 : Nat.fib 11 = 89 := by decide
  have h12 : Nat.fib 12 = 144 := by decide
  rw [h11, h12] at h
  have e : x + 12 = x + 11 + 1 := rfl
  rw [e]; omega

theorem fib_mod8' (x : ℕ) : Nat.fib x % 8 = Nat.fib (x % 12) % 8 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.lt_or_ge x 12 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have h1 := ih (x - 12) (by omega)
      have h2 := fib_mod8 (x - 12)
      rw [Nat.sub_add_cancel h] at h2
      rw [h2, h1]
      congr 2
      omega

theorem L_mod8 (y : ℕ) : L y % 8 = (2 * (Nat.fib ((y + 1) % 12) : ℤ) - Nat.fib (y % 12)) % 8 := by
  have h1 := fib_mod8' (y + 1)
  have h2 := fib_mod8' y
  rw [L]; omega

theorem L_table (y : ℕ) :
    ∃ r < 12, y % 12 = r ∧ L y % 8 = (2 * (Nat.fib ((r + 1) % 12) : ℤ) - Nat.fib r) % 8 := by
  refine ⟨y % 12, Nat.mod_lt _ (by norm_num), rfl, ?_⟩
  rw [L_mod8]
  have : (y + 1) % 12 = (y % 12 + 1) % 12 := by omega
  rw [this]

theorem L_ne (y : ℕ) : L y % 8 ≠ 0 := by
  obtain ⟨r, hr, -, h⟩ := L_table y
  rw [h]; interval_cases r <;> decide

theorem L_six (y : ℕ) (h : y % 6 = 0) : L y % 4 = 2 := by
  obtain ⟨r, hr, hy, h8⟩ := L_table y
  have hr' : r = 0 ∨ r = 6 := by omega
  have : L y % 8 = 2 := by rcases hr' with rfl | rfl <;> (rw [h8]; decide)
  omega

theorem odd_three (z : ℕ) (h : z % 6 = 3) : ¬ ((16 : ℤ) ∣ Nat.fib z * L z) := by
  obtain ⟨r, hr, hy, h8⟩ := L_table z
  have hr' : r = 3 ∨ r = 9 := by omega
  have hL : L z % 8 = 4 := by rcases hr' with rfl | rfl <;> (rw [h8]; decide)
  have hF : Nat.fib z % 8 = 2 := by
    rw [fib_mod8', hy]
    rcases hr' with rfl | rfl <;> decide
  obtain ⟨a, ha⟩ : ∃ a : ℤ, L z = 8 * a + 4 := ⟨L z / 8, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (Nat.fib z : ℤ) = 8 * b + 2 := ⟨(Nat.fib z : ℤ) / 8, by omega⟩
  rintro ⟨c, hc⟩
  rw [ha, hb] at hc
  have h2 : (8 * b + 2) * (8 * a + 4) = 16 * (4 * a * b + 2 * b + a) + 8 := by ring
  generalize 4 * a * b + 2 * b + a = t at h2
  omega

theorem two_mul_id (z : ℕ) : (Nat.fib (z + z) : ℤ) = Nat.fib z * L z := by
  rw [fadd z z, L]; ring

theorem pow_dvd_fib (J : ℕ) : ∀ x : ℕ, 2 ^ (J + 3) ∣ Nat.fib x → 6 * 2 ^ J ∣ x := by
  induction J with
  | zero =>
    intro x hx
    have h0 : Nat.fib x % 8 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hx)
    rw [fib_mod8'] at h0
    have hr : x % 12 < 12 := Nat.mod_lt _ (by norm_num)
    have : x % 12 = 0 ∨ x % 12 = 6 := by
      generalize x % 12 = r at h0 hr
      revert h0; interval_cases r <;> decide
    rw [pow_zero, mul_one]; omega
  | succ J ih =>
    intro x hx
    have h1 := ih x ((pow_dvd_pow 2 (by omega)).trans hx)
    obtain ⟨w, hw⟩ := h1
    have hxz : x = 3 * 2 ^ J * w + 3 * 2 ^ J * w := by rw [hw]; ring
    generalize hz : 3 * 2 ^ J * w = z at hxz
    have hz3 : z % 3 = 0 := by rw [← hz, mul_assoc]; exact Nat.mul_mod_right 3 _
    have hdz : ((2 : ℤ) ^ (J + 4)) ∣ Nat.fib z * L z := by
      rw [← two_mul_id, ← hxz]
      have : 2 ^ (J + 1 + 3) ∣ Nat.fib x := hx
      exact_mod_cast this
    have hz6 : z % 6 = 0 := by
      by_contra hne
      have h3 : z % 6 = 3 := by omega
      refine odd_three z h3 (dvd_trans ?_ hdz)
      have : (16 : ℤ) = 2 ^ 4 := by norm_num
      rw [this]; exact pow_dvd_pow 2 (by omega)
    have hL := L_six z hz6
    obtain ⟨c, hc⟩ : ∃ c : ℤ, L z = 2 * (2 * c + 1) := ⟨L z / 4, by omega⟩
    have hdz2 : ((2 : ℤ) ^ (J + 3)) ∣ Nat.fib z * (2 * c + 1) := by
      obtain ⟨d, hd⟩ := hdz
      refine ⟨d, ?_⟩
      rw [hc] at hd
      have : (2 : ℤ) ^ (J + 4) = 2 * 2 ^ (J + 3) := by ring
      rw [this] at hd
      linarith
    have hcop : IsCoprime ((2 : ℤ) ^ (J + 3)) (2 * c + 1) := IsCoprime.pow_left ⟨-c, 1, by ring⟩
    have hF : ((2 : ℤ) ^ (J + 3)) ∣ Nat.fib z := hcop.dvd_of_dvd_mul_right hdz2
    have hF' : 2 ^ (J + 3) ∣ Nat.fib z := by exact_mod_cast hF
    obtain ⟨t, ht⟩ := ih z hF'
    exact ⟨t, by rw [hxz, ht]; ring⟩

/-- A power of two dividing `F_x L_y` forces `x` to be large. -/
theorem key2 {x y J : ℕ} (h : ((2 : ℤ) ^ (J + 5)) ∣ Nat.fib x * L y) : 6 * 2 ^ J ∣ x := by
  apply pow_dvd_fib
  have hL := L_ne y
  have hF : ((2 : ℤ) ^ (J + 3)) ∣ Nat.fib x := by
    rcases Int.even_or_odd' (L y) with ⟨c, hc | hc⟩
    · rcases Int.even_or_odd' c with ⟨d, hd | hd⟩
      · rcases Int.even_or_odd' d with ⟨e, he | he⟩
        · exfalso; omega
        · obtain ⟨q, hq⟩ := h
          have h1 : ((2 : ℤ) ^ (J + 3)) ∣ Nat.fib x * (2 * e + 1) := by
            refine ⟨q, ?_⟩
            rw [hc, hd, he] at hq
            have : (2 : ℤ) ^ (J + 5) = 4 * 2 ^ (J + 3) := by ring
            rw [this] at hq; linarith
          exact (IsCoprime.pow_left (⟨-e, 1, by ring⟩ : IsCoprime (2 : ℤ) (2 * e + 1))).dvd_of_dvd_mul_right h1
      · obtain ⟨q, hq⟩ := h
        have h1 : ((2 : ℤ) ^ (J + 3)) ∣ Nat.fib x * (2 * d + 1) := by
          refine ⟨2 * q, ?_⟩
          rw [hc, hd] at hq
          have : (2 : ℤ) ^ (J + 5) = 4 * 2 ^ (J + 3) := by ring
          rw [this] at hq; linarith
        exact (IsCoprime.pow_left (⟨-d, 1, by ring⟩ : IsCoprime (2 : ℤ) (2 * d + 1))).dvd_of_dvd_mul_right h1
    · rw [hc] at h
      have h1 := (IsCoprime.pow_left (⟨-c, 1, by ring⟩ : IsCoprime (2 : ℤ) (2 * c + 1))).dvd_of_dvd_mul_right h
      exact (pow_dvd_pow 2 (by omega)).trans h1
  exact_mod_cast hF

theorem three_fac {a b c n : ℕ} (hab : a < b) (hbc : b < c) (hc : c ≤ n) (ha : 0 < a) :
    a * b * c ∣ n.factorial := by
  have h1 : a ∣ (b - 1).factorial := Nat.dvd_factorial ha (by omega)
  have h2 : b * (b - 1).factorial = b.factorial := Nat.mul_factorial_pred (by omega)
  have h3 : c * (c - 1).factorial = c.factorial := Nat.mul_factorial_pred (by omega)
  have h4 : b.factorial ∣ (c - 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have h5 : a * b ∣ b.factorial := by
    rw [← h2, mul_comm a b]; exact mul_dvd_mul_left b h1
  have h6 : a * b * c ∣ c.factorial := by
    rw [← h3, mul_comm c]; exact mul_dvd_mul (h5.trans h4) dvd_rfl
  exact h6.trans (Nat.factorial_dvd_factorial hc)

/-- `L_{2i+2}` as a natural number. -/
def g (i : ℕ) : ℕ := 2 * Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2)

theorem g_succ (i : ℕ) : g (i + 1) ≤ 3 * g i ∧ g i < g (i + 1) := by
  have h1 : Nat.fib (2 * (i + 1) + 1) = Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := by
    have : 2 * (i + 1) + 1 = 2 * i + 1 + 2 := by ring
    rw [this, Nat.fib_add_two]
  have h2 : Nat.fib (2 * (i + 1) + 2) = Nat.fib (2 * i + 2) + Nat.fib (2 * (i + 1) + 1) := by
    have : 2 * (i + 1) + 2 = 2 * i + 2 + 2 := by ring
    rw [this, Nat.fib_add_two]; rfl
  have h3 : 0 < Nat.fib (2 * i + 1) := Nat.fib_pos.2 (by omega)
  have h4 : Nat.fib (2 * i + 1) ≤ Nat.fib (2 * i + 2) := Nat.fib_le_fib_succ
  have h5 : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) := Nat.fib_add_two
  have h6 : Nat.fib (2 * i) ≤ Nat.fib (2 * i + 1) := Nat.fib_le_fib_succ
  unfold g
  omega

theorem fib_six (i : ℕ) :
    Nat.fib (6 * i + 6) = Nat.fib (2 * i + 2) * (g i - 1) * (g i + 1) := by
  have hc := cas (2 * i + 1)
  have hodd : Odd (2 * i + 1) := ⟨i, rfl⟩
  rw [hodd.neg_one_pow] at hc
  have hg : 1 ≤ g i := by
    have : 0 < Nat.fib (2 * i + 1) := Nat.fib_pos.2 (by omega)
    unfold g; omega
  have h0 := fadd (2 * i + 2 + (2 * i + 2)) (2 * i + 2)
  have h1 := fadd (2 * i + 2) (2 * i + 2)
  have h2 := fadd (2 * i + 2 + 1) (2 * i + 2)
  have e1 : 2 * i + 2 + (2 * i + 2) + 1 = 2 * i + 2 + 1 + (2 * i + 2) := by ring
  rw [e1, h1, h2] at h0
  have h3 : (Nat.fib (2 * i + 2 + 1) : ℤ) = Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := by
    exact_mod_cast (Nat.fib_add_two (n := 2 * i + 1))
  have h4 : (Nat.fib (2 * i + 2 + 1 + 1) : ℤ) = Nat.fib (2 * i + 2) + Nat.fib (2 * i + 2 + 1) := by
    exact_mod_cast (Nat.fib_add_two (n := 2 * i + 2))
  rw [h4, h3] at h0
  have e3 : 2 * i + 1 + 1 = 2 * i + 2 := rfl
  rw [e3] at hc
  have e6 : 2 * i + 2 + (2 * i + 2) + (2 * i + 2) = 6 * i + 6 := by ring
  rw [e6] at h0
  have hgz : (g i : ℤ) = 2 * Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := by
    unfold g; push_cast; ring
  zify [hg]
  rw [h0, hgz]
  generalize (Nat.fib (2 * i + 1) : ℤ) = x at *
  generalize (Nat.fib (2 * i + 2) : ℤ) = y at *
  linear_combination y * hc

/-- Reduction modulo `F_k` for even `k`: a value `T` with `0 < T`, `3 T < F_k` congruent to `F_m` is itself a
Fibonacci number with index of the same parity as `m`. -/
theorem reduce {k : ℕ} (hk : Even k) (hk3 : 3 ≤ k) {T : ℕ} (hT : 0 < T) (hTk : 3 * T < Nat.fib k) :
    ∀ m : ℕ, ((Nat.fib k : ℤ) ∣ Nat.fib m - T) → ∃ i < k, T = Nat.fib i ∧ (i + m) % 2 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h
    have hFpos : 0 < Nat.fib k := Nat.fib_pos.2 (by omega)
    rcases Nat.lt_or_ge m k with h1 | h1
    · have hlt : Nat.fib m < Nat.fib k := by
        have h2 : Nat.fib m ≤ Nat.fib (k - 1) := Nat.fib_mono (by omega)
        have h3 : Nat.fib (k - 1) < Nat.fib (k - 1 + 1) := Nat.fib_lt_fib_succ (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h3
        omega
      refine ⟨m, h1, ?_, by omega⟩
      obtain ⟨c, hc⟩ := h
      have hc0 : c = 0 := by
        rcases lt_trichotomy c 0 with h2 | h2 | h2
        · exfalso
          have : (Nat.fib k : ℤ) * c ≤ (Nat.fib k : ℤ) * (-1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); omega
          omega
        · exact h2
        · exfalso
          have : (Nat.fib k : ℤ) * 1 ≤ (Nat.fib k : ℤ) * c := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); omega
          omega
      rw [hc0, mul_zero] at hc
      omega
    · rcases Nat.lt_or_ge m (2 * k) with h2 | h2
      · -- m = k + s
        obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h1
        have hsk : s < k := by omega
        obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hsk.le
        have hid := refl_id w s
        have e1 : w + s + s = m := by omega
        have e2 : w + s = k := by omega
        rw [e1, e2] at hid
        rcases Nat.even_or_odd s with hse | hso
        · exfalso
          rw [hse.neg_one_pow] at hid
          obtain ⟨c, hc⟩ := h
          have hd : (Nat.fib k : ℤ) * (L s - c) = Nat.fib w + T := by
            rw [mul_sub, ← hc, hid]; ring
          have hwle : Nat.fib w ≤ Nat.fib k := Nat.fib_mono (by omega)
          rcases Nat.eq_zero_or_pos s with hs0 | hs0
          · have hwk : w = k := by omega
            rw [hwk] at hd
            generalize L s - c = q at hd
            have : q = 1 ∨ q ≤ 0 ∨ 2 ≤ q := by omega
            rcases this with rfl | hq | hq
            · omega
            · have : (Nat.fib k : ℤ) * q ≤ (Nat.fib k : ℤ) * 0 := by
                apply mul_le_mul_of_nonneg_left hq (by positivity)
              omega
            · have : (Nat.fib k : ℤ) * 2 ≤ (Nat.fib k : ℤ) * q := by
                apply mul_le_mul_of_nonneg_left hq (by positivity)
              omega
          · have hs2 : 2 ≤ s := by
              rcases hse with ⟨r, hr⟩; omega
            have hw2 : Nat.fib w ≤ Nat.fib (k - 2) := Nat.fib_mono (by omega)
            have hf : Nat.fib (k - 2 + 2) = Nat.fib (k - 2) + Nat.fib (k - 2 + 1) := Nat.fib_add_two
            have hk2 : k - 2 + 2 = k := by omega
            rw [hk2] at hf
            have hm : Nat.fib (k - 2) ≤ Nat.fib (k - 2 + 1) := Nat.fib_le_fib_succ
            generalize L s - c = q at hd
            have : q ≤ 0 ∨ 1 ≤ q := by omega
            rcases this with hq | hq
            · have : (Nat.fib k : ℤ) * q ≤ (Nat.fib k : ℤ) * 0 := by
                apply mul_le_mul_of_nonneg_left hq (by positivity)
              omega
            · have : (Nat.fib k : ℤ) * 1 ≤ (Nat.fib k : ℤ) * q := by
                apply mul_le_mul_of_nonneg_left hq (by positivity)
              omega
        · rw [hso.neg_one_pow] at hid
          have hwk : w < k := by rcases hso with ⟨r, hr⟩; omega
          have hd : (Nat.fib k : ℤ) ∣ Nat.fib w - T := by
            obtain ⟨c, hc⟩ := h
            exact ⟨c - L s, by rw [mul_sub, ← hc, hid]; ring⟩
          have hwm : w < m := by omega
          obtain ⟨i, hi, hTi, hpar⟩ := ih w hwm hd
          refine ⟨i, hi, hTi, ?_⟩
          rcases hk with ⟨r, hr⟩
          rcases hso with ⟨r', hr'⟩
          omega
      · -- m = w + 2 k
        obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h2
        have hid := even_id w k hk
        have e1 : w + k + k = m := by omega
        rw [e1] at hid
        have hd : (Nat.fib k : ℤ) ∣ Nat.fib w - T := by
          obtain ⟨c, hc⟩ := h
          exact ⟨c - L (w + k), by rw [mul_sub, ← hc, hid]; ring⟩
        obtain ⟨i, hi, hTi, hpar⟩ := ih w (by omega) hd
        exact ⟨i, hi, hTi, by omega⟩

theorem pow_dvd_fac (h : ℕ) : 2 ^ h ∣ (2 * h).factorial := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e : 2 * (h + 1) = 2 * h + 1 + 1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ, pow_succ, mul_comm (2 ^ h)]
    apply mul_dvd_mul
    · exact ⟨h + 1, by ring⟩
    · exact ih.mul_left _

theorem two_pow_le_fib (a : ℕ) : 2 ^ a ≤ Nat.fib (2 * a + 2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : 2 * (a + 1) + 2 = 2 * a + 2 + 2 := by ring
    rw [e, Nat.fib_add_two, pow_succ]
    have : Nat.fib (2 * a + 2) ≤ Nat.fib (2 * a + 2 + 1) := Nat.fib_le_fib_succ
    omega

theorem sq_lt_two_pow (j : ℕ) (hj : 30 ≤ j) : (2 * j + 20) ^ 2 + 10 < 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : (2 * (j + 1) + 20) ^ 2 = (2 * j + 20) ^ 2 + 4 * (2 * j + 20) + 4 := by ring
    have h2 : 80 * (2 * j + 20) ≤ (2 * j + 20) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ 2 j, h1]
    generalize (2 * j + 20) ^ 2 = u at *
    omega

/-- There is no solution with `n` large. -/
theorem no_large (n m : ℕ) (hn : 140000000 ≤ n) (h : Nat.fib m = n.factorial + n * (n + 1) / 2) : False := by
  -- the modulus
  have hex : ∃ i, n < g i + 1 := by
    have hmono : ∀ i, i ≤ g i := by
      intro i
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => have := (g_succ i).2; omega
    exact ⟨n, by have := hmono n; omega⟩
  obtain ⟨i, hi⟩ : ∃ i, g i + 1 ≤ n ∧ n ≤ 3 * g i := by
    classical
    have h0 := Nat.find_spec hex
    rcases hf : Nat.find hex with _ | j
    · rw [hf] at h0
      have : g 0 = 3 := by unfold g; decide
      omega
    · refine ⟨j, ?_, ?_⟩
      · have := Nat.find_min hex (m := j) (by omega)
        omega
      · rw [hf] at h0
        have := (g_succ j).1
        omega
  obtain ⟨hi1, hi2⟩ := hi
  have hx : 0 < Nat.fib (2 * i + 1) := Nat.fib_pos.2 (by omega)
  have hy : 0 < Nat.fib (2 * i + 2) := Nat.fib_pos.2 (by omega)
  have hxy : Nat.fib (2 * i + 1) ≤ Nat.fib (2 * i + 2) := Nat.fib_le_fib_succ
  have hgdef : g i = 2 * Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := rfl
  have hkdvd : Nat.fib (6 * i + 6) ∣ n.factorial := by
    rw [fib_six]
    exact three_fac (by omega) (by omega) hi1 hy
  -- T
  obtain ⟨T, hT⟩ : ∃ T, n * (n + 1) / 2 = T := ⟨_, rfl⟩
  have hT2 : 2 * T ≤ n * (n + 1) := by omega
  have hTpos : 0 < T := by
    rw [← hT]
    have : 2 * 1 ≤ n * (n + 1) := by nlinarith
    omega
  rw [hT] at h
  have hTk : 3 * T < Nat.fib (6 * i + 6) := by
    rw [fib_six]
    have h3 : g i ≤ 3 * Nat.fib (2 * i + 2) := by omega
    have hg1 : 40000000 ≤ g i := by omega
    obtain ⟨q, hq⟩ : ∃ q, g i = q + 1 := ⟨g i - 1, by omega⟩
    rw [hq] at h3 hi2 hg1 ⊢
    rw [Nat.add_sub_cancel]
    have h4 : n * (n + 1) ≤ (3 * (q + 1)) * (3 * (q + 1) + 1) := Nat.mul_le_mul hi2 (by omega)
    have h5 : (q + 1) * q * (q + 1 + 1) ≤ 3 * (Nat.fib (2 * i + 2) * q * (q + 1 + 1)) := by
      calc (q + 1) * q * (q + 1 + 1) ≤ (3 * Nat.fib (2 * i + 2)) * q * (q + 1 + 1) := by gcongr
        _ = _ := by ring
    have h6 : 9 * ((3 * (q + 1)) * (3 * (q + 1) + 1)) < 2 * ((q + 1) * q * (q + 1 + 1)) := by
      have : 39999999 ≤ q := by omega
      nlinarith [mul_nonneg (Nat.zero_le q) (Nat.zero_le q), Nat.mul_le_mul this (Nat.mul_le_mul (le_refl q) (le_refl q))]
    omega
  have hdvd : ((Nat.fib (6 * i + 6) : ℕ) : ℤ) ∣ Nat.fib m - T := by
    rw [h]; push_cast
    have : ((Nat.fib (6 * i + 6) : ℕ) : ℤ) ∣ (n.factorial : ℤ) := by exact_mod_cast hkdvd
    simpa using this
  obtain ⟨r, -, hTr, hpar⟩ := reduce ⟨3 * i + 3, by ring⟩ (by omega) hTpos hTk m hdvd
  -- now `F_m - F_r = n!`
  have hfac : 0 < n.factorial := Nat.factorial_pos n
  have hrm : r < m := by
    by_contra hge
    have : Nat.fib m ≤ Nat.fib r := Nat.fib_mono (by omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, m = r + d + d := ⟨(m - r) / 2, by omega⟩
  have hdpos : 0 < d := by omega
  obtain ⟨J, hJ⟩ : ∃ J, n / 2 = J + 5 := ⟨n / 2 - 5, by omega⟩
  have hpow : ((2 : ℤ) ^ (J + 5)) ∣ (n.factorial : ℤ) := by
    have h1 : 2 ^ (J + 5) ∣ n.factorial :=
      (pow_dvd_fac (J + 5)).trans (Nat.factorial_dvd_factorial (by omega))
    exact_mod_cast h1
  have hnf : (n.factorial : ℤ) = Nat.fib m - Nat.fib r := by
    have : Nat.fib m = n.factorial + Nat.fib r := by rw [h, ← hTr]
    rw [this]; push_cast; ring
  have hle : 6 * 2 ^ J ≤ m := by
    rcases Nat.even_or_odd d with he | ho
    · have hid := even_id r d he
      rw [← hd] at hid
      have : ((2 : ℤ) ^ (J + 5)) ∣ Nat.fib d * L (r + d) := by
        rw [hnf, hid] at hpow; simpa using hpow
      exact (Nat.le_of_dvd hdpos (key2 this)).trans (by omega)
    · have hid := refl_id r d
      rw [← hd, ho.neg_one_pow] at hid
      have : ((2 : ℤ) ^ (J + 5)) ∣ Nat.fib (r + d) * L d := by
        rw [hnf, hid] at hpow
        have e : L d * (Nat.fib (r + d) : ℤ) - -1 * (Nat.fib r : ℤ) - Nat.fib r = Nat.fib (r + d) * L d := by ring
        rwa [e] at hpow
      exact (Nat.le_of_dvd (by omega) (key2 this)).trans (by omega)
  -- size
  have hup : Nat.fib m < 2 ^ (n * n + 1) := by
    have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    have h2 : n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    have h3 : T < 2 ^ (n * n) := by
      have h4 : T ≤ n * n := by nlinarith
      exact lt_of_le_of_lt h4 Nat.lt_two_pow_self
    rw [← pow_mul] at h2
    rw [h, pow_succ]; omega
  have hlow : 2 ^ (2 ^ J) ≤ Nat.fib m :=
    (two_pow_le_fib (2 ^ J)).trans (Nat.fib_mono (by
      have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      omega))
  have hexp : 2 ^ J < n * n + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt hlow hup)
  have hsq := sq_lt_two_pow J (by omega)
  have hnJ : n ≤ 2 * J + 20 := by omega
  have : n * n ≤ (2 * J + 20) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnJ hnJ
  omega

end OMA.FacTri

theorem solution : OMA.R_oeis_a101292_R1.H1 := by
  intro n m _ h
  by_contra hlt
  exact OMA.FacTri.no_large n m (by omega) h
end Sol_0
namespace Sol_1
/-
# The finite Fibonacci factoriangular bound

This proves the finite step in the reduction of OEIS A101292. For every Fibonacci
number F, one of 5F² + 4 and 5F² - 4 is a square. If F = n! + n(n+1)/2
and d ≤ n is positive, then 2F is congruent to n(n+1) modulo d. Hence the same
choice of sign has to pass a square-residue test for every such d.

Bit i of a block mask represents the candidate n = base + i. For each sign
the kernel checks the residue tables and the intersection of their periodic
masks. The interval [101, 151) uses only moduli at most 101. Subsequent blocks
cover the rest of [151, 140000000) and can use all listed moduli.
-/

namespace OMA.FactoriangularSieve

def leftOffset (positive : Bool) : ℕ := if positive then 0 else 16

def rightOffset (positive : Bool) : ℕ := if positive then 16 else 0

private theorem cassini (m : ℕ) :
    (2 * (Nat.fib (m + 1) : ℤ) - Nat.fib m)^2 - 5 * (Nat.fib m : ℤ)^2 =
      4 * (-1)^m := by
  induction m with
  | zero => norm_num [Nat.fib]
  | succ m ih =>
    rw [show m.succ + 1 = m + 2 by omega, Nat.fib_add_two, Nat.cast_add, pow_succ (-1 : ℤ) m]
    linarith only [ih]

private theorem fibonacci_square (m : ℕ) :
    ∃ (positive : Bool) (z : ℕ),
      z^2 + leftOffset positive = 5 * (2 * Nat.fib m)^2 + rightOffset positive := by
  let t : ℤ := 2 * (Nat.fib (m+1) : ℤ) - Nat.fib m
  have h : t^2 - 5 * (Nat.fib m : ℤ)^2 = 4 * (-1)^m := cassini m
  have habs := sq_abs t
  rcases neg_one_pow_eq_or ℤ m with e | e
  · refine ⟨true, 2 * t.natAbs, ?_⟩
    change (2 * t.natAbs)^2 + 0 = 5 * (2 * Nat.fib m)^2 + 16
    rw [e] at h
    zify
    nlinarith only [h, habs]
  · refine ⟨false, 2 * t.natAbs, ?_⟩
    change (2 * t.natAbs)^2 + 16 = 5 * (2 * Nat.fib m)^2 + 0
    rw [e] at h
    zify
    nlinarith only [h, habs]

/-- Each row stores two masks of shifted square residues, two masks of admissible
input residues, and enough repetitions of the period to cover a block. -/
structure Row where
  modulus : ℕ
  depth : ℕ
  squaresPlus : ℕ
  squaresMinus : ℕ
  allowedPlus : ℕ
  allowedMinus : ℕ

def squares (t : Row) (s : Bool) := if s then t.squaresPlus else t.squaresMinus

def allowed (t : Row) (s : Bool) := if s then t.allowedPlus else t.allowedMinus

/-- Check that every square has its bit set and each matching input residue is retained. -/
def valid (t : Row) (s : Bool) : Bool :=
  (List.range t.modulus).all fun r =>
    (squares t s).testBit ((r^2 + leftOffset s) % t.modulus) &&
    (!(squares t s).testBit ((5 * (r * (r+1))^2 + rightOffset s) % t.modulus) ||
      (allowed t s).testBit r)

private theorem allowed_of_solution {n m : ℕ} (he : Nat.fib m = n.factorial + n*(n+1)/2)
    {s : Bool} {z : ℕ} (hz : z^2 + leftOffset s = 5*(2*Nat.fib m)^2 + rightOffset s)
    {t : Row} (hv : valid t s = true) (hp : 0 < t.modulus) (hle : t.modulus ≤ n) :
    (allowed t s).testBit (n % t.modulus) = true := by
  let p := t.modulus
  have hf : 2*Nat.fib m = 2*n.factorial + n*(n+1) := by
    rw [he, Nat.mul_add, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)]
  have fact : n.factorial ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_factorial hp hle)
  have rn : n ≡ n%p [MOD p] := (Nat.mod_modEq _ _).symm
  have tri : 2*Nat.fib m ≡ (n%p)*(n%p+1) [MOD p] := by
    rw [hf]
    simpa using (fact.mul_left 2).add (rn.mul (rn.add_right 1))
  have e : (z%p)^2 + leftOffset s ≡ 5*((n%p)*(n%p+1))^2 + rightOffset s [MOD p] :=
    calc
      _ ≡ z^2 + leftOffset s [MOD p] := ((Nat.mod_modEq _ _).pow 2).add_right _
      _ = _ := hz
      _ ≡ _ [MOD p] := ((tri.pow 2).mul_left 5).add_right _
  have hchecks := List.all_eq_true.mp hv
  have hzmem := hchecks (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp))
  have hnmem := hchecks (n%p) (List.mem_range.mpr (Nat.mod_lt _ hp))
  simp only [Bool.and_eq_true] at hzmem hnmem
  have hsq := hzmem.1
  change ((z%p)^2 + leftOffset s)%p = _ at e
  change (squares t s).testBit (((z%p)^2 + leftOffset s)%p) = true at hsq
  rw [e] at hsq
  have hor := hnmem.2
  change (!(squares t s).testBit ((5*((n%p)*(n%p+1))^2 + rightOffset s)%p) || _) = true at hor
  simpa [hsq] using hor

/-- Double a periodic bit mask at each level. -/
def tiles (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | h+1 => let prev := tiles p mask h; prev ||| (prev <<< (p * 2^h))

private theorem tile_keeps {p mask h i : ℕ} (hi : i < p*2^h)
    (hb : mask.testBit (i%p) = true) : (tiles p mask h).testBit i = true := by
  induction h generalizing i with
  | zero =>
    have hi' : i < p := by simpa using hi
    simpa [tiles, Nat.mod_eq_of_lt hi'] using hb
  | succ h ih =>
    rw [tiles, Nat.testBit_or, Bool.or_eq_true]
    by_cases hsmall : i < p * 2^h
    · exact Or.inl (ih hsmall hb)
    · right
      have hle : p * 2^h ≤ i := by omega
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
      refine ⟨decide_eq_true hle, ih ?_ ?_⟩
      · rw [pow_succ, ← Nat.mul_assoc] at hi
        omega
      · have hid := Nat.sub_add_cancel hle
        have he : (i - p*2^h)%p = i%p := by
          calc
            _ = ((i - p*2^h) + p*2^h)%p := by simp
            _ = _ := by rw [hid]
        rwa [he]


def blockWidth : ℕ := 1048576

def screen (s : Bool) (base span : ℕ) : List Row → ℕ
  | [] => (1 <<< span) - 1
  | t :: ts =>
    if t.modulus ≤ base then
      ((tiles t.modulus (allowed t s) t.depth) >>> (base % t.modulus)) &&& screen s base span ts
    else screen s base span ts

private theorem screen_keeps {s : Bool} {base span i : ℕ} (hi : i < span)
    (hs : span ≤ blockWidth) (ts : List Row)
    (hw : ∀ t ∈ ts, 0 < t.modulus ∧ blockWidth + t.modulus ≤ t.modulus * 2^t.depth)
    (hb : ∀ t ∈ ts, t.modulus ≤ base → (allowed t s).testBit ((base+i)%t.modulus) = true) :
    (screen s base span ts).testBit i = true := by
  induction ts with
  | nil => simp [screen, Nat.shiftLeft_eq, hi]
  | cons t ts ih =>
    have hrest := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
      (fun u hu => hb u (List.mem_cons_of_mem _ hu))
    by_cases hle : t.modulus ≤ base
    · simp only [screen, if_pos hle, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
      refine ⟨tile_keeps ?_ ?_, hrest⟩
      · obtain ⟨hp, hl⟩ := hw t List.mem_cons_self
        have := Nat.mod_lt base hp
        omega
      · simpa only [Nat.mod_add_mod] using hb t List.mem_cons_self hle
    · simpa only [screen, if_neg hle] using hrest

/-- The shifts of the squares and the inputs are scaled by four to keep all
congruences over natural numbers. The kernel checks each table in `row_checks`. -/
def rows : List Row := [
  ⟨3, 19, 3, 6, 7, 2⟩,
  ⟨7, 18, 23, 92, 127, 42⟩,
  ⟨11, 17, 571, 1896, 1879, 730⟩,
  ⟨13, 17, 5659, 4317, 7511, 6371⟩,
  ⟨17, 16, 107287, 119179, 115783, 101731⟩,
  ⟨19, 16, 199411, 221534, 464199, 177514⟩,
  ⟨23, 16, 340831, 6228582, 8076911, 3533782⟩,
  ⟨29, 16, 332473075, 49520265, 476466375, 406393731⟩,
  ⟨31, 16, 303908791, 1203184698, 1976567255, 936294902⟩,
  ⟨37, 15, 96068509339, 4808487665, 130448187215, 131336914223⟩,
  ⟨41, 15, 1870503675703, 777510181313, 2082488776271, 2007550504343⟩,
  ⟨43, 15, 3678700564051, 4002612996880, 8226495280887, 4133836747294⟩,
  ⟨47, 15, 4626135339999, 29855724800106, 131059018147447, 35688112805634⟩,
  ⟨53, 15, 5310023542746835, 4559690538391275, 8671683090280047, 7449575848893899⟩,
  ⟨59, 15, 156326468341437115, 150939287980557676, 546344317708666191, 229007069278686630⟩,
  ⟨61, 15, 1662926210933060155, 474015242213111967, 2264539484251510495, 2047510085516495559⟩,
  ⟨67, 14, 61808106872519771731, 46241316017578142520, 135024578183033740375, 39412852994624682530⟩,
  ⟨71, 14, 20052041432995567487, 1312705115036141421100, 2132802546168155651303, 614188133798314830146⟩,
  ⟨73, 14, 9059857384996697084767, 3675691943047429354897, 8979540798317416425167, 8265751238099565072391⟩,
  ⟨79, 14, 89932533647391829339959, 305154494153700930954774, 581259486944638223397999, 211297228205252636262042⟩,
  ⟨83, 14, 2911111237809585785085595, 4420339343613209337351438, 8612122338082161130762183, 4546813605711303947999774⟩,
  ⟨89, 14, 526807005835216593886842679, 533148806426900443895945697, 549911450052394084309667527, 517246313116422567616952235⟩,
  ⟨97, 14, 152076272278209298711361952607, 43104705356517105549237548465, 143065502793686150744142595303, 137081622542883235717911539387⟩,
  ⟨101, 14, 1550432784880709368503235994227, 1896779248669726661325393992845, 2324198542892312979887206495575, 2013169934805709923061296063187⟩,
  ⟨103, 14, 1760368345969468176824550810519, 1154095884365064961796603325552, 9928571437940014881025863157087, 4086174539809030564927952282854⟩,
  ⟨107, 14, 50079290986288516948354744811035, 140280929734758769319719848333058, 148745175924801768990076287432023, 73304414495468987564784203785678⟩,
  ⟨109, 14, 473022961816146413042658758988475, 73468808099822475922407501314707, 616584320010384252891427931475151, 524255393464662330197461837157235⟩,
  ⟨113, 14, 8586949319576899938239170417650583, 2792486070026317050019337616217007, 9713796101419942226347351489212151, 10232638333830505024060620724535871⟩,
  ⟨127, 14, 30790515292689894969866990722818747159, 12774380559868407391681940263919890004, 152974102249399584616010748410608931943, 81332813549378923504726570344621672030⟩,
  ⟨131, 13, 736595995152387833549853625256200223419, 2459696370242386462738872949426437702980, 2634143403482249904644896814526521765359, 1225878236855633372424652856998965011150⟩,
  ⟨137, 13, 144045494737659012533968429665233398647703, 155565846090157318109513049281549099848615, 160232142359427941724971025929746856087255, 146216865560419225389533699253318521789291⟩,
  ⟨139, 13, 264983527547230301571683161851591864167155, 648934554470436277233072673053409870569814, 660072155693322665946012564967820188130895, 346478357446234249224633083873620124852990⟩,
  ⟨149, 13, 441852139177177952668163358831104772057793267, 506979650667259209718993179200267078184705665, 686396187477764947898361543838440675230211183, 562002560821123560467226493273816250440735123⟩,
  ⟨151, 13, 425021430996567349671854096638566139059703607, 38530941524789361121097528723407771052484126, 2566746353862747411610681792189425004047862887, 1030747089958792358333466747631923634411605562⟩]

private theorem row_checks :
    (rows.all fun t =>
      decide (0 < t.modulus ∧ blockWidth + t.modulus ≤ t.modulus * 2^t.depth) &&
      valid t true && valid t false) = true := by decide +kernel

/-- Both signs have empty intersections in the initial interval and in all 134 blocks. -/
private theorem range_checks :
    (screen false 101 50 rows == 0 && screen true 101 50 rows == 0 &&
      (List.range 134).all fun j =>
        let base := 151 + j * blockWidth
        screen false base blockWidth rows == 0 && screen true base blockWidth rows == 0) = true := by
  decide +kernel

private theorem excluded {n m : ℕ} (hn : 101 ≤ n) (hbound : n < 140000000)
    (he : Nat.fib m = n.factorial + n*(n+1)/2) : False := by
  obtain ⟨s, z, hz⟩ := fibonacci_square m
  have checks := range_checks
  simp only [Bool.and_eq_true, beq_iff_eq] at checks
  have keep {base span i : ℕ} (hrep : n = base+i) (hi : i < span) (hs : span ≤ blockWidth) :
      (screen s base span rows).testBit i = true := by
    have perRow := List.all_eq_true.mp row_checks
    apply screen_keeps hi hs
    · intro t ht
      have hc := perRow t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.1
    · intro t ht hle
      have hc := perRow t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [← hrep]
      apply allowed_of_solution he hz _ hc.1.1.1 (by omega)
      cases s
      · exact hc.2
      · exact hc.1.2
  by_cases small : n < 151
  · have bit := keep (base := 101) (span := 50) (i := n-101) (by omega) (by omega) (by decide)
    cases s <;> simp_all
  · let j := (n-151) / blockWidth
    let i := (n-151) % blockWidth
    have hj : j < 134 := by dsimp [j, blockWidth]; omega
    have hr : n = (151 + j*blockWidth) + i := by dsimp [j,i,blockWidth]; omega
    have hi : i < blockWidth := Nat.mod_lt _ (by decide)
    have bit := keep hr hi (le_refl _)
    have hc := List.all_eq_true.mp checks.2 j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    cases s <;> simp_all

end OMA.FactoriangularSieve

theorem solution : OMA.R_oeis_a101292_R1.H2 := by
  intro n m hn hbound he
  exact OMA.FactoriangularSieve.excluded hn hbound he
end Sol_1
theorem OMA.solution : type_of% @OMA.S_oeis_a101292.main :=
  OMA.R_oeis_a101292_R1.main Sol_0.solution Sol_1.solution
