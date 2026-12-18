import OMAReductions.R_oeis_a309132_R1_H2_R1
import Mathlib

-- Step oeis-a309132.R1.H2.R1.H1

/-!
A prime p dividing the denominator of the Bernoulli number B(2k), k > 0, satisfies (p - 1) | 2k.

Mathlib has the von Staudt-Clausen theorem (Bernoulli.vonStaudt_clausen): B(2k) plus the sum of 1/q over
the primes q with (q - 1) | 2k is an integer. Multiplying by the product Q of these primes shows that
B(2k) * Q is an integer, so the denominator divides Q, and a prime dividing Q is one of the q.
-/

open Finset

namespace StaudtClausen

/-- The primes of the von Staudt-Clausen sum. -/
def P (k : ℕ) : Finset ℕ := (range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)

theorem vsc (k : ℕ) : ∃ N : ℤ, bernoulli (2 * k) + ∑ q ∈ P k, (1 : ℚ) / q = N := by
  obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen k
  exact ⟨N, hN.symm⟩

/-- A product of primes times the sum of their reciprocals is an integer. -/
theorem prod_mul_sum (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∃ Z : ℤ, ((∏ r ∈ S, r : ℕ) : ℚ) * ∑ q ∈ S, (1 : ℚ) / q = Z := by
  refine ⟨∑ q ∈ S, ∏ r ∈ S.erase q, (r : ℤ), ?_⟩
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hS q hq).ne_zero
  rw [← Finset.mul_prod_erase S (fun r => (r : ℚ)) hq]
  field_simp

/-- If `x * Q` is an integer then the denominator of `x` divides `Q`. -/
theorem den_dvd (x : ℚ) (Q : ℕ) (W : ℤ) (h : x * Q = W) : x.den ∣ Q := by
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have h1 : (x.num : ℚ) * Q = W * x.den := by rw [hx, ← h]; ring
  have h2 : x.num * (Q : ℤ) = W * (x.den : ℤ) := by exact_mod_cast h1
  have h3 : (x.den : ℤ) ∣ x.num * (Q : ℤ) := ⟨W, by rw [h2]; ring⟩
  have h4 : x.den ∣ x.num.natAbs * Q := by
    have := Int.natCast_dvd.mp h3
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  exact (Nat.Coprime.dvd_of_dvd_mul_left x.reduced.symm h4)

theorem prime_dvd_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (p : ℕ) (hp : p.Prime)
    (h : p ∣ ∏ r ∈ S, r) : p ∈ S := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  rw [(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq]
  exact hq

theorem P_prime (k : ℕ) : ∀ q ∈ P k, q.Prime := fun _ hq => (Finset.mem_filter.mp hq).2.1

theorem mem_P (k p : ℕ) (hp : p.Prime) (hd : p ∣ (bernoulli (2 * k)).den) : p ∈ P k := by
  obtain ⟨N, hN⟩ := vsc k
  obtain ⟨Z, hZ⟩ := prod_mul_sum (P k) (P_prime k)
  have hB : bernoulli (2 * k) = N - ∑ q ∈ P k, (1 : ℚ) / q := by rw [← hN]; ring
  have hW : bernoulli (2 * k) * ((∏ r ∈ P k, r : ℕ) : ℚ) = ((N * ((∏ r ∈ P k, r : ℕ) : ℤ) - Z : ℤ) : ℚ) := by
    rw [hB, sub_mul, mul_comm (∑ q ∈ P k, (1 : ℚ) / q), hZ]
    push_cast
    ring
  exact prime_dvd_prod (P k) (P_prime k) p hp (hd.trans (den_dvd _ _ _ hW))

end StaudtClausen

open StaudtClausen in
theorem OMA.solution : OMA.R_oeis_a309132_R1_H2_R1.H1 := by
  intro k p _ hp hd
  exact (Finset.mem_filter.mp (mem_P k p hp hd)).2.2
