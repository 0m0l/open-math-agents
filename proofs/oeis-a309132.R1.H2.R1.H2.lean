import OMAReductions.R_oeis_a309132_R1_H2_R1
import Mathlib

-- Step oeis-a309132.R1.H2.R1.H2

/-!
A prime p dividing the denominator of B(2k), k > 0: the denominator is p * b with p not dividing b, and
p divides numerator + b (that is, p * B(2k) is -1 modulo p).

Mathlib has the von Staudt-Clausen theorem (Bernoulli.vonStaudt_clausen): B(2k) plus the sum of 1/q over
the primes q with (q - 1) | 2k is an integer N. As in step H1, p is one of the q. With Q the product of the
other q, B(2k) * p * Q = M is an integer and M + Q is a multiple of p. Then num * Q = M * b, and since p does
not divide Q and the fraction is reduced, p does not divide b and p divides num + b (core).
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

/-- The arithmetic core of the second step. -/
theorem core (x : ℚ) (p Q : ℕ) (hp : p.Prime) (hcop : ¬ p ∣ Q) (M : ℤ)
    (hM : x * p * Q = M) (hMQ : (p : ℤ) ∣ M + Q) (hpd : p ∣ x.den) :
    ∃ b : ℕ, x.den = p * b ∧ ¬ p ∣ b ∧ (p : ℤ) ∣ x.num + (b : ℤ) := by
  obtain ⟨b, hb⟩ := hpd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcopZ : ¬ (p : ℤ) ∣ (Q : ℤ) := fun h => hcop (Int.natCast_dvd_natCast.mp h)
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have h1 : (x.num : ℚ) * (p * Q) = M * x.den := by rw [hx, ← hM]; ring
  have h2 : x.num * ((p : ℤ) * Q) = M * (x.den : ℤ) := by exact_mod_cast h1
  have h3 : x.num * (Q : ℤ) = M * (b : ℤ) := by
    rw [hb] at h2
    push_cast at h2
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    linear_combination h2
  refine ⟨b, hb, ?_, ?_⟩
  · intro hpb
    have h4 : (p : ℤ) ∣ x.num * (Q : ℤ) := by
      rw [h3]; exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpb) M
    rcases hpZ.dvd_or_dvd h4 with h5 | h5
    · have h6 : p ∣ x.num.natAbs := Int.natCast_dvd.mp h5
      have h7 : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h6 ⟨b, hb⟩
      rw [x.reduced.gcd_eq_one] at h7
      exact hp.one_lt.ne' (Nat.dvd_one.mp h7)
    · exact hcopZ h5
  · have h4 : (p : ℤ) ∣ (Q : ℤ) * (x.num + (b : ℤ)) := by
      have : (Q : ℤ) * (x.num + (b : ℤ)) = (M + Q) * b := by linear_combination h3
      rw [this]; exact Dvd.dvd.mul_right hMQ _
    rcases hpZ.dvd_or_dvd h4 with h5 | h5
    · exact absurd h5 hcopZ
    · exact h5

end StaudtClausen

open StaudtClausen in
theorem OMA.solution : OMA.R_oeis_a309132_R1_H2_R1.H2 := by
  intro k p _ hp hd
  have hpP : p ∈ P k := mem_P k p hp hd
  have hS : ∀ q ∈ (P k).erase p, q.Prime := fun q hq => P_prime k q (Finset.mem_of_mem_erase hq)
  obtain ⟨N, hN⟩ := vsc k
  obtain ⟨Z, hZ⟩ := prod_mul_sum ((P k).erase p) hS
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcop : ¬ p ∣ ∏ r ∈ (P k).erase p, r := fun h =>
    Finset.notMem_erase p (P k) (prime_dvd_prod _ hS p hp h)
  rw [← Finset.add_sum_erase (P k) (fun q => (1 : ℚ) / q) hpP] at hN
  have hB : bernoulli (2 * k) = N - 1 / p - ∑ q ∈ (P k).erase p, (1 : ℚ) / q := by rw [← hN]; ring
  have hM : bernoulli (2 * k) * p * ((∏ r ∈ (P k).erase p, r : ℕ) : ℚ) =
      ((N * p * ((∏ r ∈ (P k).erase p, r : ℕ) : ℤ) - ((∏ r ∈ (P k).erase p, r : ℕ) : ℤ) - p * Z : ℤ) : ℚ) := by
    have e : bernoulli (2 * k) * p * ((∏ r ∈ (P k).erase p, r : ℕ) : ℚ) =
        N * p * ((∏ r ∈ (P k).erase p, r : ℕ) : ℚ) - ((∏ r ∈ (P k).erase p, r : ℕ) : ℚ) -
          p * (((∏ r ∈ (P k).erase p, r : ℕ) : ℚ) * ∑ q ∈ (P k).erase p, (1 : ℚ) / q) := by
      rw [hB]; field_simp
    rw [e, hZ]
    push_cast
    ring
  exact core _ p _ hp hcop _ hM ⟨N * ((∏ r ∈ (P k).erase p, r : ℕ) : ℤ) - Z, by ring⟩ hd
