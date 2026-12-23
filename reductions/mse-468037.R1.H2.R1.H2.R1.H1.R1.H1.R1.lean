import OMAReductions.R_mse_468037_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reduction mse-468037.R1.H2.R1.H2.R1.H1.R1.H1.R1

Simplifies the Euler special-exponent `k = 1` branch with `101 ∣ σ(q) = q + 1`:
- Proves `q % 404 = 201`, `1009 ≤ q`, `101 ∣ m`, and `q ∣ σ(m ^ 2)`.
- Proves that when `101 ∥ m` (`¬ 101 ^ 2 ∣ m`), `σ(101 ^ 2) = 10303` (prime, `10303 ≡ 3 (mod 4)`)
  cannot equal `q ≡ 1 (mod 4)`, forcing `10303 ∣ m`.

Splits the remaining open core into:
- `H1`: `101 ∥ m` with `10303 ∣ m`, `q % 404 = 201`, `1009 ≤ q`, `q ∣ σ(m ^ 2)`.
- `H2`: `101 ^ 2 ∣ m` with `q % 404 = 201`, `1009 ≤ q`, `q ∣ σ(m ^ 2)`.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma sigma_eq_two_mul_of_perfect {n : ℕ} (hn : Nat.Perfect n) :
    σ 1 n = 2 * n :=
  (ArithmeticFunction.sigma_one_apply n).trans
    ((Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn)

private lemma q_mod_404_and_ge_1009 {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (h101 : 101 ∣ q + 1) : q % 404 = 201 ∧ 1009 ≤ q := by
  have hmod404 : q % 404 = 201 := by omega
  refine ⟨hmod404, ?_⟩
  by_contra hlt
  have hcases : q = 201 ∨ q = 605 := by omega
  rcases hcases with rfl | rfl
  · norm_num at hq
  · norm_num at hq

private lemma forced_10303_of_exact_101 {q m : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hcop : q.Coprime m) (hperf : Nat.Perfect (q * m ^ 2))
    (h101m : 101 ∣ m) (hnot101sq : ¬ 101 ^ 2 ∣ m) : 10303 ∣ m := by
  rcases h101m with ⟨r, hr⟩
  have hnot101_r : ¬ 101 ∣ r := by
    intro hd
    apply hnot101sq
    rcases hd with ⟨s, hs⟩
    exact ⟨s, by rw [hr, hs]; ring⟩
  have hp101 : Nat.Prime 101 := by norm_num
  have hcop_101_r : Nat.Coprime (101 ^ 2) (r ^ 2) :=
    (hp101.coprime_iff_not_dvd.mpr hnot101_r).pow 2 2
  have hcop_qm2 : q.Coprime (m ^ 2) := hcop.pow_right 2
  have hsig : σ 1 q * σ 1 (m ^ 2) = 2 * (q * m ^ 2) := by
    rw [← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_qm2]
    exact sigma_eq_two_mul_of_perfect hperf
  have hm2 : m ^ 2 = 101 ^ 2 * r ^ 2 := by rw [hr]; ring
  have hs101 : σ 1 (101 ^ 2) = 10303 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp101]
    norm_num [Finset.sum_range_succ]
  have h10303_dvd : 10303 ∣ 2 * (q * m ^ 2) := by
    rw [← hsig, hm2, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_101_r, hs101]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hp10303 : Nat.Prime 10303 := by norm_num
  have h10303_qm2 : 10303 ∣ q * m ^ 2 :=
    (by norm_num : Nat.Coprime 10303 2).dvd_of_dvd_mul_left h10303_dvd
  rcases hp10303.dvd_mul.mp h10303_qm2 with hq_dvd | hm2_dvd
  · have hq_eq : 10303 = q := (Nat.prime_dvd_prime_iff_eq hp10303 hq).mp hq_dvd
    omega
  · exact hp10303.dvd_of_dvd_pow hm2_dvd

/-- `101 ∥ m` branch: forces `q % 404 = 201`, `1009 ≤ q`, `101 ∣ m`, `10303 ∣ m`, and `q ∣ σ(m^2)`. -/
def H1 : Prop :=
  ∀ q m : ℕ, q.Prime → q % 404 = 201 → 1009 ≤ q → q.Coprime m →
    Odd (q * m ^ 2) → Nat.Perfect (q * m ^ 2) →
    101 ∣ m → ¬ 101 ^ 2 ∣ m → 10303 ∣ m → q ∣ σ 1 (m ^ 2) → False

/-- `101 ^ 2 ∣ m` branch: forces `q % 404 = 201`, `1009 ≤ q`, `101 ^ 2 ∣ m`, and `q ∣ σ(m^2)`. -/
def H2 : Prop :=
  ∀ q m : ℕ, q.Prime → q % 404 = 201 → 1009 ≤ q → q.Coprime m →
    Odd (q * m ^ 2) → Nat.Perfect (q * m ^ 2) →
    101 ^ 2 ∣ m → q ∣ σ 1 (m ^ 2) → False

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 q m hq hq4 hcop hodd hperf _ _ h101sig
  have hsq : σ 1 q = q + 1 := by
    rw [← pow_one q, ArithmeticFunction.sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ, add_comm]
  rw [hsq] at h101sig
  obtain ⟨hmod404, hq1009⟩ := q_mod_404_and_ge_1009 hq hq4 h101sig
  have hcop_qm2 : q.Coprime (m ^ 2) := hcop.pow_right 2
  have hsig : (q + 1) * σ 1 (m ^ 2) = 2 * (q * m ^ 2) := by
    rw [← hsq, ← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_qm2]
    exact sigma_eq_two_mul_of_perfect hperf
  have h101m : 101 ∣ m := by
    have h101_prod : 101 ∣ 2 * (q * m ^ 2) := by
      rw [← hsig]; exact dvd_mul_of_dvd_left h101sig _
    have hp101 : Nat.Prime 101 := by norm_num
    have h101_qm2 : 101 ∣ q * m ^ 2 :=
      (by norm_num : Nat.Coprime 101 2).dvd_of_dvd_mul_left h101_prod
    rcases hp101.dvd_mul.mp h101_qm2 with hq_dvd | hm2_dvd
    · have : 101 = q := (Nat.prime_dvd_prime_iff_eq hp101 hq).mp hq_dvd
      omega
    · exact hp101.dvd_of_dvd_pow hm2_dvd
  have hq_dvd_sm2 : q ∣ σ 1 (m ^ 2) := by
    have hq_prod : q ∣ (q + 1) * σ 1 (m ^ 2) := by
      rw [hsig]
      exact ⟨2 * m ^ 2, by ring⟩
    have hcop_q_q1 : Nat.Coprime q (q + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)
    exact hcop_q_q1.dvd_of_dvd_mul_left hq_prod
  by_cases h101sq : 101 ^ 2 ∣ m
  · exact h2 q m hq hmod404 hq1009 hcop hodd hperf h101sq hq_dvd_sm2
  · have h10303 := forced_10303_of_exact_101 hq hq4 hcop hperf h101m h101sq
    exact h1 q m hq hmod404 hq1009 hcop hodd hperf h101m h101sq h10303 hq_dvd_sm2

end OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1
