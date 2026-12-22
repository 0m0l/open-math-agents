import OMAReductions.R_oeis_a110076_R1_H2_R1
import Mathlib

open OMA.S_oeis_a110076

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  simp [add_comm]

private lemma sigma_mul_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ArithmeticFunction.sigma 1 (p * q) = (p + 1) * (q + 1) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_one_prime hp, sigma_one_prime hq]

private lemma sigma_mul_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ArithmeticFunction.sigma 1 (p * (q * r)) = (p + 1) * ((q + 1) * (r + 1)) := by
  have hc_qr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have hc_p_qr : Nat.Coprime p (q * r) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hp hq).mpr hpq) ((Nat.coprime_primes hp hr).mpr hpr)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc_p_qr,
    sigma_one_prime hp, sigma_mul_two hq hr hqr]

private lemma pos_a_of_witness (n m : ℕ) (hm_pos : 0 < m) (hm_le : m ≤ 10 ^ n)
    (hsig : ArithmeticFunction.sigma 1 m = 10 ^ n) : 0 < a n := by
  unfold a
  exact lt_of_lt_of_le hm_pos (Nat.le_findGreatest hm_le hsig)

theorem OMA.solution : OMA.R_oeis_a110076_R1_H2_R1.H1 := by
  intro n hgt hle
  have hp3 : Nat.Prime 3 := by norm_num
  have hp199 : Nat.Prime 199 := by norm_num
  have hp1249 : Nat.Prime 1249 := by norm_num
  have hp1999 : Nat.Prime 1999 := by norm_num
  have hp79999 : Nat.Prime 79999 := by norm_num
  obtain ⟨m, hm_pos, hm_le, hsig⟩ :
      ∃ m : ℕ, 0 < m ∧ m ≤ 10 ^ n ∧ ArithmeticFunction.sigma 1 m = 10 ^ n := by
    rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8) with rfl | rfl | rfl
    · refine ⟨3 * (199 * 1249), by norm_num, by norm_num, ?_⟩
      rw [sigma_mul_three hp3 hp199 hp1249 (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · refine ⟨3 * (1249 * 1999), by norm_num, by norm_num, ?_⟩
      rw [sigma_mul_three hp3 hp1249 hp1999 (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · refine ⟨1249 * 79999, by norm_num, by norm_num, ?_⟩
      rw [sigma_mul_two hp1249 hp79999 (by norm_num)]
      norm_num
  exact pos_a_of_witness n m hm_pos hm_le hsig
