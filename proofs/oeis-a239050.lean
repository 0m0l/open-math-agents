import OMAStatements.S_oeis_a239050
import Mathlib
open ArithmeticFunction
-- Write n = 3^e m with 3 ∤ m. Multiplicativity and σ(3^(e+1)) = 3 σ(3^e) + 1 reduce the identity to
-- σ(3^e) = 1, that is 3^e = 1.
theorem OMA.solution : type_of% @OMA.S_oeis_a239050.main := by
  intro n hn
  have hp : Nat.Prime 3 := by norm_num
  have s k : sigma 1 (3 ^ (k + 1)) = 3 * sigma 1 (3 ^ k) + 1 := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
      Finset.mul_sum]
    simp [pow_succ, mul_comm]
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by simp)
  have c j : Nat.Coprime (3 ^ j) m := (hp.coprime_iff_not_dvd.2 hm).pow_left j
  rw [OMA.S_oeis_a239050.a, ← mul_assoc 3, ← pow_succ',
    isMultiplicative_sigma.map_mul_of_coprime (c _),
    isMultiplicative_sigma.map_mul_of_coprime (c _), s, ← mul_assoc,
    Nat.mul_left_inj (sigma_pos 1 m (by rintro rfl; simp at hm)).ne',
    show 4 * sigma 1 (3 ^ e) = 3 * sigma 1 (3 ^ e) + 1 ↔ sigma 1 (3 ^ e) = 1 by omega,
    sigma_eq_one_iff]
  rcases e with _ | j
  · simp [hm]
  · simp [(dvd_pow_self 3 j.succ_ne_zero).mul_right m]
