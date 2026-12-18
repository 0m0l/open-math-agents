import OMAStatements.S_oeis_a112032
import Mathlib

open PowerSeries OMA.S_oeis_a112032 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a112032.main := by
  have D {x : ℚ} {M : ℤ} {k} (h : x * 2 ^ k = 2 * M + 1) : x.den = 2 ^ k := by
    rw [eq_div_of_mul_eq (by positivity) h]
    exact_mod_cast Rat.den_div_eq_of_coprime (b := 2 ^ k) (by positivity)
      (by simpa using (odd_two_mul_add_one M).natAbs.coprime_two_right.pow_right k)
  have T k : c (k + 2) = c k / -2 := by
    simp only [c, Nat.add_div_right _ two_pos, Nat.even_add_one, not_not]; ring
  have E {n k} {M : ℤ} (h : s n * 2 ^ k = 2 * M + 1) :
      s (n + 2) * 2 ^ (k + 1) = 2 * (2 ^ k - M - 1 : ℤ) + 1 := by
    rw [s, sum_range_succ', sum_range_succ']
    push_cast [T, ← sum_div]
    rw [← s]
    norm_num [c]
    linear_combination -h
  have R n : a (n + 2) = 2 * a n := by
    obtain ⟨k, M, h⟩ : ∃ k, ∃ M : ℤ, s n * 2 ^ k = 2 * M + 1 :=
      Nat.twoStepInduction ⟨2, 1, by norm_num [s, c]⟩ ⟨0, 0, by norm_num [s, c, sum_range_succ]⟩
        (fun n ⟨k, M, h⟩ _ => ⟨_, _, E h⟩) n
    rw [a, a, D h, D (E h), pow_succ']
  use fun n hn => by simpa [hn] using R (n - 2)
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  ext (_ | _ | n) <;> simp [mul_sub, ← map_ofNat C, mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X, R] <;>
    norm_num [a, s, c, sum_range_succ]
