import OMAStatements.S_oeis_a159856
import Mathlib

namespace OMAA159856Helpers

open OMA.S_oeis_a159856

theorem T_zero_of_lt : ∀ n k : ℕ, n < k → T n k = 0
  | 0, k + 1, _ => by simp [T]
  | n + 1, k + 1, h => by
    rw [T, T_zero_of_lt n (k + 1) (by omega), T_zero_of_lt n k (by omega)]
    ring

theorem sign : ∀ n k : ℕ, 0 ≤ (-1 : ℤ) ^ k * T n k
  | n, 0 => by simp [T]; omega
  | 0, k + 1 => by simp [T]
  | n + 1, k + 1 => by
    have := sign n (k + 1)
    have := sign n k
    rw [T, pow_succ] at *
    linarith

def P (n m : ℕ) : ℤ := ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * T n k

theorem S_closed (n : ℕ) : 4 * P n (n + 1) = 3 ^ (n + 1) + 2 * n + 1 := by
  induction n with
  | zero => simp [P, T]
  | succ n ih =>
    have h : P (n + 1) (n + 2) = 2 * P n (n + 2) + P n (n + 1) - n := by
      simp only [P, Finset.sum_range_succ' _ (n + 1)]
      simp only [T]
      ring_nf
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
      push_cast
      ring
    have z : P n (n + 2) = P n (n + 1) := by
      simp [P, Finset.sum_range_succ _ (n + 1), T_zero_of_lt]
    rw [h, z]
    push_cast
    linear_combination 3 * ih

end OMAA159856Helpers

open OMA.S_oeis_a159856 OMAA159856Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a159856.main := by
  intro n
  have h : (∑ k ∈ Finset.range (n + 1), |T n k| : ℤ) = P n (n + 1) :=
    Finset.sum_congr rfl fun k _ => by rw [← abs_of_nonneg (sign n k)]; simp
  rw [h, eq_div_iff (by norm_num)]
  exact_mod_cast (S_closed n).symm ▸ mul_comm (P n (n + 1)) 4
