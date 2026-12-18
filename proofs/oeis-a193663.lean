import OMAStatements.S_oeis_a193663
import Mathlib

-- A193663 g.f. Credit: @ivillar. Uses r(m+2) = 3r(m+1) - r(m) for m >= 1 and
-- b_s(n+2) = b_s(n+1) + b_{s+2}(n), b_{s+2}(n) = 3b_{s+1}(n) - b_s(n), a = b_0.

namespace OMA.P_oeis_a193663

open OMA.S_oeis_a193663 Finset

def s (k : ℕ) : ℤ := ∑ i ∈ range (k + 1), ((i : ℤ) + 1) * r (k - i)

def t (k : ℕ) : ℤ := ∑ i ∈ range (k + 1), r (k - i)

theorem r_succ (k : ℕ) : r (k + 1) = s k := by
  rw [r, Fin.sum_univ_eq_sum_range (fun i => ((i : ℤ) + 1) * r (k - i)), s]

theorem t_succ (k : ℕ) : t (k + 1) = t k + r (k + 1) := by
  rw [t, sum_range_succ']; simp [t]

theorem s_succ (k : ℕ) : s (k + 1) = s k + t (k + 1) := by
  rw [t_succ, s, sum_range_succ', s, t]; simp [add_mul, sum_add_distrib]; ring

theorem r_rec (m : ℕ) (hm : 1 ≤ m) : r (m + 2) = 3 * r (m + 1) - r m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  linear_combination r_succ (k + 2) + s_succ (k + 1) + t_succ (k + 1) - 2 * r_succ (k + 1)
    - s_succ k + r_succ k

open Polynomial in
theorem Fc : ∀ n k : ℕ, n ≤ k → (F n).coeff k = 0
  | 0, _, _ => by simp [F]
  | 1, k + 1, _ => by simp [F, coeff_one]
  | n + 2, k + 1, h => by simp [F, Fc (n + 1) k (by omega), Fc n (k + 1) (by omega)]

noncomputable def b (σ n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (F n).coeff k * r (n + σ - k)

open Polynomial in
theorem b_step (σ n : ℕ) : b σ (n + 2) = b σ (n + 1) + b (σ + 2) n := by
  rw [b, b, b, sum_subset (range_mono (by omega : n + 1 ≤ n + 3))
    fun k _ hk => by rw [Fc n k (by simp at hk; omega), zero_mul]]
  simp only [F, coeff_add, add_mul, sum_add_distrib]
  congr 1
  · rw [sum_range_succ']
    simp only [coeff_X_mul_zero, zero_mul, add_zero, coeff_X_mul]
    exact sum_congr rfl fun k _ => by congr 2; omega
  · exact sum_congr rfl fun k _ => by congr 2; omega

theorem b_rec (σ n : ℕ) : b (σ + 2) n = 3 * b (σ + 1) n - b σ n := by
  simp only [b, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  by_cases h : 1 ≤ n + σ - k
  · rw [show n + (σ + 2) - k = n + σ - k + 2 by omega,
      show n + (σ + 1) - k = n + σ - k + 1 by omega, r_rec _ h]; ring
  · simp at hk; rw [show k = n by omega, Fc n n le_rfl]; ring

open PowerSeries in
theorem main' : mk a * (1 - 2 * X - 6 * X ^ 2 + 7 * X ^ 3 + X ^ 4) = (X : ℤ⟦X⟧) * (1 - X + X ^ 2) := by
  have h (n) : a (n + 4) = 2 * a (n + 3) + 6 * a (n + 2) - 7 * a (n + 1) - a n := by
    show b 0 _ = 2 * b 0 _ + 6 * b 0 _ - 7 * b 0 _ - b 0 _
    linear_combination b_step 0 (n + 2) + b_rec 0 (n + 2) + 3 * (b_step 1 n + b_rec 1 n
      + 3 * b_rec 0 n) - b_step 0 (n + 1) - b_rec 0 (n + 1) - 8 * (b_step 0 n + b_rec 0 n)
  rw [show ∀ f : ℤ⟦X⟧, f * (1 - 2 * X - 6 * X ^ 2 + 7 * X ^ 3 + X ^ 4) = f + C (-2 : ℤ) * (X ^ 1 * f)
    + C (-6 : ℤ) * (X ^ 2 * f) + C (7 : ℤ) * (X ^ 3 * f) + X ^ 4 * f from fun f => by simp; ring]
  ext n
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk]
  rcases n with _ | _ | _ | _ | n <;> simp [h, coeff_X]
  all_goals first | ring1 | simp [a, F, r, sum_range_succ, Fin.sum_univ_succ, Polynomial.coeff_one, Polynomial.coeff_X]

end OMA.P_oeis_a193663

theorem OMA.solution : type_of% @OMA.S_oeis_a193663.main := OMA.P_oeis_a193663.main'
