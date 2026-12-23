import OMAStatements.S_oeis_a289261
import Mathlib

-- Follows the merged proof by @Genbox: the inverse of the weight series satisfies a linear
-- recurrence (from multiplying by Pq), from which it is strictly increasing by strong induction.

namespace OMA.S_oeis_a289261

open PowerSeries

def w (n : ℕ) : ℕ := (13 * (n + 1)) / 8

noncomputable def Dq : PowerSeries ℚ := PowerSeries.mk fun n => (-1 : ℚ) ^ n * (w n : ℚ)

lemma den_eq : denominator ((13 : ℝ) / 8) = Dq := by
  ext n
  have : ⌊((n : ℝ) + 1) * (13 / 8)⌋ = w n := by
    rw [Int.floor_eq_iff]
    have h1 : (8 * w n : ℝ) ≤ 13 * (n + 1) := by exact_mod_cast (by unfold w; omega : 8 * w n ≤ 13 * (n + 1))
    have h2 : (13 * (n + 1) : ℝ) < 8 * w n + 8 := by exact_mod_cast (by unfold w; omega : 13 * (n + 1) < 8 * w n + 8)
    push_cast
    constructor <;> linarith
  simp [denominator, Dq, weight, this]

noncomputable def Pq : PowerSeries ℚ :=
  1 + C (2 : ℚ) * X ^ 1 + X ^ 2 - X ^ 8 - C (2 : ℚ) * X ^ 9 - X ^ 10

lemma Pq_coeff (k : ℕ) : coeff k Pq = (if k = 0 then 1 else 0) + 2 * (if k = 1 then 1 else 0) +
    (if k = 2 then 1 else 0) - (if k = 8 then 1 else 0) - 2 * (if k = 9 then 1 else 0) -
    (if k = 10 then 1 else 0) := by
  simp only [Pq, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X_pow]

lemma rec (n : ℕ) : coeff n Dq⁻¹ = coeff n Pq + (if 1 ≤ n then coeff (n - 1) Dq⁻¹ else 0) +
    (if 2 ≤ n then coeff (n - 2) Dq⁻¹ else 0) + (if 3 ≤ n then coeff (n - 3) Dq⁻¹ else 0) -
    (if 5 ≤ n then coeff (n - 5) Dq⁻¹ else 0) - (if 6 ≤ n then coeff (n - 6) Dq⁻¹ else 0) +
    2 * (if 8 ≤ n then coeff (n - 8) Dq⁻¹ else 0) := by
  have DP : Dq * Pq = 1 - X ^ 1 - X ^ 2 - X ^ 3 + X ^ 5 + X ^ 6 - C (2 : ℚ) * X ^ 8 := by
    rw [show Dq * Pq = Dq + C (2 : ℚ) * (X ^ 1 * Dq) + X ^ 2 * Dq
      - X ^ 8 * Dq - C (2 : ℚ) * (X ^ 9 * Dq) - X ^ 10 * Dq by unfold Pq; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', Dq, coeff_mk, coeff_one, coeff_X_pow]
    by_cases hn : n < 11
    · interval_cases n <;> simp [w] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have q0 : w (m + 11) = w (m + 3) + 13 := by unfold w; omega
      have q1 : w (m + 10) = w (m + 2) + 13 := by unfold w; omega
      have q2 : w (m + 9) = w (m + 1) + 13 := by unfold w; omega
      simp [q0, q1, q2, pow_succ]
      ring
  have h := congrArg (coeff n) (show Dq⁻¹ * (Dq * Pq) = Pq by
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [Dq, w]), one_mul])
  rw [DP, show Dq⁻¹ * (1 - X ^ 1 - X ^ 2 - X ^ 3 + X ^ 5 + X ^ 6 - C (2 : ℚ) * X ^ 8) = Dq⁻¹ -
    X ^ 1 * Dq⁻¹ - X ^ 2 * Dq⁻¹ - X ^ 3 * Dq⁻¹ + X ^ 5 * Dq⁻¹ + X ^ 6 * Dq⁻¹ - C (2 : ℚ) * (X ^ 8 * Dq⁻¹) by ring] at h
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul'] at h
  split_ifs at h ⊢ <;> linarith

lemma mono (n : ℕ) : 1 ≤ coeff n Dq⁻¹ ∧ coeff n Dq⁻¹ + 1 ≤ coeff (n + 1) Dq⁻¹ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 7
    · have t0 : coeff 0 Dq⁻¹ = 1 := by rw [rec, Pq_coeff]; norm_num
      interval_cases n <;> simp only [rec 1, rec 2, rec 3, rec 4, rec 5, rec 6, rec 7, t0, Pq_coeff] <;>
        norm_num
    · have r := rec (n + 1)
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      simp only [show k + 7 + 1 - 8 = k by omega, Nat.add_sub_cancel, Nat.reduceSubDiff,
        if_pos (show 8 ≤ k + 7 + 1 by omega), if_pos (show 6 ≤ k + 7 + 1 by omega),
        if_pos (show 5 ≤ k + 7 + 1 by omega), if_pos (show 3 ≤ k + 7 + 1 by omega),
        if_pos (show 2 ≤ k + 7 + 1 by omega), if_pos (show 1 ≤ k + 7 + 1 by omega)] at r
      have hc : -2 ≤ coeff (k + 7 + 1) Pq := by
        rw [Pq_coeff]; split_ifs <;> first | omega | norm_num
      have := ih k (by omega)
      have := ih (k + 1) (by omega)
      have := ih (k + 2) (by omega)
      have := ih (k + 3) (by omega)
      have := ih (k + 4) (by omega)
      have := ih (k + 5) (by omega)
      have := ih (k + 6) (by omega)
      constructor <;> linarith

end OMA.S_oeis_a289261

theorem OMA.solution : type_of% @OMA.S_oeis_a289261.main := by
  open OMA.S_oeis_a289261 in
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold a
  rw [den_eq]
  linarith [(mono n).2]
