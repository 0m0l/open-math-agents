import OMAStatements.S_oeis_a029576
import Mathlib

namespace OMA.S_oeis_a029576

open Finset

lemma h (k : ℕ) : S k = 9 ^ k * (k.factorial : ℚ) *
    (1 - ∑ j ∈ range (k + 1), (-1 : ℚ) ^ j / (9 ^ j * (j.factorial : ℚ))) := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [S, ih, sum_range_succ _ (k + 1), Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma p (k : ℕ) : 1 ≤ S (k + 1) := by
  induction k with
  | zero => norm_num [S]
  | succ k ih =>
    rw [S]
    have a : ((k : ℚ) + 1 + 1) ≥ 1 := by linarith [(Nat.cast_nonneg k : (0:ℚ) ≤ k)]
    have t : (-1 : ℚ) ^ (k + 1 + 1) ≤ 1 := by
      rcases neg_one_pow_eq_or ℚ (k + 1 + 1) with h | h <;> rw [h] <;> norm_num
    push_cast
    nlinarith [t]

theorem s : type_of% @main := by
  constructor
  · intro n h hm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h : (m + 1) / 9 = m / 9 := by omega
    simp only [a, Nat.add_sub_cancel, h, Nat.factorial_succ]
    push_cast
    ring
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have x : 9 * (j + 2) / 9 = j + 2 := by omega
    have b : (9 * (j + 2) - 1) / 9 = j + 1 := by omega
    have c : j + 2 - 1 = j + 1 := by omega
    have q := p j
    have u := h (j + 1)
    have v := h (j + 2)
    have n : (1 - ∑ i ∈ range (j + 1 + 1), (-1 : ℚ) ^ i / (9 ^ i * (i.factorial : ℚ))) ≠ 0 := by
      intro h0
      rw [h0] at u
      simp at u
      linarith
    have f : (9 * (j + 2)).factorial = (9 * (j + 2)) * (9 * (j + 2) - 1).factorial := by
      rw [show 9 * (j + 2) = (9 * (j + 2) - 1) + 1 by omega, Nat.factorial_succ]; simp
    simp only [a, x, b, c]
    rw [v, u, f]
    have w : (9 * (j + 2) - 1 + 1 : ℕ) = 9 * (j + 2) := by omega
    have k : ((9 * (j + 2) - 1 : ℕ) : ℚ) + 1 = 9 * ((j : ℚ) + 2) := by
      have t : ((9 * (j + 2) - 1 : ℕ) : ℚ) + 1 = ((9 * (j + 2) - 1 + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [t, w]; push_cast; ring
    have g : ((j + 2).factorial : ℚ) = ((j : ℚ) + 2) * ((j + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [g]
    have z : (9 : ℚ) ^ (j + 1) * ((j + 1).factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
end OMA.S_oeis_a029576

theorem OMA.solution : type_of% @OMA.S_oeis_a029576.main := OMA.S_oeis_a029576.s

