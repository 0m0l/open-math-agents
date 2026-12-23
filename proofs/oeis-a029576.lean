import OMAStatements.S_oeis_a029576
import Mathlib

open OMA.S_oeis_a029576

private lemma hS : ∀ k, S k = 9 ^ k * (k.factorial : ℚ) *
    (1 - ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j / (9 ^ j * (j.factorial : ℚ)))
  | 0 => by simp [S]
  | k + 1 => by rw [S, hS k, Finset.sum_range_succ _ (k + 1), Nat.factorial_succ]; push_cast; field_simp; ring

private lemma Spos : ∀ k, 1 ≤ S (k + 1)
  | 0 => by norm_num [S]
  | k + 1 => by
    have := Spos k; rw [S]
    rcases neg_one_pow_eq_or ℚ (k + 2) with h | h <;> rw [h] <;>
      nlinarith [show (0 : ℚ) ≤ k from Nat.cast_nonneg k]

theorem OMA.solution : type_of% @OMA.S_oeis_a029576.main := by
  refine ⟨fun n hn hm => ?_, fun k hk => ?_⟩
  · rcases n with _ | m; · omega
    simp [a, show (m + 1) / 9 = m / 9 by omega, Nat.factorial_succ]; ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have h1 := hS (j + 1); have h2 := hS (j + 2); have hp := Spos j
    have hs : 1 - ∑ i ∈ Finset.range (j + 2), (-1 : ℚ) ^ i / (9 ^ i * (i.factorial : ℚ)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1; linarith
    simp only [a, show 9 * (j + 2) / 9 = j + 2 by omega,
      show (9 * (j + 2) - 1) / 9 = j + 1 by omega, show j + 2 - 1 = j + 1 by omega]
    rw [h2, h1, ← Nat.mul_factorial_pred (by omega : 9 * (j + 2) ≠ 0), Nat.factorial_succ (j + 1)]
    push_cast; field_simp; ring
