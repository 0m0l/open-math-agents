import OMAReductions.R_oeis_a242085_R1
import Mathlib

open OMA.S_oeis_a242085

-- Credit: @jeonbik

theorem OMA.solution : OMA.R_oeis_a242085_R1.H1 := by
  intro n hn1 hn4
  interval_cases n
  · exact lt_of_le_of_lt (Nat.sInf_le (show (1 : ℕ) ∈
      {k : ℕ | 0 < k ∧ ¬ 3 ∣ k ∧
        ((2 * k * 3 ^ 1 - 1) * (2 * k * 3 ^ 1) - 1).Prime} by
      refine ⟨by norm_num, by norm_num, ?_⟩
      norm_num)) (by norm_num)
  · exact lt_of_le_of_lt (Nat.sInf_le (show (2 : ℕ) ∈
      {k : ℕ | 0 < k ∧ ¬ 3 ∣ k ∧
        ((2 * k * 3 ^ 2 - 1) * (2 * k * 3 ^ 2) - 1).Prime} by
      refine ⟨by norm_num, by norm_num, ?_⟩
      norm_num)) (by norm_num)
  · exact lt_of_le_of_lt (Nat.sInf_le (show (1 : ℕ) ∈
      {k : ℕ | 0 < k ∧ ¬ 3 ∣ k ∧
        ((2 * k * 3 ^ 3 - 1) * (2 * k * 3 ^ 3) - 1).Prime} by
      refine ⟨by norm_num, by norm_num, ?_⟩
      norm_num)) (by norm_num)
  · exact lt_of_le_of_lt (Nat.sInf_le (show (2 : ℕ) ∈
      {k : ℕ | 0 < k ∧ ¬ 3 ∣ k ∧
        ((2 * k * 3 ^ 4 - 1) * (2 * k * 3 ^ 4) - 1).Prime} by
      refine ⟨by norm_num, by norm_num, ?_⟩
      norm_num)) (by norm_num)
