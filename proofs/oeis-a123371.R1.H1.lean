import OMAReductions.R_oeis_a123371_R1
import Mathlib

/-! Finite half: `k = 3, 3, 3, 4` give the primes `7, 37, 277, 18701` for `n = 1, 2, 3, 4`. -/

theorem OMA.solution : OMA.R_oeis_a123371_R1.H1 := by
  intro n h1 h4
  interval_cases n
  · exact ⟨3, by norm_num, by decide⟩
  · exact ⟨3, by norm_num, by decide⟩
  · exact ⟨3, by norm_num, by norm_num [Finset.sum_Icc_succ_top]⟩
  · exact ⟨4, by norm_num, by norm_num [Finset.sum_Icc_succ_top]⟩
