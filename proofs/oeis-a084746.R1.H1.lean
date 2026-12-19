import OMAReductions.R_oeis_a084746_R1
import Mathlib

/-! Finite half: explicit exponents `k ≤ 3` with `n^k - k` prime for `2 ≤ n ≤ 10`
(`2, 2, 3, 23, 5, 47, 7, 79, 997`). -/

theorem OMA.solution : OMA.R_oeis_a084746_R1.H1 := by
  intro n h2 h10
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
