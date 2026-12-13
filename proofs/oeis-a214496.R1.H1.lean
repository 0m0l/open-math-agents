import OMAReductions.R_oeis_a214496_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a214496_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; exact absurd h (lt_irrefl 0)
  · intro _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨31, by norm_num, by norm_num, by norm_num⟩
