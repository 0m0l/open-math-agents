import OMAStatements.S_arxiv_2601_09447
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09447.main := by
  constructor
  · apply Nat.sInf_le
    refine ⟨[24, 10, 12, 20, 5, 15, 5, 8, 19, 17, 5, 10, 14, 7, 22, 17, 6, 13, 10, 21,
      23, 18, 11, 20, 6, 18, 24, 9, 7, 19, 5, 16, 23, 9, 15, 11, 18], rfl, by decide, by rfl⟩
  · apply Nat.sInf_le
    refine ⟨[26, 12, 8, 25, 10, 14, 26, 21, 18, 13, 8, 24, 9, 12, 8, 22, 4, 7, 23, 19,
      25, 11, 23, 16, 6, 11, 13, 9, 6, 22, 10, 14, 12, 18, 15, 24, 7, 14, 18, 21], rfl,
      by decide, by rfl⟩
