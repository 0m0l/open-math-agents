import OMAStatements.S_arxiv_2202_03361
import Mathlib
-- ID: arxiv-2202.03361
-- UTC: 2026-12-22T16:13:57Z
-- SHA: c1b2725d536c18e75d11fcf609c7374262bd8090
-- Model: unknown

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_03361.main := by
  intro m c r _ hinv d k l
  unfold OMA.S_arxiv_2202_03361.mulQSeries
  apply tsum_congr
  intro j
  rw [show d - l * k + (m : ℤ) * l ^ 2 - j =
      d - j - l * k + (m : ℤ) * l ^ 2 by ring, hinv (d - j) k l]
