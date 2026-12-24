import OMAStatements.S_arxiv_2105_06472
import Mathlib

-- ID: arxiv-2105.06472
-- UTC: 2026-12-22T14:45:27Z
-- SHA: 35d2f617f2c6c6a9601e2a680c9cf45875048a71
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06472.main := by
  intro a b c d A h
  constructor
  · rw [Matrix.inv_def, h, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · simp [A, Matrix.det_fin_two] at h
    linarith
