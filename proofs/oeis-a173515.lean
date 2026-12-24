import OMAStatements.S_oeis_a173515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a173515.main := by
  intro N
  refine ⟨(N + 1) ^ 3, ?_, 6 * (N + 1), 8 * (N + 1), 9 * (N + 1), by positivity, by positivity, by positivity, by ring⟩
  nlinarith [Nat.zero_le N, sq_nonneg (N + 1)]
