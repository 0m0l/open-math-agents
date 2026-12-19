import OMAStatements.S_oeis_a188786
import Mathlib

open OMA.S_oeis_a188786 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188786.main := by
  have hs : shapes = [(8, 2, 0, 0, 0), (48, 1, 1, 0, 0)] := by decide +kernel
  have R : ∀ k, sequence (k+7) = 5*sequence (k+6) - 10*sequence (k+5) + 10*sequence (k+4) - 5*sequence (k+3) + sequence (k+2) := fun k => by
    simp (disch := omega) [S_oeis_a188786.sequence, hs, placed, Nat.cast_sub]
    ring
  refine ⟨fun n => ?_, R⟩
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> decide +kernel
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simp (disch := omega) [lag, numerator, R]
    ring
