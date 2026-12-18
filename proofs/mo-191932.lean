import OMAStatements.S_mo_191932
import Mathlib

open OMA.S_mo_191932 in
theorem OMA.solution : type_of% @OMA.S_mo_191932.main := by
  refine ⟨fun a b c d e f => ⟨by simp only [S]; ring, fun h1 h2 => ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [S]; linear_combination 24 * h1
  · simp only [Q] at h2; simp only [S]
    linear_combination (-56 * (2 * (a ^ 4 + b ^ 4 + c ^ 4) - 5 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2)) * h1 + (-56 * d * e * f) * h2
  · intro u hu
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [S, Q]
