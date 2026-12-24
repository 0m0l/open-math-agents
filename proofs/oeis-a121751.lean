import OMAStatements.S_oeis_a121751
import Mathlib

open OMA.S_oeis_a121751 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121751.main := by
  intro n hn
  obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2*i+7 ∨ n = 2*i+8 := ⟨(n-7)/2, by omega⟩ <;>
  simp [a, add_assoc, show ∀ c, (2*i+c)/2 = i+c/2 by omega] <;> ring
