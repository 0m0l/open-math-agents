import OMAStatements.S_oeis_a362460
import Mathlib

open OMA.S_oeis_a362460

namespace OMA.R_oeis_a362460_R1

/-- Finite computational check: the first twelve terms of A362460 are 0 or 1. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 12 → a362460 n = 0 ∨ a362460 n = 1

/-- Remaining open case: every later term of A362460 is 0 or 1. -/
def H2 : Prop := ∀ n : ℕ, 12 < n → a362460 n = 0 ∨ a362460 n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362460.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 12
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a362460_R1
