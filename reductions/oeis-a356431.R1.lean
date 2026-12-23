import OMAStatements.S_oeis_a356431
import Mathlib

/-! The statement is a conjunction of two independent claims of the OEIS entry: the sequence is a
permutation of the positive integers, and its only fixed points are the first two terms. The
reduction separates them, so that the permutation claim can be settled on its own. -/

namespace OMA.R_oeis_a356431_R1
open OMA.S_oeis_a356431

/-- The sequence is a permutation of the positive integers. -/
def H1 : Prop := Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- The only indices `n` with `a n = n` are `1` and `2`. -/
def H2 : Prop := {n : ℕ | 1 ≤ n ∧ a n = n} = (({1, 2} : Finset ℕ) : Set ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356431.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a356431_R1
