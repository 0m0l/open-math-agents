import OMAStatements.S_oeis_a208884

/-!
Reduction of A208884: every odd `m` occurs as `a n`. H1 is the finite range `m ≤ 303`, checked by
running the sequence (the first occurrence of each odd `m ≤ 303` is at some `n ≤ 74217`). H2 is
the open tail `m > 303`.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a208884_R1

open OMA.S_oeis_a208884

def H1 : Prop := ∀ m : ℕ, m ≤ 303 → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

def H2 : Prop := ∀ m : ℕ, 303 < m → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a208884.main := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 303 m with h | h
  · exact h2 m h hm
  · exact h1 m h hm

end OMA.R_oeis_a208884_R1
