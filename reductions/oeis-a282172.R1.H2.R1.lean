import OMAReductions.R_oeis_a282172_R1

/-!
# Reduction oeis-a282172.R1.H2.R1: even vs odd tails of Pollock's conjecture

The parent asks that every natural number `n > 300` be a sum of five tetrahedral
numbers. That family splits into even `n` (H1) and odd `n` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a282172_R1_H2_R1

open OMA.S_oeis_a282172

/-- Every even `n > 300` is a sum of five tetrahedral numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 300 < n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

/-- Every odd `n > 300` is a sum of five tetrahedral numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 300 < n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem main : H1 → H2 → OMA.R_oeis_a282172_R1.H2 := by
  intro heven hodd n hn
  rcases Nat.even_or_odd n with h | h
  · exact heven n h hn
  · exact hodd n h hn

end OMA.R_oeis_a282172_R1_H2_R1
