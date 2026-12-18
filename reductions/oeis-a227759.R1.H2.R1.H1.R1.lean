import OMAReductions.R_oeis_a227759_R1_H2_R1

/-!
# Reduction oeis-a227759.R1.H2.R1.H1.R1: even vs odd composite non-cancellation

The parent asks that the integer A227758 value `f n` never vanishes at a
positive composite. Those composites split into the even family (H1) and the
odd family (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a227759_R1_H2_R1_H1_R1

open OMA.S_oeis_a227759

/-- The integer A227758 value never vanishes at a positive even composite. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ¬ n.Prime → OMA.S_oeis_a227759.f n ≠ 0

/-- The integer A227758 value never vanishes at a positive odd composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ n.Prime → OMA.S_oeis_a227759.f n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a227759_R1_H2_R1.H1 := by
  intro heven hodd n hn hnp
  rcases Nat.even_or_odd n with h | h
  · exact heven n hn h hnp
  · exact hodd n hn h hnp

end OMA.R_oeis_a227759_R1_H2_R1_H1_R1
