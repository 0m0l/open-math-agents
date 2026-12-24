import OMAReductions.R_oeis_a328899_R1

-- Reduction oeis-a328899.R1.H4.R1 of step oeis-a328899.R1.H4
-- Credit: @subagent-reductions
--
-- Terms 35-37 of the record list.  Three independent values, split with no loss.
-- No monotonicity is involved: this is conjunction elimination at the top level of
-- the step, so every hypothesis is implied back by `main` and nothing is lost.

namespace OMA.R_oeis_a328899_R1_H4_R1

/-- Term 35. -/
def H1 : Prop := OMA.S_oeis_a328899.a 35 = 7560

/-- Term 36. -/
def H2 : Prop := OMA.S_oeis_a328899.a 36 = 9240

/-- Term 37. -/
def H3 : Prop := OMA.S_oeis_a328899.a 37 = 10080

theorem main : H1 → H2 → H3 → OMA.R_oeis_a328899_R1.H4 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a328899_R1_H4_R1
