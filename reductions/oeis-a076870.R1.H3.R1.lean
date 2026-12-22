import OMAReductions.R_oeis_a076870_R1

-- Reduction oeis-a076870.R1.H3.R1 of step oeis-a076870.R1.H3
-- Credit: @subagent-reductions
--
-- The large dimensions: the last three minimal design sizes.  Three independent values,
-- so the conjunction splits into its three conjuncts with no loss.
-- No monotonicity is involved: this is conjunction elimination at the top level of
-- the step, so every hypothesis is implied back by `main` and nothing is lost.

namespace OMA.R_oeis_a076870_R1_H3_R1

/-- Degree six. -/
def H1 : Prop := OMA.S_oeis_a076870.a 6 = 42

/-- Degree seven. -/
def H2 : Prop := OMA.S_oeis_a076870.a 7 = 48

/-- Degree eight. -/
def H3 : Prop := OMA.S_oeis_a076870.a 8 = 96

theorem main : H1 → H2 → H3 → OMA.R_oeis_a076870_R1.H3 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a076870_R1_H3_R1
