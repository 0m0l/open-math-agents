import OMAReductions.R_oeis_a095371_R1

-- Reduction oeis-a095371.R1.H1.R1 of step oeis-a095371.R1.H1
-- Credit: @subagent-reductions
--
-- The smallest three record values.  Three independent explicit constructions, split with no loss.
-- No monotonicity is involved: this is conjunction elimination at the top level of
-- the step, so every hypothesis is implied back by `main` and nothing is lost.

namespace OMA.R_oeis_a095371_R1_H1_R1

/-- Degree 24. -/
def H1 : Prop := OMA.S_oeis_a095371.a 24 = 73

/-- Degree 25. -/
def H2 : Prop := OMA.S_oeis_a095371.a 25 = 94

/-- Degree 26. -/
def H3 : Prop := OMA.S_oeis_a095371.a 26 = 99

theorem main : H1 → H2 → H3 → OMA.R_oeis_a095371_R1.H1 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a095371_R1_H1_R1
