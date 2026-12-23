import OMAReductions.R_oeis_a002106_R1

-- Reduction oeis-a002106.R1.H3.R1 of step oeis-a002106.R1.H3
-- Credit: @subagent-reductions
--
-- The step groups the transitive permutation group counts at the intermediate composite degrees
-- `6, 8, 9, 10`.  The four values are independent finite classifications (one per degree), so the
-- four-fold conjunction splits into its four conjuncts with no loss; each becomes its own step.

namespace OMA.R_oeis_a002106_R1_H3_R1

/-- Degree `6`: sixteen transitive permutation groups. -/
def H1 : Prop := OMA.S_oeis_a002106.a 6 = 16

/-- Degree `8`: fifty transitive permutation groups. -/
def H2 : Prop := OMA.S_oeis_a002106.a 8 = 50

/-- Degree `9`: thirty-four transitive permutation groups. -/
def H3 : Prop := OMA.S_oeis_a002106.a 9 = 34

/-- Degree `10`: forty-five transitive permutation groups. -/
def H4 : Prop := OMA.S_oeis_a002106.a 10 = 45

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002106_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a002106_R1_H3_R1
