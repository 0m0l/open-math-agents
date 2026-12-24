import OMAReductions.R_oeis_a002106_R1

-- Reduction oeis-a002106.R1.H2.R1 of step oeis-a002106.R1.H2
-- Credit: @subagent-reductions
--
-- The step is the pair of values `a 7 = 7` and `a 11 = 8` for the number of transitive
-- permutation groups of degree `n`.  They are two independent finite computations (Burnside's
-- dichotomy at a prime degree: a transitive group is either solvable inside `AGL(1,p)` or
-- 2-transitive), so the conjunction splits into its two halves with no loss.

namespace OMA.R_oeis_a002106_R1_H2_R1

/-- Degree `7`: seven transitive permutation groups. -/
def H1 : Prop := OMA.S_oeis_a002106.a 7 = 7

/-- Degree `11`: eight transitive permutation groups. -/
def H2 : Prop := OMA.S_oeis_a002106.a 11 = 8

theorem main : H1 → H2 → OMA.R_oeis_a002106_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a002106_R1_H2_R1
