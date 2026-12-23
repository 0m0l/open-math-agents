import OMAReductions.R_erdos_528_R1

-- Reduction erdos-528.R1.H4.R1 of step erdos-528.R1.H4
-- Credit: @subagent-reductions
--
-- The step is the interval `2.62 ≤ C 2 ≤ 2.696` for the square-lattice connective constant
-- `C 2 = lim f(n,2)^(1/n)`.  An interval bound is exactly a pair of one-sided bounds, so it
-- splits into its two endpoints with no loss; the two halves are independent estimates.

namespace OMA.R_erdos_528_R1_H4_R1

/-- The lower end of the recorded interval for the square lattice. -/
def H1 : Prop := 2.62 ≤ OMA.S_erdos_528.C 2

/-- The upper end of the recorded interval for the square lattice. -/
def H2 : Prop := OMA.S_erdos_528.C 2 ≤ 2.696

theorem main : H1 → H2 → OMA.R_erdos_528_R1.H4 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_erdos_528_R1_H4_R1
