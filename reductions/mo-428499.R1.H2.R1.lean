import OMAReductions.R_mo_428499_R1

-- Reduction mo-428499.R1.H2.R1 of step mo-428499.R1.H2
-- Credit: @subagent-reductions
--
-- The step says that the orbit type is finite and that it has exactly 66487028062294 elements.
-- The two halves are independent (the cardinality presupposes finiteness only through `Nat.card`),
-- and `main` recovers the conjunction, so the split is lossless.  No `∃`-constant.

namespace OMA.R_mo_428499_R1_H2_R1

/-- The orbit type is finite. -/
def H1 : Prop := Finite OMA.S_mo_428499.TreeOrbit

/-- The explicit count of orbits. -/
def H2 : Prop := Nat.card OMA.S_mo_428499.TreeOrbit = 66487028062294

theorem main : H1 → H2 → OMA.R_mo_428499_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_428499_R1_H2_R1
