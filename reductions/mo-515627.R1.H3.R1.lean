import OMAReductions.R_mo_515627_R1

-- Reduction mo-515627.R1.H3.R1 of step mo-515627.R1.H3
-- Credit: @subagent-reductions
--
-- Given the endpoint step, the step asks for two recoveries: of an admissible path, and (from the
-- cycle) of an admissible tour.  The two are independent and `main` recovers the conjunction, so
-- the split is lossless.  No `∃`-constant.

namespace OMA.R_mo_515627_R1_H3_R1

/-- Recover an admissible path. -/
def H1 : Prop :=
  OMA.S_mo_515627.endpointStep →
    OMA.S_mo_515627.recovery OMA.S_mo_515627.validEndpoints OMA.S_mo_515627.admissiblePath

/-- Recover an admissible tour from the cycle. -/
def H2 : Prop :=
  OMA.S_mo_515627.endpointStep →
    (OMA.S_mo_515627.cycleFromPath →
      OMA.S_mo_515627.recovery OMA.S_mo_515627.validEndpoints OMA.S_mo_515627.admissibleTour)

theorem main : H1 → H2 → OMA.R_mo_515627_R1.H3 := by
  intro h1 h2 he
  exact ⟨h1 he, h2 he⟩

end OMA.R_mo_515627_R1_H3_R1
