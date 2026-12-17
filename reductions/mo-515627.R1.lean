import OMAStatements.S_mo_515627

namespace OMA.R_mo_515627_R1

open OMA.S_mo_515627

/-- Pin the retained endpoint in a graph smaller by one vertex. -/
def H1 : Prop := endpointStep

/-- Recover any cycle optimum by closing a minimum reweighted path. -/
def H2 : Prop := cycleFromPath

/-- Implement the endpoint reduction in the polynomial register model. -/
def H3 : Prop := endpointStep →
  recovery validEndpoints admissiblePath ∧ (cycleFromPath → recovery validEndpoints admissibleTour)

/-- Recover a tour given just the arbitrary optimum cycle-edge oracle. -/
def H4 : Prop := recovery validOracle admissibleTour

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_515627.main := by
  intro hp hc hpr hcr
  obtain ⟨path, cycle⟩ := hpr hp
  exact ⟨path, cycle hc, hcr⟩

end OMA.R_mo_515627_R1
