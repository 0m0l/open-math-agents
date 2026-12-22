import OMAStatements.S_mo_428405
import Mathlib

-- Problem: mo-428405
-- Upstream: https://mathoverflow.net/questions/428405
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



/-- A composition-preserving map sends every identity arrow to `1`, so it cannot separate
the identity arrows at two different holes. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428405.main) := by
  rintro ⟨F, hinj, hF⟩
  have key : ∀ p, F (OMA.S_mo_428405.M13Arrow.identity p) = 1 := by
    intro p
    have h := hF (OMA.S_mo_428405.M13Arrow.identity p)
      (OMA.S_mo_428405.M13Arrow.identity p) rfl
    have e : (OMA.S_mo_428405.M13Arrow.identity p).comp
        (OMA.S_mo_428405.M13Arrow.identity p) rfl =
        OMA.S_mo_428405.M13Arrow.identity p := by
      simp [OMA.S_mo_428405.M13Arrow.comp, OMA.S_mo_428405.M13Arrow.identity]
    rw [e] at h
    exact left_eq_mul.mp h
  have h01 := hinj ((key 0).trans (key 1).symm)
  have h2 : (0 : Fin 13) = 1 := congrArg OMA.S_mo_428405.M13Arrow.source h01
  exact absurd h2 (by decide)
