import OMAStatements.S_mo_359195
import Mathlib

-- Problem: mo-359195
-- Upstream: https://mathoverflow.net/questions/359195
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_359195.main := by
  intro X Y
  have h : Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Nonempty (X ≃ Y) :=
    ⟨fun ⟨e⟩ => ⟨Equiv.ofFreeGroupEquiv e⟩, fun ⟨e⟩ => ⟨FreeGroup.freeGroupCongr e⟩⟩
  exact ⟨h, h.trans Cardinal.eq.symm⟩
