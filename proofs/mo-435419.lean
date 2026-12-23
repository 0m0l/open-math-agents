import OMAStatements.S_mo_435419
import Mathlib

-- Problem: mo-435419
-- Upstream: https://mathoverflow.net/questions/435419
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435419.main) := by
  intro h
  have := (h 0 2 Nat.prime_two (MF := ULift ℚ) (Coh := ULift ℚ) (Mot := ULift ℚ)
    ⟨LinearMap.id, ULift.moduleEquiv.symm.toLinearMap ∘ₗ ULift.moduleEquiv.toLinearMap,
      0, 0, 0⟩
    ⟨⟨1⟩, fun e => by simpa using congrArg ULift.down e⟩).1 ⟨1⟩
  have h2 := congrArg ULift.down this
  simp at h2
