import OMAStatements.S_mo_175940
import Mathlib

-- Problem: mo-175940
-- Upstream: https://mathoverflow.net/questions/175940
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_175940

universe u

theorem impossible (K : Type u) [Field K]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module K M] [Module.Finite K M]
        [Module.IsTorsionFree K M],
        ∃ I : Ideal K, Module.Finite K (K ⧸ I) ∧ Nonempty (M ≃ₗ[K] I)) : False := by
  obtain ⟨I, _, ⟨e⟩⟩ := h (K × K)
  have hl := Submodule.finrank_le I
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self] at hl
  omega

end OMA.Aux_mo_175940

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175940.main) := by
  intro h
  exact OMA.Aux_mo_175940.impossible (ULift ℚ) (h (ULift ℚ) (ULift ℚ)).1
