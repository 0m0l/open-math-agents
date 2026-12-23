import OMAStatements.S_mo_120859
import Mathlib

-- Problem: mo-120859
-- Upstream: https://mathoverflow.net/questions/120859
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_120859.main := by
  intro G _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact { toContinuousMul := inferInstance
            continuous_inv := ContinuousMap.continuous_postcomp (⟨Inv.inv, continuous_inv⟩ : C(G, G)) }
  · change Continuous (fun γ : C(Circle, G) => γ 1)
    exact continuous_eval_const _
  · intro g
    exact ⟨ContinuousMap.const Circle g, rfl⟩
  · intro γ
    refine ⟨(γ 1, ⟨(ContinuousMap.const Circle (γ 1))⁻¹ * γ, ?_⟩), ?_, ?_⟩
    · exact inv_mul_cancel (γ 1)
    · exact (mul_inv_cancel_left _ _).symm
    · rintro ⟨g, ω, hω⟩ h
      change γ = ContinuousMap.const Circle g * ω at h
      have hg : γ 1 = g := by
        rw [h]
        change g * ω 1 = g
        rw [hω, mul_one]
      apply Prod.ext
      · exact hg.symm
      · apply Subtype.ext
        change ω = (ContinuousMap.const Circle (γ 1))⁻¹ * γ
        rw [hg, h, inv_mul_cancel_left]
