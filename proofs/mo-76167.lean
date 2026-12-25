import OMAStatements.S_mo_76167
import Mathlib

-- Problem: mo-76167
-- Upstream: https://mathoverflow.net/questions/76167
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_76167.main := by
  classical
  intro X Y _ _
  refine ⟨?_, ?_, ?_⟩
  · intro A hA f₁ f₂ h₁ h₂
    refine ⟨_, ⟨h₁.dite h₂ hA, ?_, ?_⟩, ?_⟩
    · intro x
      exact dif_pos x.property
    · intro x
      exact dif_neg (show x.val ∉ A from x.property)
    · rintro g ⟨_, hg₁, hg₂⟩
      funext x
      by_cases hx : x ∈ A
      · rw [dif_pos hx]
        exact hg₁ ⟨x, hx⟩
      · rw [dif_neg hx]
        exact hg₂ ⟨x, hx⟩
  · intro A hA y₀ f hf
    have hc : Measurable (fun _ : (Aᶜ : Set X) => y₀) := measurable_const
    refine ⟨_, hf.dite hc hA, ?_, ?_⟩
    · intro x
      exact dif_pos x.property
    · intro x hx
      exact dif_neg hx
  · intro U hU
    exact ⟨disjointed U, MeasurableSet.disjointed hU, disjointed_subset U,
      disjoint_disjointed U, iUnion_disjointed⟩
