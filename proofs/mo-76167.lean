import OMAStatements.S_mo_76167

open OMA.S_mo_76167

theorem OMA.solution : type_of% @OMA.S_mo_76167.main := by
  classical
  intro X Y _ _
  constructor
  · intro A hA f₁ f₂ hf₁ hf₂
    let g : X → Y := fun x => if hx : x ∈ A then f₁ ⟨x, hx⟩ else f₂ ⟨x, hx⟩
    refine ⟨g, ⟨hf₁.dite hf₂ hA, ?_, ?_⟩, ?_⟩
    · intro x
      exact dif_pos x.property
    · intro x
      exact dif_neg x.property
    · intro k hk
      funext x
      by_cases hx : x ∈ A
      · exact (hk.2.1 ⟨x, hx⟩).trans (by simp [g, hx])
      · exact (hk.2.2 ⟨x, hx⟩).trans (by simp [g, hx])
  constructor
  · intro A hA y₀ f hf
    have hc : Measurable (fun _ : (Aᶜ : Set X) => y₀) := measurable_const
    refine ⟨fun x => if hx : x ∈ A then f ⟨x, hx⟩ else y₀, hf.dite hc hA, ?_, ?_⟩
    · intro x
      exact dif_pos x.property
    · intro x hx
      exact dif_neg hx
  · intro U hU
    exact ⟨disjointed U, MeasurableSet.disjointed hU, disjointed_subset U,
      disjoint_disjointed U, iUnion_disjointed⟩
