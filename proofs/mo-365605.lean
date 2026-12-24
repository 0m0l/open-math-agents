import OMAStatements.S_mo_365605

theorem OMA.solution : type_of% @OMA.S_mo_365605.main := by
  intro X Y _ f hf
  refine ⟨?_, ?_, ?_⟩
  · intro s hs x hx y hy
    exact hf.apply_eq_of_isPreconnected hs hx hy
  · intro x y hy
    exact hf.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  · rintro ⟨x₀⟩
    refine ⟨f ⁻¹' {f x₀}, hf.isOpen_fiber (f x₀), ⟨x₀, rfl⟩, fun x hx y hy => ?_⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
