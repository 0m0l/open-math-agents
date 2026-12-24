import OMAStatements.S_mo_365605

open OMA.S_mo_365605

theorem OMA.solution : type_of% @OMA.S_mo_365605.main := by
  intro X Y _ f hf
  refine ⟨?_, ?_, ?_⟩
  · intro s hs x hx y hy
    exact hf.apply_eq_of_isPreconnected hs hx hy
  · intro x y hy
    exact hf.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  · rintro ⟨x⟩
    refine ⟨{y | f y = f x}, hf.isOpen_fiber (f x), ⟨x, rfl⟩, ?_⟩
    intro y hy z hz
    exact hy.trans hz.symm
