import OMAStatements.S_mo_365605

/-- Locally constant functions are constant on preconnected sets, and fibres are open. -/
theorem OMA.solution : type_of% @OMA.S_mo_365605.main := by
  intro X Y _ f hf
  refine ⟨fun s hs x hx y hy => hf.apply_eq_of_isPreconnected hs hx hy, fun x y hy => ?_, ?_⟩
  · exact hf.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  · rintro ⟨x⟩
    refine ⟨{z | f z = f x}, hf.isOpen_fiber _, ⟨x, rfl⟩, ?_⟩
    intro a ha b hb
    exact ha.trans hb.symm
