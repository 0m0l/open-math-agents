import OMAStatements.S_mo_370753

-- Forward: termwise bound via gcongr. Backward: Finsupp.exists_le_degree_eq gives
-- a count below the capacities d + 1 - l i with the required total.
theorem OMA.solution : type_of% @OMA.S_mo_370753.main := fun m a d l _ =>
  ⟨by rintro ⟨c, rfl, h⟩; gcongr with i; have := h i; omega,
   fun h => let ⟨g, hg, e⟩ := (Finsupp.equivFunOnFinite.symm (d + 1 - l ·)).exists_le_degree_eq a (by rwa [Finsupp.degree_eq_sum])
     ⟨g, g.degree_eq_sum ▸ e, fun i _ => by have := hg i; simp at this; omega⟩⟩
