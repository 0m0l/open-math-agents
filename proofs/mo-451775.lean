import OMAStatements.S_mo_451775

-- For a continuous open map, the preimage of a closure is the closure of the preimage; the second
-- part maps the specialization of the generic point eta to s along f.
theorem OMA.solution : type_of% @OMA.S_mo_451775.main := fun X _ U a ha ho hs P Q => by
  simp only [← ho.preimage_closure_eq_closure_preimage ha, Set.mem_preimage]
  exact ⟨⟨fun h u e => e ▸ h, fun h => (hs Q).elim fun u e => e ▸ h u e⟩, fun S f hf η s hg e e' => e ▸ e' ▸ ((hg.specializes trivial).map hf).mem_closure⟩
