import OMAStatements.S_mo_476793

-- Each d i has a PUnit source or target (split i into 0, n+1, negSucc n); and Words K has rank aleph0, not 1.
theorem OMA.solution : type_of% @OMA.S_mo_476793.main := fun K _ d _ =>
  ⟨fun i => by rcases i with (_ | _) | _ <;> ext <;> first | rfl | apply map_zero,
   fun ⟨e⟩ => by simpa [Cardinal.one_lt_aleph0.ne'] using (show OMA.S_mo_476793.Words K ≃ₗ[K] K from e).rank_eq⟩
