import OMAStatements.S_mo_284835

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284835.main) := by
  intro h
  obtain ⟨α, _, β, _, _, hab⟩ := h (fun a => {a}) (by
    intro a
    refine ⟨a, ?_⟩
    intro x hx
    exact (Set.mem_singleton_iff.mp hx).le)
    Set.univ ⟨isClosed_univ, fun a => ⟨Order.succ a, Set.mem_univ _, Order.lt_succ a⟩⟩
  have ha : α ∈ ({β} : Set _) ∩ Set.Iio α :=
    hab.symm ▸ Set.mem_singleton α
  exact (lt_irrefl α) ha.2
