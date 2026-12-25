import OMAStatements.S_mo_409486

theorem OMA.solution : type_of% @OMA.S_mo_409486.main := by
  have hinj : Function.Injective (fun n : ℕ => Finset.range (2 * n)) := by
    intro a b h
    have := congrArg Finset.card h
    simp at this
    omega
  apply Set.infinite_of_injective_forall_mem hinj
  intro n
  simp
