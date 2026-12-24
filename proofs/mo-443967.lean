import OMAStatements.S_mo_443967

theorem OMA.solution : type_of% @OMA.S_mo_443967.main := by
  intro G A _ _ χ g hg
  exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker χ hg)
