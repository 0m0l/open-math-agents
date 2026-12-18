import OMAStatements.S_oeis_a393794

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a393794.main) :=
  fun h => absurd ((h 5 (by decide) 108910890).mp (by decide)) (by decide)

