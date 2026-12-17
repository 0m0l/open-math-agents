import OMAStatements.S_oeis_a215056

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215056.main) := fun h =>
  absurd (h (fun _ => 1) (fun _ => one_ne_zero) (· < 25) (fun i => 0 < i.1 ∧ i.1 < 26)
    rfl rfl) (by decide +kernel)
