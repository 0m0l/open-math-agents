import OMAStatements.S_mo_435247

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435247.main) := by
  intro h
  let D : OMA.S_mo_435247.WeilCohomologyData ℤ 0 (fun _ => ℤ) := ⟨fun _ => 0⟩
  have hs : Subsingleton ℤ := (h D).2.1 1 (by decide)
  exact zero_ne_one (hs.elim 0 1)
