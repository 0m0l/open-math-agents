import OMAStatements.S_wpc_local_langlands

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_local_langlands.main) := by
  intro h
  exact (h ⟨Unit, Unit, fun _ => Unit, fun _ => True, fun _ => (), fun _ => False,
    fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩).2.1 () trivial
