import OMAStatements.S_opg_graph_product_of_multifuncoids

theorem OMA.solution : type_of% @OMA.S_opg_graph_product_of_multifuncoids.main := by
  intro ι J Z U N hZ D
  exact ⟨D.H, fun _ => Iff.rfl⟩
