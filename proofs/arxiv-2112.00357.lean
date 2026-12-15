import OMAStatements.S_arxiv_2112_00357

-- Each direction refutes h b by one cut step, all closed by the same cut-plus-simp term.
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_00357.main := by
  intro L d f _ _ k _
  refine ⟨fun i e => ⟨.imp fun a h b g => h b ?_, .imp fun a h b g => h b ?_⟩, fun e ⟨a, h⟩ => ⟨fun n => ⟨a, fun g => h (n a) ?_⟩, fun b g => h b ?_⟩⟩ <;> exact fun c => k _ _ (by simp [*]) c (g c)
