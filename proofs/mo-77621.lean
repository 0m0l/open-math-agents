import OMAStatements.S_mo_77621

-- Term-mode proof: simp for the relational part, exists_between to split a trip, injection plus linarith for no identities.
theorem OMA.solution : type_of% @OMA.S_mo_77621.main :=
  ⟨by simp [funext_iff, iff_def, forall_and], fun _ _ _ =>
    ⟨fun _ _ _ => Subtype.ext (add_assoc ..),
     fun f => let ⟨t, h, k⟩ := exists_between f.2; ⟨_, ⟨t, h⟩, ⟨_, by simpa⟩, Subtype.ext (add_sub_cancel ..)⟩,
     fun _ _ => ⟨⟨_, lt_add_one _⟩⟩,
     fun a ⟨t, ht⟩ he => by injection he; linarith [dist_self a]⟩⟩
