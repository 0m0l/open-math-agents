import OMAStatements.S_mo_382408

-- Term mode: pull back tests along f and g, Liouville for the entire case, identity test for the disk.
theorem OMA.solution : type_of% @OMA.S_mo_382408.main :=
 ⟨fun _ _ _ _ _ _ _ _ _ _ df dg mf mg i _ hx _ hy => ⟨fun H _ dh mh => H _ (dh.comp df mf) (mh.comp mf), fun H _ dh mh => i hx ▸ i hy ▸ H _ (dh.comp dg mg) (mh.comp mg)⟩,
  fun _ _ _ dh mh => (differentiableOn_univ.1 dh).apply_eq_apply_of_bounded (Metric.isBounded_ball.subset fun _ ⟨_, e⟩ => e ▸ mh trivial) _ _,
  fun _ _ _ _ => ⟨fun H => H id differentiableOn_id fun _ => id, fun e _ _ _ => e ▸ rfl⟩⟩
