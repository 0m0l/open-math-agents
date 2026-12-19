import OMAStatements.S_mo_466205

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := by
  refine ⟨Set.range (fun n : ℤ => (n : ℝ)), ?_, fun x => ⟨_, ⟨round x, rfl⟩, abs_sub_round x⟩⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  rw [← Int.cast_sub, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun h => hab (by rw [h]))
