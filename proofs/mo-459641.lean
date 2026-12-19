import OMAStatements.S_mo_459641

-- Each part is one simp call on Submodule.Quotient.eq (or eq'), after reducing q to mkQ u by surjectivity;
-- the range is everything since p = (x, 0) hits x.
theorem OMA.solution : type_of% @OMA.S_mo_459641.main := fun H _ _ k _ =>
  ⟨k.range.mkQ_surjective.forall.2 fun u => ⟨u, by ext; simp [Submodule.Quotient.eq, eq_sub_iff_add_eq']⟩,
   by simp [Submodule.Quotient.eq', neg_add_eq_iff_eq_add, eq_comm],
   top_unique fun x _ => ⟨(x, 0), by simp⟩⟩
