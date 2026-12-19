import OMAStatements.S_mo_281613

-- One term: T is quotKerEquivRange, the near-minimal lift comes from Submodule.Quotient.norm_mk_lt,
-- the bijection is u maps to u - E g with simp side goals, and the estimate is norm_le_norm_sub_add.
theorem OMA.solution : type_of% @OMA.S_mo_281613.main := fun A B =>
  ⟨⟨B.toLinearMap.quotKerEquivRange, fun _ => rfl, fun _ _ => by simp [Submodule.Quotient.eq, sub_eq_zero], Submodule.Quotient.norm_mk_le _, fun q _ hε => (Submodule.Quotient.norm_mk_lt q hε).imp fun _ ⟨h, k⟩ => ⟨h ▸ rfl, k⟩⟩,
   fun E lift _ g => ⟨⟨⟨fun u => ⟨⟨u - E g, by simp [u.2.2, lift]⟩, by simp [u.2.1]⟩, fun v => ⟨v + E g, by simp [v.2], by simp [lift]⟩, fun _ => by simp, fun _ => by simp⟩, fun _ => rfl⟩,
     fun C _ bound u ha hb => by simpa [ha] using (norm_le_norm_sub_add u (E g)).trans (add_le_add (bound ⟨u - E g, by simp [hb, lift]⟩) (E.le_opNorm g))⟩⟩
