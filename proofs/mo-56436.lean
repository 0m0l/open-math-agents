import OMAStatements.S_mo_56436

-- simp only turns each summand into a difference of synthesis terms, so the right side reads
-- synthesis p < synthesis q; the threshold is the maximum of the synthesis over S (S nonempty).
open OMA.S_mo_56436 in
theorem OMA.solution : type_of% @OMA.S_mo_56436.main := fun N m _ _ k S => by
  simp only [mul_sub, sub_add_sub_comm, Finset.sum_sub_distrib, sub_pos]
  exact ⟨fun ⟨_, t, ⟨a, b, rfl⟩, h⟩ => ⟨a, b, fun p u q v => ((h p).1 u).trans_lt (not_le.1 (v ∘ (h q).2))⟩, fun ⟨a, b, h⟩ => S.eq_empty_or_nonempty.elim (fun e => ⟨_, -1, ⟨0, 0, rfl⟩, by simp [e, synthesis]⟩) fun s => let ⟨x, y, g⟩ := S.exists_max_image (synthesis k a b) s; ⟨_, _, ⟨a, b, rfl⟩, fun p => ⟨g p, fun u => by_contra fun v => not_le.2 (h x y p v) u⟩⟩⟩
