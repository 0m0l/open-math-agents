import OMAStatements.S_mo_78829

open OMA.S_mo_78829

theorem OMA.solution : type_of% @OMA.S_mo_78829.main := by
  refine ⟨fun E h => ?_, ⟨{(0, 1), (1, 2), (2, 0)}, by unfold admissible; decide, rfl⟩⟩
  have hfst : E.image Prod.fst = Finset.univ := Finset.eq_univ_of_forall fun x => by
    obtain ⟨y, hy⟩ := h.2 x
    exact Finset.mem_image_of_mem Prod.fst hy
  simpa [hfst] using (Finset.card_image_le (s := E) (f := Prod.fst))
