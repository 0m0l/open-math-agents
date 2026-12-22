import OMAStatements.S_arxiv_2107_07747

open Set Cardinal TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_07747.main := by
  intro X _ _ hX hom U hU ⟨x, hx⟩
  choose h hh using hom x
  obtain ⟨I, hI, hi⟩ := isOpen_iUnion_countable (fun y => h y '' U) fun y => (h y).isOpenMap U hU
  refine le_antisymm (mk_subtype_le U) (not_lt.1 fun hlt => ?_)
  have hb := (mk_biUnion_le (fun y => h y '' U) I).trans (mul_le_mul' le_rfl (ciSup_le' fun y => (mk_image_eq (h y).injective).le))
  rw [hi, (iUnion_eq_univ_iff.2 fun y => ⟨y, x, hx, hh y⟩ : ⋃ y, h y '' U = _), mk_univ] at hb
  exact (not_lt_of_ge hb) (mul_lt_of_lt hX.le ((le_aleph0_iff_set_countable.2 hI).trans_lt hX) hlt)
