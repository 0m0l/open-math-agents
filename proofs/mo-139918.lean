import OMAStatements.S_mo_139918

open OMA.S_mo_139918

theorem OMA.solution : type_of% @OMA.S_mo_139918.main := by
  classical
  intro X _ R S B refl symm pack bound size
  have small := (Finset.card_biUnion_le_card_mul S (forbidden R) B bound).trans_lt size
  obtain ⟨z, hz⟩ : ∃ z, z ∉ S.biUnion (forbidden R) := by
    by_contra! h
    exact (Finset.card_lt_iff_ne_univ _).mp small (Finset.eq_univ_iff_forall.mpr h)
  have avoids : ∀ x ∈ S, ¬ R x z := by
    intro x hx h
    exact hz (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  have fresh : z ∉ S := fun h => avoids z h (refl z)
  refine ⟨insert z S, Finset.subset_insert _ _, ?_, by simp [fresh]⟩
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with hxz | hxs
  · subst x
    rcases Finset.mem_insert.mp hy with hyz | hys
    · exact (hxy hyz.symm).elim
    · exact fun h => avoids y hys (symm _ _ h)
  · rcases Finset.mem_insert.mp hy with hyz | hys
    · subst y
      exact avoids x hxs
    · exact pack x hxs y hys hxy
