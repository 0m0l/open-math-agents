import OMAStatements.S_mo_139918
open Finset

open OMA.S_mo_139918

theorem OMA.solution : type_of% @OMA.S_mo_139918.main := by
  classical
  intro X _ R S B refl symm pack bound size
  have small := (card_biUnion_le_card_mul S (forbidden R) B bound).trans_lt size
  obtain ⟨z, hz⟩ : ∃ z, z ∉ S.biUnion (forbidden R) := by
    by_contra! h
    exact (card_lt_iff_ne_univ _).mp small (eq_univ_iff_forall.mpr h)
  have avoids : ∀ x ∈ S, ¬ R x z := by
    intro x hx h
    exact hz (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  have fresh : z ∉ S := fun h => avoids z h (refl z)
  refine ⟨insert z S, subset_insert _ _, ?_, by simp [fresh]⟩
  intro x hx y hy hxy
  rcases mem_insert.mp hx with hxz | hxs
  · subst x
    rcases mem_insert.mp hy with hyz | hys
    · exact (hxy hyz.symm).elim
    · exact fun h => avoids y hys (symm _ _ h)
  · rcases mem_insert.mp hy with hyz | hys
    · subst y
      exact avoids x hxs
    · exact pack x hxs y hys hxy
