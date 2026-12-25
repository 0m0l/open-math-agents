import OMAStatements.S_mo_252388

/-!
Source: https://mathoverflow.net/questions/252388
Credit: @Kay0k1

Formal categorical implication for the proposed three-stage inverse: an isomorphism on just one composite with the proposed inverse suffices for an equivalence. No arithmetic comparison at p = 2.
-/

open OMA.S_mo_252388

theorem OMA.solution : type_of% @OMA.S_mo_252388.main := by
  intro A B C D _ _ _ _ F G H I _ _ _ h
  obtain ⟨e⟩ := h
  haveI := CategoryTheory.Functor.isEquivalence_of_iso e.symm
  exact CategoryTheory.Functor.isEquivalence_of_comp_right F (G.comp (H.comp I))
