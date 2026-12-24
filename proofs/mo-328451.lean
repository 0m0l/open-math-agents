import OMAStatements.S_mo_328451

/-!
Source: https://mathoverflow.net/questions/328451
Credit: @Kay0k1

Finite classification criterion for fixed dimension: given a surjection from deformation families onto realized diffeomorphism types, a counterexample exists exactly when the first count is larger. No geometric counts or existence assertion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_328451.main := by
  intro F D _ _ f hf
  constructor
  · rintro ⟨x,y,hne,he⟩
    exact Fintype.card_lt_of_surjective_not_injective f hf (fun hi => hne (hi he))
  · intro h
    by_contra hn
    have hi : Function.Injective f := by
      intro x y e
      by_contra hxy
      exact hn ⟨x,y,hxy,e⟩
    exact (not_le.mpr h) (Fintype.card_le_of_injective f hi)
