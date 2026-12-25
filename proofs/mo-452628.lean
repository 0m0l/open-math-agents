import OMAStatements.S_mo_452628

/-!
Source: https://mathoverflow.net/questions/452628
Credit: @Kay0k1

Conditional Fermat congruence from the F1 torus counting model: a p-group acting on q^p-1 geometric points with q-1 fixed points forces q^p congruent to q modulo p. The action and counts are inputs, not a historical claim or a proof of PNT.
-/

theorem OMA.solution : type_of% @OMA.S_mo_452628.main := by
  intro p q _ G X _ _ _ hG total fixed
  have h := (hG.card_modEq_card_fixedPoints X).add_right 1
  rwa [total, fixed] at h
