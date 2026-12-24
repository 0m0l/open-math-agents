import OMAStatements.S_mo_334677

/-!
Source: https://mathoverflow.net/questions/334677
Credit: @Kay0k1

Projective rank-one 2 by 2 quadric: multiplication and perfect top-degree intersection pairing in the Segre presentation Z[h,k]/(h^2,k^2), using coefficient coordinates. No proof identifying Chow groups with the presentation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334677.main := by
  try dsimp only
  intro x y z
  constructor
  · ext <;> dsimp <;> ring
  · constructor
    · intro h
      have a := h (0,0,0,1)
      have b := h (0,0,1,0)
      have c := h (0,1,0,0)
      have d := h (1,0,0,0)
      simp at a b c d
      exact Prod.ext a (Prod.ext b (Prod.ext c d))
    · rintro rfl w; rfl
