import OMAStatements.S_mo_133928

/-!
Source: https://mathoverflow.net/questions/133928
Credit: @Kay0k1

Descent on the image of a gluing map: for group models with cobordism and concordance measured by difference subgroups, recovery descends exactly when the pulled-back cobordism subgroup lies in the concordance subgroup. Not a proof of the geometric subgroup inclusion.
-/

open OMA.S_mo_133928

theorem OMA.solution : type_of% @OMA.S_mo_133928.main := by
  intro G H _ _ f C D
  constructor
  · intro h x hx
    change f x ∈ D at hx
    simpa using h 1 x (by simpa using hx)
  · intro h x y hxy
    apply h
    change f (x⁻¹ * y) ∈ D
    simpa using hxy
