import OMAStatements.S_mo_93298

/-!
Proof for MathOverflow 93298: two global sections of a sheaf with the same germs at every
point are equal by `TopCat.Sheaf.section_ext`.
Credit: @yhay81
-/

open CategoryTheory Opposite TopCat in
theorem OMA.solution : type_of% @OMA.S_mo_93298.main := by
  intro X F s t h
  exact TopCat.Presheaf.section_ext F ⊤ s t fun x _ => congrFun h x
