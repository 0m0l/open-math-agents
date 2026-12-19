import OMAStatements.S_mo_171574
open CategoryTheory OMA.S_mo_171574

-- K: Z in every degree, d 0 (-1) the identity (shape and d_comp_d by the default aesop_cat).
-- Factor 0 : K -> K; the pasted pushout square forces d 0 (-1) = 0, and evaluating at 1 gives 1 = 0.
def K : Ch ℤ where
  X _ := .of ℤ ℤ
  d i j := if i = 0 ∧ j = -1 then 𝟙 _ else 0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_171574.main) := fun h =>
  let ⟨_, e, m, he, hm, em⟩ := (h ℤ).1 (0 : K ⟶ K)
  nomatch (congr_arg (·.hom (1:ℤ)) ((he.1.paste_horiz hm.1).hom_ext (by simp)
    (by simp [← HomologicalComplex.comp_f, em]) : K.d 0 (-1) = 0) : (1:ℤ) = 0)
