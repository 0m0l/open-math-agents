import OMAStatements.S_mo_506975

/-!
Source: https://mathoverflow.net/questions/506975
Credit: @Kay0k1

Necessary functoriality constraint in an ordinary category, hence applicable to the homotopy category. Invertibility of the comparison on test objects such as odd spheres forces invertibility on every retract, with explicit inverse. Does not construct a Goodwillie tower or compute derivatives.
-/

open CategoryTheory OMA.S_mo_506975

theorem OMA.solution : type_of% @OMA.S_mo_506975.main := by
  intro C _ T η X S i r hir b hb bh
  have ni : i ≫ η.app S = η.app X ≫ T.map i := η.naturality i
  have nr : r ≫ η.app X = η.app S ≫ T.map r := η.naturality r
  constructor
  · rw [← Category.assoc, ← ni, Category.assoc, ← Category.assoc (η.app S), hb]
    exact (congrArg (fun k : S ⟶ X => i ≫ k) (Category.id_comp r)).trans hir
  · rw [Category.assoc, Category.assoc, nr, ← Category.assoc b, bh, Category.id_comp,
      ← T.map_comp, hir, T.map_id]
