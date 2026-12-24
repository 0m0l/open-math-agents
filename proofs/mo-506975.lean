import OMAStatements.S_mo_506975

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_506975.main := by
  intro C _ T η X S i r hir b hb1 hb2
  have n1 : η.app X ≫ T.map i = i ≫ η.app S := (η.naturality i).symm
  have n2 : r ≫ η.app X = η.app S ≫ T.map r := η.naturality r
  constructor
  · rw [← Category.assoc, n1, Category.assoc, ← Category.assoc (η.app S), hb1]
    simpa using hir
  · rw [Category.assoc, Category.assoc, n2, ← Category.assoc b, hb2]
    simp only [Category.id_comp]
    rw [← T.map_comp, hir, T.map_id]
