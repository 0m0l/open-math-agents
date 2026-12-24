import OMAStatements.S_mo_358665

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_358665.main := by
  intro C D _ _ F G adj hFull hFaithful hReflects
  letI : ∀ X, IsIso (adj.unit.app X) := fun X => by
    letI : IsIso (F.map (adj.unit.app X)) :=
      isIso_of_comp_hom_eq_id (adj.counit.app (F.obj X)) (adj.left_triangle_components X)
    exact isIso_of_reflects_iso (adj.unit.app X) F
  exact adj.toEquivalence.isEquivalence_functor
