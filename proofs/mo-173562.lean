import OMAStatements.S_mo_173562
open CategoryTheory
-- Components of toRange are bijective, so it is an iso and the range is a sheaf like A.
theorem OMA.solution : type_of% @OMA.S_mo_173562.main := by
  intro T A X Y φ _ h
  let g := Subfunctor.toRange (φ ≫ Limits.prod.fst).hom
  have i (U) : IsIso (g.app U) := (isIso_iff_bijective _).2 ⟨fun a b e => h U (congrArg (·.1) e), fun ⟨b, a, e⟩ => ⟨a, Subtype.ext e⟩⟩
  have := NatIso.isIso_of_isIso_app g
  exact TopCat.Presheaf.isSheaf_of_iso (asIso g) A.2
