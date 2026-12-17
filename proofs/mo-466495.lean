import OMAStatements.S_mo_466495
open CategoryTheory Opposite OMA.S_mo_466495
-- Turn the right side into IsIso, then componentwise bijectivity, i.e. unique preimages.
theorem OMA.solution : type_of% @OMA.S_mo_466495.main := fun W F L π => by
  simp only [show (∃ e : _ ≅ _, e.hom = universalMap W F L π) ↔ IsIso (universalMap W F L π) from
    ⟨fun ⟨e, he⟩ => he ▸ e.isIso_hom, fun h => ⟨@asIso _ _ _ _ _ h, rfl⟩⟩, NatTrans.isIso_iff_isIso_app,
    op_surjective.forall, isIso_iff_bijective, Function.bijective_iff_existsUnique]
  exact forall₂_congr fun X α => existsUnique_congr fun f =>
    ⟨fun h => NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ (h c)), fun h c w => h ▸ rfl⟩
