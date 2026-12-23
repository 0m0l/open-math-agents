import Mathlib

namespace OMA.S_mo_290832

open CategoryTheory

theorem main :
    ∃ (X : TopCat.{0}) (F G : TopCat.Presheaf (Type) X),
      Nonempty ((presheafToSheaf (Opens.grothendieckTopology X) (Type)).obj F ≅
        (presheafToSheaf (Opens.grothendieckTopology X) (Type)).obj G) ∧
      IsEmpty (F.obj (Opposite.op ⊤) ≃ G.obj (Opposite.op ⊤)) := by
  sorry

end OMA.S_mo_290832
