import Mathlib

open CategoryTheory
open CategoryTheory.MonoidalCategory

namespace OMA.S_mo_252787

theorem main :
    ∀ {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    (M N L R : C ⥤ C) (adjMN : M ⊣ N) (adjLR : L ⊣ R)
    (proj : ∀ X : C, (M ⋙ tensorLeft X ⋙ L) ≅ tensorLeft (L.obj X))
    (F G : C),
    Nonempty (N.obj ((ihom F).obj (R.obj G)) ≅ (ihom (L.obj F)).obj G) := by sorry

end OMA.S_mo_252787
