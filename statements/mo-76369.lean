import Mathlib

/-! # How to decide if two surfaces occurring in Springer theory are isomorphic?
https://mathoverflow.net/questions/76369

A component-gluing sufficient criterion for the two-component case. Present each union
as the scheme pushout of its components along their scheme-theoretic intersection.
Compare the two component/curve pairs separately. If all symmetries of the double
curve extend on one side, the separate comparisons need not agree on the curve.
-/
namespace OMA.S_mo_76369
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem main : ∀ {C D A B A' B' X Y : Scheme} (i : C ⟶ A) (j : C ⟶ B)
    (k : D ⟶ A') (l : D ⟶ B') [IsClosedImmersion i] [IsClosedImmersion j]
    [IsClosedImmersion k] [IsClosedImmersion l] (a : A ⟶ X) (b : B ⟶ X)
    (a' : A' ⟶ Y) (b' : B' ⟶ Y), IsPushout i j a b → IsPushout k l a' b' →
    ∀ (u : C ≅ D) (v : C ≅ D) (s : A ≅ A') (t : B ≅ B'),
    i ≫ s.hom = u.hom ≫ k → j ≫ t.hom = v.hom ≫ l →
    (∀ e : D ≅ D, ∃ f : B' ≅ B', l ≫ f.hom = e.hom ≫ l) → Nonempty (X ≅ Y) := by sorry
end OMA.S_mo_76369
