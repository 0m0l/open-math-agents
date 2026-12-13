import Mathlib
/-! # chain complexes and homotopy limits
Source: MathOverflow question 148890
We take chain complexes to be unbounded integer-graded complexes of abelian groups
with degree-raising differentials and quasi-isomorphisms as weak equivalences.
Every such complex is isomorphic in the localization at quasi-isomorphisms to the
homotopy limit of a small diagram whose terms have zero differential from degree −1 to 0.
The homotopy limit is the total right derived limit for objectwise quasi-isomorphisms. -/
namespace OMA.S_mo_148890

universe u

theorem main :
    ∀ M : CochainComplex AddCommGrpCat.{u} ℤ,
      ∃ (J : Type u) (cat : CategoryTheory.Category.{u} J),
        letI : CategoryTheory.Category.{u} J := cat
        let W := HomologicalComplex.quasiIso AddCommGrpCat.{u} (ComplexShape.up ℤ)
        let WJ := W.functorCategory J
        let lim := CategoryTheory.Limits.lim
          (J := J) (C := CochainComplex AddCommGrpCat.{u} ℤ)
        ∃ (A : CategoryTheory.Functor J (CochainComplex AddCommGrpCat.{u} ℤ)),
          (∀ j : J, (A.obj j).d (-1) 0 = 0) ∧
          ∃ (R : CategoryTheory.Functor WJ.Localization W.Localization)
            (α : CategoryTheory.NatTrans (lim.comp W.Q) (WJ.Q.comp R)),
            CategoryTheory.Functor.IsRightDerivedFunctor R α WJ ∧
              Nonempty (CategoryTheory.Iso (W.Q.obj M) (R.obj (WJ.Q.obj A))) := by
  sorry
end OMA.S_mo_148890