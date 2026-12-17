import Mathlib

/-!
# Homotopy groups in a model category

Source: https://mathoverflow.net/questions/265092

The question asks why the proposed coefficient object `S⁰ = * ⨿ *` cannot recover
all homotopy groups and whether replacing it with a generator helps. We formalize
the general obstruction from the zero-object comment and the repair for the
question's example of complexes of abelian groups.

In a category with a zero object, the image of `S⁰` in any localization is a
zero object. The same holds for any object weakly equivalent to it by a
replacement map, so every hom-set out of this coefficient object, in particular
every `[S⁰, Ωⁿ X]`, has exactly one element. For integer cochain complexes,
localize at the quasi-isomorphisms. Replacing the coefficient object by the
free rank-one complex concentrated in degree `j` gives the additive group
`Hʲ(K)` by taking morphisms to `K` in this localization. Degree `j = -n`
corresponds to degree `n` in homological indexing.
-/

namespace OMA.S_mo_265092

open CategoryTheory Limits

universe v u

noncomputable def terminalSphere (C : Type u) [Category.{v} C] [HasTerminal C]
    [HasBinaryCoproducts C] : C :=
  (⊤_ C) ⨿ (⊤_ C)

abbrev IntegerModules := ModuleCat.{0} ℤ

abbrev IntegerComplex := CochainComplex IntegerModules ℤ

noncomputable def integerGenerator (j : ℤ) : IntegerComplex :=
  (CochainComplex.singleFunctor IntegerModules j).obj (ModuleCat.of ℤ ℤ)

noncomputable abbrev integerDerived : HasDerivedCategory.{1} IntegerModules :=
  HasDerivedCategory.standard IntegerModules

theorem main :
    (∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasBinaryCoproducts C]
      (W : MorphismProperty C), IsZero (W.Q.obj (terminalSphere C)) ∧
        ∀ (A : C) (q : A ⟶ terminalSphere C), W q → IsZero (W.Q.obj A)) ∧
    (letI := integerDerived
     ∀ (K : IntegerComplex) (j : ℤ),
      Nonempty ((DerivedCategory.Q.obj (integerGenerator j) ⟶ DerivedCategory.Q.obj K) ≃+
        K.homology j)) := by
  sorry

end OMA.S_mo_265092
