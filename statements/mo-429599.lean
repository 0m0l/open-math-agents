import Mathlib

namespace OMA.S_mo_429599

open CategoryTheory CategoryTheory.Limits

noncomputable section

scoped instance catCartesian : CartesianMonoidalCategory Cat.{0, 0} :=
  CartesianMonoidalCategory.ofHasFiniteProducts

scoped instance catBraided : BraidedCategory Cat.{0, 0} :=
  BraidedCategory.ofCartesianMonoidalCategory

abbrev U := CommGrp.forget Cat.{0, 0}

abbrev H := Multiplicative (ZMod 2)
abbrev G := Discrete Bool × SingleObj H

def point (b : Bool) : G := (⟨b⟩, SingleObj.star H)

abbrev factor : Grpd.{0, 0} := Grpd.of G
abbrev product : Grpd.{0, 0} := Grpd.of (G × G)

abbrev leftLeg : product ⟶ factor := CategoryTheory.Prod.fst G G
abbrev rightLeg : product ⟶ factor := CategoryTheory.Prod.snd G G

def comparison {A B : CommGrp Cat.{0, 0}} (p q : A ⟶ B) : A.X ⥤ B.X × B.X :=
  (U.map p).toFunctor.prod' (U.map q).toFunctor

/--
The exactness question for ordinary groupoids and abelian group objects in Cat
at https://mathoverflow.net/questions/429599. The input has two connected
components, each with automorphism group C₂. The chosen binary product is a
2-product. Any candidate free abelianisation fails to preserve it, even up to
equivalence, because the comparison functor fails to be full. Here A and B are
the putative abelianisations of the product and of one factor. The product unit
need only satisfy the existence part of the universal property up to natural
isomorphism, and both projection squares may also commute up to natural isomorphism.
-/
theorem main :
    (∀ x : G, ∃ f : x ⟶ x, f ≠ 𝟙 x) ∧
    (∀ (T : Grpd.{0, 0}) (f : T ⥤ G × G),
      (functorProdFunctorEquiv T G G).inverse.obj f = (f ⋙ leftLeg, f ⋙ rightLeg)) ∧
    ∀ (A B : CommGrp Cat.{0, 0}) (p q : A ⟶ B)
      (unitProduct : G × G ⥤ A.X) (unit : G ⥤ B.X),
      (∀ (D : CommGrp Cat.{0, 0}) (f : G × G ⥤ D.X),
        ∃ u : A ⟶ D, Nonempty (unitProduct ⋙ (U.map u).toFunctor ≅ f)) →
      Nonempty (unitProduct ⋙ (U.map p).toFunctor ≅ leftLeg ⋙ unit) →
      Nonempty (unitProduct ⋙ (U.map q).toFunctor ≅ rightLeg ⋙ unit) →
      ¬ (comparison p q).Full := by
  sorry

end

end OMA.S_mo_429599
