import Mathlib

/-!
# Is K(R-Mod) compactly generated when R is an artin algebra?

MathOverflow question by Guest
https://mathoverflow.net/questions/20533

Does every Artin algebra have a compactly generated homotopy category of modules?

The phrase Artin algebra is read in its standard sense of a unital algebra that is
module-finite over a commutative Artinian ring, with the base allowed to vary.
The question asks for arbitrary representation type in its general case.
The sentence specifying all left R-modules is implemented with
`ModuleCat`, and the triangulated category `K(R-Mod)` is the homotopy category of
unbounded integer-indexed cochain complexes in that category. A module universe
contains the carrier of R, and sets of generators and coproduct indices are small
in that universe.

A compact object is one whose additive Hom functor preserves small coproducts.
Compact generation means a small family of compact objects generates the whole
category as a strictly full triangulated subcategory closed under small coproducts.
This uses the localizing-subcategory description in Proposition 1.2 of the
paper cited in Greg Stevenson's answer. https://mathoverflow.net/a/33979

Not stated here: the proposed choice of shifts of finitely generated modules as
generators and the finite representation type case. The title asks for existence
of compact generators for arbitrary Artin algebras.

Controls. Over the field with two elements, enumerating homotopy classes from a
one-dimensional stalk into a two-term identity complex, another stalk, and their
coproduct gave 1, 2, and 2 classes, respectively, as predicted by the additive Hom
coproduct comparison. For the Kronecker representations with arrows the identity
and a nilpotent Jordan block of size 1 through 4 over the same field, enumerating
successive images gave the sizes predicted by the ranks of the powers of the block.
-/

namespace OMA.S_mo_20533

open CategoryTheory Limits

universe u v w

abbrev K (R : Type u) [Ring R] :=
  HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)

def IsCompactlyGenerated (C : Type (v + 1)) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] : Prop :=
  HasCoproducts.{v} C ∧
    ∃ (I : Type v) (G : I → C),
      (∀ (i : I) (J : Type v),
        PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (Opposite.op (G i)))) ∧
      ∀ (P : ObjectProperty C), P.IsClosedUnderIsomorphisms → P.IsTriangulated →
        (∀ J : Type v, P.IsClosedUnderColimitsOfShape (Discrete J)) →
        (∀ i : I, P (G i)) → ∀ X : C, P X

theorem main : ∀ (A : Type w) [CommRing A] [IsArtinianRing A]
    (R : Type u) [Ring R] [Algebra A R] [Module.Finite A R],
    IsCompactlyGenerated (K.{u, max u v} R) := by
  sorry

end OMA.S_mo_20533
