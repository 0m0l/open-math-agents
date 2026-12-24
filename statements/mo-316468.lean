import Mathlib

/-!
# Direct limit of strict henselizations

Source: https://mathoverflow.net/questions/316468
Asked by: man
Credit: @evnsnclr

Given a local map between strictly henselian local rings whose induced map on
spectra is essentially smooth, is the target ring a directed colimit over the
source of strict henselizations at geometric points on the closed fiber of
one smooth affine scheme over the source spectrum?

The answer formulates the hypothesis as a local ring homomorphism of strictly
henselian local rings, which is also the setting of the stalks discussed in
the comments. For the essentially smooth map of local affine schemes, the
answer identifies the condition with a localization of a smooth algebra over
the source ring. See https://mathoverflow.net/a/316529.

The singular affine scheme in the question gives one smooth algebra for the
whole diagram. The closed fiber condition says that each support prime
contracts to the maximal ideal of the source. The asker specifies in a comment
that the coordinate ring is the direct limit, so the diagram is taken in
algebras over the source, indexed by a nonempty directed preorder.
See https://mathoverflow.net/questions/316468#comment789720_316468.

At each support prime, the residue field of the strict henselization supplies
a separably closed field for the geometric point. Its map from the residue
field at the prime is a separable closure, so this choice realizes the same
strict henselizations as allowing arbitrary geometric points over that prime.

For the identity map, the closed point of the base itself gives a stage and
the singleton diagram has the source ring as its colimit. As numerical
controls for localization at that closed point, all pairs of fractions with
unit denominators were checked on the finite coefficient samples F4 and
F4[ε]/(ε²) inside the algebraic closure of F2 and its dual-number ring.
Cross-multiplication agreed with equality after evaluation using inverses.
The same evaluation preserved addition and multiplication and sent x/1 to x.
The denominators were precisely the elements with nonzero residue.
-/

namespace OMA.S_mo_316468

open IsLocalRing

universe u

/-- Essential smoothness on the coordinate rings of the local affine schemes. -/
def EssentiallySmooth (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (_ : Algebra C B)
    (M : Submonoid C), Algebra.Smooth A C ∧ IsScalarTower A C B ∧ IsLocalization M B

/-- A strict henselization with the separable closure supplied by its residue field.
The chosen residue field map has the usual universal property for local maps to
strictly henselian rings. See https://stacks.math.columbia.edu/tag/08HR. -/
def IsStrictHenselization {R H : Type u} [CommRing R] [IsLocalRing R]
    [CommRing H] [HenselianLocalRing H] (f : R →+* H) [IsLocalHom f] : Prop :=
  (letI := (ResidueField.map f).toAlgebra
   IsSepClosure (ResidueField R) (ResidueField H)) ∧
  ∀ (D : Type u) [CommRing D] [HenselianLocalRing D] [IsSepClosed (ResidueField D)]
    (d : R →+* D) [IsLocalHom d] (j : ResidueField H →+* ResidueField D),
      j.comp (ResidueField.map f) = ResidueField.map d →
        ∃! g : H →+* D, ∃ _ : IsLocalHom g, g.comp f = d ∧ ResidueField.map g = j

/-- The stage is the strict henselization at a geometric point on the closed fiber. -/
def IsClosedFiberStrictHenselization (A C H : Type u)
    [CommRing A] [IsLocalRing A] [CommRing C] [Algebra A C] [CommRing H]
    [Algebra A H] : Prop :=
  ∃ (p : Ideal C) (_ : p.IsPrime),
    p.comap (algebraMap A C) = maximalIdeal A ∧
      ∃ (_ : HenselianLocalRing H) (f : Localization.AtPrime p →+* H) (_ : IsLocalHom f),
        IsStrictHenselization f ∧
          (f.comp (algebraMap C (Localization.AtPrime p))).comp (algebraMap A C) =
            algebraMap A H

/-- The directed colimit presentation asked for by man. -/
theorem main :
    ∀ (A B : Type u) [CommRing A] [CommRing B]
      [HenselianLocalRing A] [HenselianLocalRing B]
      [IsSepClosed (ResidueField A)] [IsSepClosed (ResidueField B)]
      [Algebra A B] [IsLocalHom (algebraMap A B)], EssentiallySmooth A B →
        ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C), Algebra.Smooth A C ∧
          ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
            (H : I → Type u) (_ : ∀ i, CommRing (H i)) (_ : ∀ i, Algebra A (H i))
            (f : ∀ i j, i ≤ j → H i →ₐ[A] H j)
            (_ : DirectedSystem H (fun i j hij => f i j hij)),
            (∀ i, IsClosedFiberStrictHenselization A C (H i)) ∧
              Nonempty (DirectLimit H f ≃ₐ[A] B) := by
  sorry

end OMA.S_mo_316468
