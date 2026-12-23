import Mathlib

/-!
# An affine variety with extra elements in the kernel of the differential

Source: https://mathoverflow.net/questions/156742
Credit: harryxo

The source asks for an explicit example where the kernel of the first de Rham differential
strictly contains the image of Frobenius. Main states the existence of such an example
among affine integral varieties over prime fields.

Formalization notes:
* An affine integral variety is specified by its finitely generated coordinate domain.
  The prime field is perfect.
* The first differential on global sections is the universal Kähler derivation.
* An element in its kernel outside the Frobenius image witnesses strict containment.
  A local Frobenius root is unique in a domain, so local roots would glue to a global root.
-/

namespace OMA.S_mo_156742

theorem main :
    ∃ p : ℕ, p.Prime ∧ ∃ (A : Type) (ringA : CommRing A),
      letI : CommRing A := ringA
      ∃ algA : Algebra (ZMod p) A,
        letI : Algebra (ZMod p) A := algA
        IsDomain A ∧ Algebra.FiniteType (ZMod p) A ∧
          ∃ f : A, KaehlerDifferential.D (ZMod p) A f = 0 ∧ ∀ g : A, g ^ p ≠ f := by
  sorry

end OMA.S_mo_156742
