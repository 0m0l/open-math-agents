import Mathlib

/-!
# Isogenies of abelian varieties over finite fields are bimorphisms

Source: https://mathoverflow.net/questions/164962
Asker: Qwuck
Credit: @evnsnclr
-/

namespace OMA.S_mo_164962

open AlgebraicGeometry CategoryTheory

universe u

/-- The object condition for the full subcategory of abelian varieties over `k`. -/
def IsAbelianVariety (k : Type u) [Field k] :
    ObjectProperty (CommGrp (Over (Spec (CommRingCat.of k)))) :=
  fun A => IsProper A.X.hom ∧ GeometricallyIntegral A.X.hom

abbrev AbelianVariety (k : Type u) [Field k] := (IsAbelianVariety k).FullSubcategory

/-- An isogeny is a finite, surjective homomorphism of abelian varieties. -/
def Isogeny {k : Type u} [Field k] {A B : AbelianVariety k} (f : A ⟶ B) : Prop :=
  let schemeHom := ((CommGrp.forget _).map f.hom).left
  IsFinite schemeHom ∧ Surjective schemeHom

/--
Every isogeny of abelian varieties over a finite field is both a monomorphism and an
epimorphism in the category of abelian varieties over that field.

This is one direction of the clause about bimorphisms being isogenies in Qwuck's question
about the category of abelian varieties over a finite field at
https://mathoverflow.net/questions/164962. The finite field is arbitrary.
For abelian varieties we use the proper, geometrically integral group-scheme convention
of https://stacks.math.columbia.edu/tag/03RO. Their morphisms are group scheme homomorphisms
over the given field. For isogenies we use finite and surjective on the underlying schemes,
equivalently surjective with finite scheme-theoretic kernel (Milne, Proposition 7.1,
https://www.jmilne.org/math/CourseNotes/AV.pdf). Both cancellation properties are taken in
the indicated full subcategory.

Not stated here: the converse and integrality, which involve quotients of abelian
varieties. The questions for p-divisible groups over finite fields and Witt vectors
are separate, and the reference request is bibliographic.

Controls: on the elliptic curve `y² = x³ - x` over `𝔽₅`, enumerated points over `𝔽₅`
and `𝔽₂₅` and compared the images and kernels of doubling with the respective groups of
8 and 32 points. Doubling had 4 kernel points over both fields and images of sizes 2 and 8.
The coordinatewise fifth-power Frobenius permuted the points over both fields. These
calculations check examples of the scheme versus rational-point convention for isogenies.
-/
theorem main : ∀ (k : Type u) [Field k] [Finite k],
    ∀ {A B : AbelianVariety k} (f : A ⟶ B), Isogeny f → Mono f ∧ Epi f := by
  sorry

end OMA.S_mo_164962

