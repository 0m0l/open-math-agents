import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Module.Projective

/-!
# The stronger cyclotomic-ring question about K₀

Source: https://mathoverflow.net/questions/99032

The question distinguishes elements of finite order in the unit group from
cyclotomic ring maps in the comments. The author explicitly accepts either
and prefers the cyclotomic ring question. We settle that stronger question
for every nonzero commutative ring and every n > 2.

The presentation uses a generator for each finitely generated projective
module, with the direct-sum relations, the tensor product multiplication
relations, and the unit relation. This is the usual ring K₀(R). Using
bundled modules rather than isomorphism classes adds the isomorphism
relations. A rank at any maximal ideal gives a unital ring map to Z.
-/

open scoped TensorProduct

namespace OMA.S_mo_99032

universe u

structure FiniteProjective (R : Type u) [CommRing R] where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]
  [projective : Module.Projective R carrier]

instance {R : Type u} [CommRing R] : CoeSort (FiniteProjective R) (Type u) :=
  ⟨FiniteProjective.carrier⟩

instance {R : Type u} [CommRing R] (P : FiniteProjective R) : AddCommGroup P :=
  P.addCommGroup

instance {R : Type u} [CommRing R] (P : FiniteProjective R) : Module R P :=
  P.module

instance {R : Type u} [CommRing R] (P : FiniteProjective R) : Module.Finite R P :=
  P.finite

instance {R : Type u} [CommRing R] (P : FiniteProjective R) : Module.Projective R P :=
  P.projective

def unitModule (R : Type u) [CommRing R] : FiniteProjective R where
  carrier := R

abbrev Presentation (R : Type u) [CommRing R] := MvPolynomial (FiniteProjective R) ℤ

inductive Relation {R : Type u} [CommRing R] : Presentation R → Prop
  | iso (P Q : FiniteProjective R) (e : P ≃ₗ[R] Q) :
      Relation (MvPolynomial.X P - MvPolynomial.X Q)
  | add (P Q S : FiniteProjective R) (e : S ≃ₗ[R] P × Q) :
      Relation (MvPolynomial.X S - (MvPolynomial.X P + MvPolynomial.X Q))
  | mul (P Q S : FiniteProjective R) (e : S ≃ₗ[R] (P ⊗[R] Q)) :
      Relation (MvPolynomial.X S - MvPolynomial.X P * MvPolynomial.X Q)
  | one : Relation (MvPolynomial.X (unitModule R) - 1)

abbrev KZero (R : Type u) [CommRing R] := Presentation R ⧸ Ideal.span (Set.ofPred Relation)

theorem main :
    ∀ (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ), 2 < n →
      IsEmpty (AdjoinRoot (Polynomial.cyclotomic n ℤ) →+* KZero R) := by
  sorry

end OMA.S_mo_99032
