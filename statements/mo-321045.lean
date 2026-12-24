import Mathlib

/-!
# Weak generators of the right-bounded derived category of a finite-dimensional algebra

Source: https://mathoverflow.net/questions/321045
Credit: @bufoproover

Let A be a finite-dimensional algebra over a field k. Let B = Hot⁻(Proj A)
be the homotopy category of right-bounded cochain complexes of projective right
A-modules, with no finite generation requirement. Let C = Hot⁻(proj A) be the
full subcategory of those complexes whose terms are finitely generated. These
categories correspond to D⁻(Mod A) and D⁻(mod A), respectively.

Let P be a perfect object of B, represented by a bounded cochain complex of
finitely generated projective right A-modules. Suppose P weakly generates C:
for every nonzero object X of C there is an integer m and a nonzero morphism
P ⟶ X[m]. Must P already weakly generate B?

Complexes are indexed by the integers, with differentials raising degree by
one. Right-bounded means the terms vanish above some integer, and bounded
means they also vanish below some integer. Right A-modules are represented as
left modules over the opposite ring. The term of X[m] in degree i is the term
of X in degree i + m, with differential multiplied by (−1)^m. Morphisms are
taken up to homotopy, and a nonzero object means one that is not a zero object
in the homotopy category. Equivalently, P weakly generates the category if an
object X is zero whenever every morphism P ⟶ X[m] is zero for every integer m.
The statement below is the affirmative implication.
-/

namespace OMA.S_mo_321045

open CategoryTheory CategoryTheory.Limits

def DetectsZero {V : Type*} [Category* V] [Preadditive V]
    (P X : CochainComplex V ℤ) : Prop :=
  let Q := HomotopyCategory.quotient V (ComplexShape.up ℤ)
  (∀ (m : ℤ) (f : Q.obj P ⟶
      (shiftFunctor (HomotopyCategory V (ComplexShape.up ℤ)) m).obj (Q.obj X)),
    f = 0) → IsZero (Q.obj X)

theorem main :
    ∀ (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A],
      let V := ModuleCat (MulOpposite A)
      ∀ P : CochainComplex V ℤ,
        (∃ n : ℤ, P.IsStrictlyLE n) →
        (∃ n : ℤ, P.IsStrictlyGE n) →
        (∀ i : ℤ, Module.Projective (MulOpposite A) ↥(P.X i)) →
        (∀ i : ℤ, Module.Finite (MulOpposite A) ↥(P.X i)) →
        (∀ X : CochainComplex V ℤ,
          (∃ n : ℤ, X.IsStrictlyLE n) →
          (∀ i : ℤ, Module.Projective (MulOpposite A) ↥(X.X i)) →
          (∀ i : ℤ, Module.Finite (MulOpposite A) ↥(X.X i)) →
          DetectsZero P X) →
        ∀ X : CochainComplex V ℤ,
          (∃ n : ℤ, X.IsStrictlyLE n) →
          (∀ i : ℤ, Module.Projective (MulOpposite A) ↥(X.X i)) →
          DetectsZero P X := by
  sorry

end OMA.S_mo_321045
