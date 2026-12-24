import Mathlib

/-!
# Repeated Homotopy Category of Chain Complexes

Source: https://mathoverflow.net/questions/128461
Credit: @samuelkahessay

The source asks for structural results and applications for K(K(C)),
explicitly welcoming additional hypotheses. Here is a structural result
and an obstruction to totalization. Use unbounded chain complexes in both
variables. No products, coproducts or abelian hypothesis on C are needed.

Any array of objects of C, one per bidegree, can simultaneously be
realized as orthogonal double-stalk retracts of a single object of K(K(C)).
Consequently for any functor to K(D) preserving zero morphisms, a fixed
stalk on B with finite outgoing Hom sets in D can detect the images of
double stalks at only finitely many bidegrees, even allowing arbitrary
input objects. For example, D can be finite dimensional vector spaces over
a finite field. A totalization functor sending (i,j) to i+j is impossible
there, even if one only prescribes its values on one antidiagonal for a
single nonzero object and asks for no compatibility with triangles.
-/

namespace OMA.S_mo_128461

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

abbrev K (C : Type u) [Category.{v} C] [Preadditive C] :=
  HomotopyCategory C (ComplexShape.down ℤ)

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The image of the complex concentrated in degree n in the homotopy category. -/
noncomputable abbrev stalk (n : ℤ) (A : C) : K C :=
  (HomotopyCategory.quotient C (.down ℤ)).obj
    ((HomologicalComplex.single C (.down ℤ) n).obj A)

/-- Outer and inner degrees, in that order. -/
noncomputable abbrev cell (p : ℤ × ℤ) (A : C) : K (K C) :=
  stalk p.1 (stalk p.2 A)

def Fits (X : ℤ × ℤ → C) : Prop :=
  ∃ (M : K (K C)) (i : ∀ p, cell p (X p) ⟶ M) (r : ∀ p, M ⟶ cell p (X p)),
    (∀ p, i p ≫ r p = 𝟙 _) ∧ ∀ p q, p ≠ q → i p ≫ r q = 0

theorem main :
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C],
      (∀ X : ℤ × ℤ → C, Fits X) ∧
      ∀ (D : Type u') [Category.{v'} D] [Preadditive D] [HasZeroObject D]
        (T : K (K C) ⥤ K D) [T.PreservesZeroMorphisms] (B : D),
        (∀ Z : D, Finite (B ⟶ Z)) → ∀ n : ℤ,
        {p : ℤ × ℤ | ∃ (A : C) (f : stalk n B ⟶ T.obj (cell p A)), f ≠ 0}.Finite ∧
        (𝟙 B ≠ 0 → ∀ A : C,
          ¬ ∀ j : ℤ, Nonempty (T.obj (cell (j, n - j) A) ≅ stalk n B)) := by
  sorry

end OMA.S_mo_128461
