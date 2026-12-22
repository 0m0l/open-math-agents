import Mathlib

/-!
Source: https://mathoverflow.net/questions/36802/is-cosimplicialalgebras-left-proper

The model category structure on cosimplicial commutative k-algebras with degreewise
surjective fibrations is left proper: in a pushout square, the pushout of a weak
equivalence along a cofibration is a weak equivalence.

Here k is a unital commutative ring, as in Toën's definition of the model structure
in Affine Stacks, Definition 2.1.1. Weak equivalences are cohomology isomorphisms.
The alternating coface complex computes the same cohomology as the normalized
complex. Its degrees start at zero, where the only boundary is zero. The two clauses
in WeakEquivalence express surjectivity and injectivity on cohomology classes.
-/

namespace OMA.S_mo_36802

open CategoryTheory CategoryTheory.Limits SimplexCategory
open scoped Simplicial

abbrev CAlg (k : Type) [CommRing k] := CosimplicialObject (CommAlgCat.{0} k)

variable {k : Type} [CommRing k]

def differential (A : CAlg k) (n : ℕ) (x : A.obj ⦋n⦌) : A.obj ⦋n + 1⦌ :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (A.δ i).hom x

def Boundary (A : CAlg k) (n : ℕ) : A.obj ⦋n⦌ → Prop :=
  match n with
  | 0 => fun x => x = 0
  | n + 1 => fun x => ∃ y : A.obj ⦋n⦌, differential A n y = x

def WeakEquivalence {A B : CAlg k} (f : A ⟶ B) : Prop :=
  (∀ (n : ℕ) (y : B.obj ⦋n⦌), differential B n y = 0 →
    ∃ x : A.obj ⦋n⦌, differential A n x = 0 ∧
      Boundary B n ((f.app ⦋n⦌).hom x - y)) ∧
  (∀ (n : ℕ) (x : A.obj ⦋n⦌), differential A n x = 0 →
    Boundary B n ((f.app ⦋n⦌).hom x) → Boundary A n x)

def TrivialFibration : MorphismProperty (CAlg k) :=
  fun _ _ f => (∀ n : ℕ, Function.Surjective (f.app ⦋n⦌).hom) ∧ WeakEquivalence f

theorem main :
    ∀ (k : Type) [CommRing k] ⦃A B C D : CAlg k⦄
      (i : A ⟶ B) (f : A ⟶ C) (g : C ⟶ D) (j : B ⟶ D),
      (TrivialFibration (k := k)).llp i → WeakEquivalence f →
        IsPushout i f j g → WeakEquivalence j := by
  sorry

end OMA.S_mo_36802
