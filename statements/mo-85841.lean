import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Algebra.Group.Subgroup.Map

/-!
Source: https://mathoverflow.net/questions/85841
Credit: @Kay0k1

Criterion for a given relative curve with section. Work in a cartesian
category, intended to be schemes over the base, with tests T the geometric
points over it. Quotient here means surjectivity on all test points.
Take as input the pointed Albanese mapping property of the Jacobian
J = Pic^0 and generation of its geometric points by degree-zero divisors,
expressed as differences of Abel images. Group notation is multiplicative.

There is a quotient J to A exactly when the curve admits a map to A
whose pairwise differences generate on every test fibre. The map need
not be pointed: translation by the value along the section leaves all
differences unchanged. The proof computes the image subgroup on each
test object, not just a necessary dimension constraint. This reduction
does not construct a relative curve over an arbitrary projective base
or assert flatness of the resulting morphism.
-/

namespace OMA.S_mo_85841


open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

def differences {D : Type 1} [Category.{0} D] [CartesianMonoidalCategory D]
    {C A : D} [GrpObj A] (f : C ⟶ A) (T : D) : Subgroup (T ⟶ A) :=
  Subgroup.closure (Set.range (fun p : (T ⟶ C) × (T ⟶ C) => (p.1 ≫ f) / (p.2 ≫ f)))

theorem main :
    ∀ (D : Type 1) [Category.{0} D] [CartesianMonoidalCategory D]
      (C J A : D) [GrpObj J] [GrpObj A] (test : D → Prop)
      (p : 𝟙_ D ⟶ C) (b : C ⟶ J),
      (∀ f : C ⟶ A, p ≫ f = 1 → ∃ q : J ⟶ A, IsMonHom q ∧ b ≫ q = f) →
      (∀ T, test T → differences b T = ⊤) →
      ((∃ q : J ⟶ A, IsMonHom q ∧
        ∀ T, test T → Function.Surjective (fun x : T ⟶ J => x ≫ q)) ↔
       ∃ f : C ⟶ A, ∀ T, test T → differences f T = ⊤) := by
  sorry

end OMA.S_mo_85841
