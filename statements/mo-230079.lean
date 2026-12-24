import Mathlib

/-!
# Non-Standard Derived Equivalences of Non-Flat Algebras

Source: https://mathoverflow.net/questions/230079
Credit: @qadmium
Use the relative version of Schwede, Theorem 3.13 (arXiv:math/0310146, p. 14). For a fixed bimodule complex use Keller, On the construction of triangle equivalences, §1.4, pp. 4–5. The left action is strict on the complex. Its underlying right complex and the regular module must generate the same thick subcategory.
-/

namespace OMA.S_mo_230079

open CategoryTheory
open scoped ModuleCat.Algebra

abbrev RightMod (S : Type) [Ring S] := ModuleCat.{0} Sᵐᵒᵖ

def DerivedEquivalent (k R S : Type) [CommRing k] [Ring R] [Ring S]
    [Algebra k R] [Algebra k S] : Prop :=
  letI := HasDerivedCategory.standard (RightMod R)
  letI := HasDerivedCategory.standard (RightMod S)
  ∃ (e : DerivedCategory (RightMod R) ≌ DerivedCategory (RightMod S))
    (_ : e.functor.CommShift ℤ), e.functor.Linear k ∧ e.functor.IsTriangulated

def GeneratesPerfects {S : Type} [Ring S] [HasDerivedCategory.{1} (RightMod S)]
    (T : DerivedCategory (RightMod S)) : Prop :=
  let regular := (DerivedCategory.singleFunctor (RightMod S) 0).obj (ModuleCat.of Sᵐᵒᵖ S)
  ∀ P : ObjectProperty (DerivedCategory (RightMod S)),
    P.IsTriangulated → P.IsStableUnderRetracts → P.IsClosedUnderIsomorphisms →
      (P T ↔ P regular)

def HasTensorEquivalence (k R S : Type) [CommRing k] [Ring R] [Ring S]
    [Algebra k R] [Algebra k S] : Prop :=
  letI := HasDerivedCategory.standard (RightMod S)
  ∃ (X : CochainComplex (RightMod S) ℤ) (ρ : R →ₐ[k] End X),
    let T := DerivedCategory.Q.obj X
    Function.Bijective (fun r : R => DerivedCategory.Q.map (ρ r)) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ f : T ⟶ T⟦n⟧, f = 0) ∧
    GeneratesPerfects T

theorem main :
    ∃ (k R S : Type) (_ : CommRing k) (_ : Ring R) (_ : Ring S)
      (_ : Algebra k R) (_ : Algebra k S),
      ¬ Module.Flat k R ∧ ¬ Module.Flat k S ∧
      DerivedEquivalent k R S ∧ ¬ HasTensorEquivalence k R S := by
  sorry

end OMA.S_mo_230079
