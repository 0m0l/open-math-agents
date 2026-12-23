import Mathlib

/-!
# Minimizing étale fundamental group in a given function field

Source: https://mathoverflow.net/questions/390918
Credit: @qadmium
By Galois theory a continuous surjection π₁(X) → π₁(Y) is equivalent
to a fully faithful exact functor from finite étale covers of Y to those of X
(Stacks Project, Tags 0BND and 0BN6, Lemma 58.3.11 and Tag 0033).
The functor need not come from a morphism of schemes. No finite-type,
properness or separatedness hypothesis is imposed.
-/

namespace OMA.S_mo_390918

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

def ModelOf (K : Type u) [Field K] (X : Scheme.{u}) : Prop :=
  ∃ _ : IrreducibleSpace X,
    Nonempty (X.functionField ≃+* K) ∧
    ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

abbrev FiniteEtaleCovers (X : Scheme.{u}) :=
  ObjectProperty.FullSubcategory (fun Y : Over X => IsFinite Y.hom ∧ Etale Y.hom)

def FundamentalGroupSurjects (X Y : Scheme.{u}) : Prop :=
  ∃ F : FiniteEtaleCovers Y ⥤ FiniteEtaleCovers X,
    F.Full ∧ F.Faithful ∧ PreservesFiniteLimits F ∧ PreservesFiniteColimits F

theorem main :
    ∀ (K : Type u) [Field K], ∃ Y : Scheme.{u}, ModelOf K Y ∧
      ∀ X : Scheme.{u}, ModelOf K X → FundamentalGroupSurjects X Y := by
  sorry

end OMA.S_mo_390918
