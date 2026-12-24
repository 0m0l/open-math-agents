import Mathlib

namespace OMA.S_mo_164371

open Filter Topology

/-- Realcompactness in its closed subspace of a real power formulation. -/
def RealcompactSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (J : Type) (e : X → J → ℝ), IsClosedEmbedding e

/-- A surjection with the lifting and self-lift conditions of MO 164371. -/
def HasRealcompactCover (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (E : Type) (_ : TopologicalSpace E), RealcompactSpace E ∧
    ∃ p : E → X, Continuous p ∧ Function.Surjective p ∧
      (∀ (P : Type) [TopologicalSpace P], RealcompactSpace P →
        ∀ f : P → X, Continuous f → Function.Surjective f →
          ∃ g : E → P, Continuous g ∧ f ∘ g = p) ∧
      (∀ g : E → E, Continuous g → p ∘ g = p → IsHomeomorph g)

/-- Countable completeness in the countable partition formulation. -/
def CountablyCompleteUF {I : Type} (U : Ultrafilter I) : Prop :=
  ∀ f : I → ℕ, ∃ n, ∀ᶠ i in (U : Filter I), f i = n

/-- Absence of a nonprincipal countably complete ultrafilter on any small set. -/
def AllPrincipal : Prop :=
  ∀ (I : Type) (U : Ultrafilter I), CountablyCompleteUF U →
    ∃ a, ∀ᶠ i in (U : Filter I), i = a

/-- The unrestricted question, including the measurable cardinal case. -/
theorem main :
    (∀ (X : Type) [TopologicalSpace X], RealcompactSpace X → HasRealcompactCover X) ↔
      AllPrincipal := by sorry

end OMA.S_mo_164371
