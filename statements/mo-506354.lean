import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Nonexpansive bijections of ℵ₁-dense planar sets under Martin's axiom

Source: https://mathoverflow.net/questions/506354
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This is Problem 2 of the post, concerning the Euclidean plane and MA(ℵ₁).
A set is ℵ₁-dense when its intersection with each nonempty open set has cardinality ℵ₁.
The forcing convention is that smaller conditions are stronger.
-/

namespace OMA.S_mo_506354

open scoped Cardinal

/-- A forcing poset has the countable chain condition if every family of pairwise
incompatible conditions is countable. -/
def HasCountableChainCondition (P : Type) [PartialOrder P] : Prop :=
  ∀ A : Set P,
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r : P, r ≤ p ∧ r ≤ q) → A.Countable

/-- Martin's axiom for families of at most ℵ₁ dense sets. -/
def MartinsAxiomAlephOne : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P], HasCountableChainCondition P →
    ∀ (I : Type) (_ : Cardinal.mk I ≤ ℵ₁) (D : I → Set P),
      (∀ (i : I) (p : P), ∃ q ∈ D i, q ≤ p) →
      ∃ G : Set P, G.Nonempty ∧
        (∀ p ∈ G, ∀ q : P, p ≤ q → q ∈ G) ∧
        (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q) ∧
        ∀ i : I, (G ∩ D i).Nonempty

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A set meets every nonempty open patch of the plane in exactly ℵ₁ points. -/
def IsAlephOneDense (A : Set Plane) : Prop :=
  ∀ U : Set Plane, IsOpen U → U.Nonempty → Cardinal.mk ↥(A ∩ U) = ℵ₁

theorem main : MartinsAxiomAlephOne →
    ∀ A B : Set Plane, IsAlephOneDense A → IsAlephOneDense B →
      ∃ f : A ≃ B, LipschitzWith 1 f := by
  sorry

end OMA.S_mo_506354
