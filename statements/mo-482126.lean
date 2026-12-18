import Mathlib

namespace OMA.S_mo_482126

/-- Gruenhage W-space: at every point `x`, Player 1 has a winning strategy in the
neighborhood-point game of length `ω` forcing Player 2's sequence to converge to `x`. -/
def IsWSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X,
    ∃ σ : (n : ℕ) → (Fin n → X) → Set X,
      (∀ (n : ℕ) (h : Fin n → X), σ n h ∈ nhds x) ∧
      (∀ p : ℕ → X, (∀ n : ℕ, p n ∈ σ n (fun i => p i.1)) →
        Filter.Tendsto p Filter.atTop (nhds x))

/-- Countable pseudocharacter: every point is a countable intersection of open sets. -/
def HasCountablePseudocharacter (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : ℕ → Set X, (∀ n : ℕ, IsOpen (U n)) ∧ (⋂ n : ℕ, U n) = {x}

/-- Is every W-space with countable pseudocharacter first countable? -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X],
      IsWSpace X → HasCountablePseudocharacter X → FirstCountableTopology X := by
  sorry

end OMA.S_mo_482126
