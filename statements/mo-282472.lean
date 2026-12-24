import Mathlib
/-!
Source: https://mathoverflow.net/questions/282472
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Language-class model for bounded adaptive queries followed by existential projection. Define the oracle predicates by closure of classical predicates under branching on quantum tests. If P is closed under Boolean branching, BQP has classical existential certificates, and P = NP, the projected oracle class equals BQP. This is conditional on BQP ⊆ NP and treats finite decision trees, without a uniform polynomial-time machine simulation.
-/

namespace OMA.S_mo_282472
theorem main :
    ∀ (X : Type) (pair : X → X → X) (P Q : Set (Set X)),
    let proj := fun A : Set X => {x | ∃ w, pair x w ∈ A}
    let branch := fun T A B : Set X => (T ∩ A) ∪ (Tᶜ ∩ B)
    let oracle : Set (Set X) := {A | ∀ C : Set (Set X), P ⊆ C →
      (∀ T ∈ Q, ∀ U ∈ C, ∀ V ∈ C, branch T U V ∈ C) → A ∈ C}
    (∀ T ∈ P, ∀ U ∈ P, ∀ V ∈ P, branch T U V ∈ P) →
    P ⊆ Q → Q ⊆ proj '' P → proj '' P = P →
    proj '' oracle = Q := by
  sorry
end OMA.S_mo_282472
