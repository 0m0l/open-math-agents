import Mathlib

/-!
# Two cardinal obstructions

Source: https://mathoverflow.net/questions/218458

The question asks whether the finite-chain condition on complete types
implies existence of models for every pair of infinite cardinals.
The chain condition is also defined with a finite parameter set, as
suggested in the comments. The original condition takes this set to be empty.
-/

open FirstOrder
open scoped FirstOrder Cardinal

namespace OMA.S_mo_218458

/-- The realization set of a parameter-free unary formula. -/
def realized {L : Language} (φ : L.Formula Unit) (M : Type) [L.Structure M] : Set M :=
  {x | φ.Realize (fun _ => x)}

/-- Evaluate a unary formula whose other free variables name parameters from A. -/
def evalAt {L : Language} {M : Type} [L.Structure M] {A : Set M}
    (φ : L.Formula (Option A)) (x : M) : Prop :=
  φ.Realize (fun a => a.elim x Subtype.val)

/-- Two elements have the same complete first-order type over A. -/
def SameTypeOver {L : Language} {M : Type} [L.Structure M] (A : Set M) (x y : M) : Prop :=
  ∀ φ : L.Formula (Option A), evalAt φ x ↔ evalAt φ y

/-- A definable chain from the distinguished set to the whole model has a
step whose upper set contains infinitely many realizations of one type over
the lower set and the fixed finite parameter set. -/
def ChainCondition {L : Language} {M : Type} [L.Structure M]
    (φ : L.Formula Unit) (B : Finset M) : Prop :=
  ∀ (n : ℕ) (chain : Fin (n + 1) → Set M),
    (∀ i, ∃ ψ : L.Formula (Option (B : Set M)), chain i = {x | evalAt ψ x}) →
    chain 0 = realized φ M → chain (Fin.last n) = Set.univ →
    ∃ (i : Fin n) (S : Set M), S.Infinite ∧ S ⊆ chain i.succ ∧
      ∀ x ∈ S, ∀ y ∈ S, SameTypeOver (L := L) (chain i.castSucc ∪ (B : Set M)) x y

/-- The theory and its distinguished formula admit a model of the given cardinal pair. -/
def Admits {L : Language} (T : L.Theory) (φ : L.Formula Unit) (κ μ : Cardinal) : Prop :=
  ∃ (M : Type) (str : L.Structure M), letI := str
    (M ⊨ T) ∧ Cardinal.mk M = κ ∧ Cardinal.mk (realized φ M) = μ

/-- The proposed implication for infinite cardinal pairs. -/
theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}) (T : L.Theory) (φ : L.Formula Unit),
      (∃ (M : Type) (str : L.Structure M), letI := str
        (M ⊨ T) ∧ ChainCondition φ (∅ : Finset M)) →
      ∀ κ μ : Cardinal, ℵ₀ ≤ μ → μ ≤ κ → Admits T φ κ μ := by
  sorry

end OMA.S_mo_218458
