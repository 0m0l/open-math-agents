import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic

/-!
# Are there good criteria for the topological models where BD-N and BD hold?

Source: https://mathoverflow.net/questions/444276/are-there-good-criteria-for-the-topological-models-where-bd-n-and-bd-hold

The criteria concern both principles in topological sheaf models, using their
Kripke–Joyal interpretation on all opens. The countable hypothesis is local
enumerability by sections of the sheaf of natural numbers. The inequality
`p * f n y ≤ n`, for every positive integer `p`, expresses the original
condition that `f n y / n` tends locally to zero.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_444276

abbrev OpenFamily (X : Type*) := ℕ → Set X

variable {X : Type*} [TopologicalSpace X]

def OpenMembers (S : OpenFamily X) : Prop := ∀ n, IsOpen (S n)

def InhabitedOn (V : Set X) (S : OpenFamily X) : Prop :=
  ∀ x ∈ V, ∃ k, x ∈ S k

def BoundedOn (V : Set X) (S : OpenFamily X) : Prop :=
  ∀ x ∈ V, ∃ B : ℕ, ∀ᶠ y in 𝓝 x, ∀ k, y ∈ S k → k ≤ B

def RangeOn (W : Set X) (S : OpenFamily X) (e : ℕ → LocallyConstant W ℕ) : Prop :=
  ∀ (y : W) k, y.val ∈ S k ↔ ∃ n, e n y = k

def EnumerableOn (V : Set X) (S : OpenFamily X) : Prop :=
  ∀ x ∈ V, ∃ W : Set X, IsOpen W ∧ W ⊆ V ∧ x ∈ W ∧
    ∃ e : ℕ → LocallyConstant W ℕ, RangeOn W S e

def PseudoOn (V : Set X) (S : OpenFamily X) : Prop :=
  ∀ (W : Set X), IsOpen W → W ⊆ V →
    ∀ f : ℕ → LocallyConstant W ℕ, (∀ n (x : W), x.val ∈ S (f n x)) →
    ∀ (x : W) (p : ℕ), 0 < p → ∃ N : ℕ, ∀ᶠ y in 𝓝 x.val,
      ∀ (hy : y ∈ W) (n : ℕ), N ≤ n → p * f n ⟨y, hy⟩ ≤ n

/-- BD in the sheaf model on the given topological space. -/
def BD (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ V : Set X, IsOpen V → ∀ S : OpenFamily X,
    OpenMembers S → InhabitedOn V S → PseudoOn V S → BoundedOn V S

/-- BD-N uses the same internal assertion with the additional requirement of countability. -/
def BDN (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ V : Set X, IsOpen V → ∀ S : OpenFamily X,
    OpenMembers S → InhabitedOn V S → EnumerableOn V S →
      PseudoOn V S → BoundedOn V S

/-- The space has a basis of clopen subsets. -/
def HasClopenBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), U ∈ 𝓝 x →
    ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ C ⊆ U


universe u

/-- Positive criteria for BD-N and BD, and an exact criterion for BD on
first-countable, locally connected T₁ spaces. -/
theorem main :
    (∀ (X : Type u) [TopologicalSpace X] [FirstCountableTopology X], BDN X) ∧
    (∀ (X : Type u) [TopologicalSpace X] [LocallyConnectedSpace X], BDN X) ∧
    (∀ (X : Type u) [TopologicalSpace X] [FirstCountableTopology X], HasClopenBasis X → BD X) ∧
    (∀ (X : Type u) [TopologicalSpace X] [FirstCountableTopology X]
      [T1Space X] [LocallyConnectedSpace X], BD X ↔ DiscreteTopology X) := by
  sorry

end OMA.S_mo_444276
