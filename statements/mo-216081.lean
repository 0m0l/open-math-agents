import Mathlib

/-!
# Lattice Flatness Measure
Source: https://mathoverflow.net/questions/216081 (malaverdiere, CC BY-SA 3.0).
Credit: @sturdy4days

Use the interior of a bounded lattice, ordered as in the original lattice.
Two distinct retained points conflict if they have a common interior lower
or upper bound in the original lattice. Their meet must be bottom and
their join must be top for their retention to give a flat sublattice.
The raw defect is the least cardinality of a deletion set. On finite
lattices divide by the original interior size, with zero for an empty one.
-/

noncomputable section
open Finset

namespace OMA.S_mo_216081

section Measure

variable {A : Type} [PartialOrder A]

def Conflict (I : Set A) (a b : A) : Prop :=
  a ≠ b ∧ ∃ z ∈ I, (z ≤ a ∧ z ≤ b) ∨ (a ≤ z ∧ b ≤ z)

def Flat (I S : Set A) : Prop :=
  S ⊆ I ∧ ∀ a ∈ S, ∀ b ∈ S, ¬ Conflict I a b

def defect (I : Set A) : Cardinal :=
  sInf {c | ∃ D : Set A, D ⊆ I ∧ Flat I (I \ D) ∧ Cardinal.mk D = c}

def Isolated (I J : Set A) : Prop :=
  ∀ a ∈ J, ∀ b ∈ I ∪ J, a ≤ b ∨ b ≤ a → a = b

def Laws : Prop :=
  ∀ (A : Type) [PartialOrder A] (I : Set A),
  (∀ c : Cardinal, defect I ≤ c ↔ ∃ D : Set A, D ⊆ I ∧ Cardinal.mk D ≤ c ∧
    ∀ a ∈ I, ∀ b ∈ I, Conflict I a b → a ∈ D ∨ b ∈ D) ∧
  (defect I = 0 ↔ ∀ a ∈ I, ∀ b ∈ I, a ≤ b → a = b) ∧
  (∀ J : Set A, Isolated I J → defect (I ∪ J) = defect I)

end Measure

/-- Two disjoint copies of G joined to a clique of the same total size.
The first bit marks a vertex in the clique and the second indexes copies. -/
abbrev Point (V : Type) := Bool × Bool × V

section Graph

variable {V : Type} (G : SimpleGraph V)

def Link (x y : Point V) : Prop :=
  x.1 = true ∨ y.1 = true ∨ (x.2.1 = y.2.1 ∧ G.Adj x.2.2 y.2.2)

/-- The interior of the inclusion lattice of vertices and edges. -/
def middle : Set (Finset (Point V)) :=
  {s | s.Nonempty ∧ s.card ≤ 2 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Link G x y}

def Indep (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y

def HasFlat (t : ℕ) : Prop :=
  ∃ S : Finset (Finset (Point V)), t ≤ S.card ∧ Flat (middle G) (S : Set _)

end Graph

def inside {L : Type} [Lattice L] [BoundedOrder L] : Set L :=
  {x | x ≠ ⊥ ∧ x ≠ ⊤}

/-- With endpoints adjoined, two interiors have their intersection for meet.
Their union is their join if it is in the family, otherwise the join is top.
There are exactly two nontrivial interior levels. -/
def HeightThree {U : Type} [Fintype U] [DecidableEq U] (I : Set (Finset U)) : Prop :=
  ∅ ∉ I ∧ univ ∉ I ∧
  (∀ x ∈ I, ∀ y ∈ I,
    (x ∩ y = ∅ ∨ x ∩ y ∈ I) ∧
    (x ∪ y ∈ I ∨ ¬ ∃ z ∈ I, x ⊆ z ∧ y ⊆ z)) ∧
  (∃ x ∈ I, ∃ y ∈ I, x ⊂ y) ∧
  (∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x ⊂ y → ¬ y ⊂ z)

/-- The first three properties answer the definition request, including
the dilution condition in the follow-up. The last property gives the
exact cost of the construction from a graph, at every threshold.
In the vertex-edge lattice this optimization is total matching, as in
D. Manlove (1999), https://doi.org/10.1016/S0166-218X(98)00147-4. -/
theorem main :
    Laws ∧
    (∀ (L : Type) [Lattice L] [BoundedOrder L] (S : Set L),
      Flat inside S ↔ S ⊆ inside ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ⊓ b = ⊥ ∧ a ⊔ b = ⊤) ∧
    (∀ (A : Type) [PartialOrder A] (I J : Set A),
      Isolated I J → Disjoint I J → Cardinal.mk I < Cardinal.mk J →
      2 * defect (I ∪ J) < Cardinal.mk (I ∪ J : Set A)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
      HeightThree (middle G) ∧
      ∀ k : ℕ, (∃ s : Finset V, k ≤ s.card ∧ Indep G s) ↔
        defect (middle G) + ((2 * Fintype.card V + k : ℕ) : Cardinal) ≤
          Cardinal.mk (middle G)) := by
  sorry

end OMA.S_mo_216081

end
