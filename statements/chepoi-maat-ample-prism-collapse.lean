import Mathlib

namespace OMA.S_chepoi_maat_ample_prism_collapse

universe u v

variable {ι : Type u}

/-- A nonempty box, ordered by inclusion in every coordinate. -/
abbrev Box (A : ι → Type v) := ∀ i, {B : Set (A i) // B.Nonempty}

variable {A : ι → Type v}

/-- The vertices of the product of simplices indexed by a box. -/
def vertices (B : Box A) : Set (∀ i, A i) :=
  {x | ∀ i, x i ∈ (B i).val}

/-- The nonempty cells of the prism complex of S. -/
def prismComplex (S : Set (∀ i, A i)) : Set (Box A) :=
  {B | vertices B ⊆ S}

/-- Every choice of one block in each coordinate has product meeting S. -/
def Shatters (S : Set (∀ i, A i)) (P : ∀ i, Setoid.Partitions (A i)) : Prop :=
  ∀ C : ∀ i, Set (A i), (∀ i, C i ∈ (P i).toSet) →
    ∃ x ∈ S, ∀ i, x i ∈ C i

/-- Each factor of the box contains exactly one point of each corresponding block. -/
def IsProductTransversal (B : Box A) (P : ∀ i, Setoid.Partitions (A i)) : Prop :=
  ∀ i, ∀ C ∈ (P i).toSet, ∃! a, a ∈ C ∧ a ∈ (B i).val

/-- Every shattered product of coordinate partitions has a product transversal in S. -/
def Ample (S : Set (∀ i, A i)) : Prop :=
  ∀ P : ∀ i, Setoid.Partitions (A i), Shatters S P →
    ∃ B ∈ prismComplex S, IsProductTransversal B P

/-- Delete a free facet and its unique maximal coface.
The cover relation on boxes expresses codimension one. -/
def ElementaryCollapse (K L : Set (Box A)) : Prop :=
  ∃ σ ∈ K, ∃ τ ∈ K, σ ⋖ τ ∧
    (∀ ρ ∈ K, σ ≤ ρ → ρ ≤ τ) ∧ L = K \ {σ, τ}

/-- The zero-dimensional box corresponding to a single point. -/
def vertex (x : ∀ i, A i) : Box A :=
  fun i => ⟨{x i}, Set.singleton_nonempty _⟩

/-- A finite sequence of elementary collapses, possibly empty, leaves a single vertex. -/
def Collapsible (K : Set (Box A)) : Prop :=
  ∃ x : ∀ i, A i, Relation.ReflTransGen ElementaryCollapse K {vertex x}

/-
Informal proof strategy, pending formal verification.

Deleting one coordinate value a preserves ampleness for a nonempty restriction.
Given a shattered product on the restriction, add a to one block in its
coordinate. The extended product is shattered. If a transversal uses a, its
slice at a meets every combination of blocks in the other coordinates.
Thus the partition with {a} as an extra block is also shattered, since the
old blocks were already witnessed in the restriction. A transversal for
this finer product gives the desired one on removing a. A transversal
avoiding a works directly.

Induct on the number of coordinates, starting with the single empty tuple.
Project away one coordinate. The projection is ample by using the one-block
partition in that coordinate. For every projected box D, let F(D) be the
set of values t with D × {t} contained in S. Restrict the other coordinates
to D by repeated deletions. Their discrete partitions together with the
one-block partition are shattered, so F(D) is nonempty.

Lift each collapse (σ, τ) of the projection. Over each remaining D the cells
are (D, H) for nonempty H ⊆ F(D). Fix t ∈ F(τ) ⊆ F(σ). For H ⊆ F(σ) missing t
and meeting F(σ) ∖ F(τ), pair (σ, H) with (σ, H ∪ {t}) in decreasing order
of size of H. No such H lifts over τ. Then for nonempty H ⊆ F(τ), pair
(σ, H) with (τ, H), again in decreasing order of size. In both passes
freeness follows since the only possible base cofaces are σ and τ and
the larger competing lifts have already gone. This leaves precisely the
cells over the remaining base. Over the final vertex a simplex remains,
which collapses to any chosen vertex by pairing faces missing it with
the faces obtained by adjoining it, largest first.
-/

/-- Conjecture 15 of arXiv:2607.04014v1.
The prism complex of every nonempty ample subset of a finite Cartesian
product is collapsible. -/
theorem main :
    ∀ (ι : Type u) [Finite ι] (A : ι → Type v) [∀ i, Finite (A i)]
      (S : Set (∀ i, A i)), S.Nonempty → Ample S → Collapsible (prismComplex S) := by sorry

end OMA.S_chepoi_maat_ample_prism_collapse
