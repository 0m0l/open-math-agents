import Mathlib

/-!
# Is there a star Lindelöf topological group which is not star countable?
Source: https://mathoverflow.net/questions/271098

Yes. A subgroup of a product of two-element groups has a dense
sigma-compact subspace, but an open cover with no countable star
kernel. The predicate below says that a kernel reaches every point
through a common member of the cover, with Lindelöfness taken in
the subspace topology. The post has no answer.
-/

namespace OMA.S_mo_271098

def openCover {X : Type*} [TopologicalSpace X] (U : Set (Set X)) : Prop :=
  (∀ s ∈ U, IsOpen s) ∧ ⋃₀ U = Set.univ

def starCovers {X : Type*} (U : Set (Set X)) (K : Set X) : Prop :=
  ∀ x : X, ∃ s ∈ U, x ∈ s ∧ (s ∩ K).Nonempty

def starLindelof (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), openCover U →
    ∃ K : Set X, IsLindelof K ∧ starCovers U K

def starCountable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), openCover U →
    ∃ K : Set X, K.Countable ∧ starCovers U K

theorem main :
    ∃ (G : Type) (grp : Group G) (top : TopologicalSpace G),
      letI := grp
      letI := top
      T2Space G ∧ IsTopologicalGroup G ∧ starLindelof G ∧ ¬ starCountable G := by
  sorry

end OMA.S_mo_271098
