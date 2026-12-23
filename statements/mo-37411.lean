import Mathlib

/-!
# Decomposability and Proper Connected Subsets of Connected Metric Spaces

Source: https://mathoverflow.net/questions/37411

The question defines a generalized "continuum" to be an infinite, complete, separable,
connected metric space, and asks about the cardinality of the family of proper infinite
connected subsets when compactness is dropped. As established in the top-voted answers
(by Jeff Strom and Daniel Moskovich / user), without compactness every nontrivial connected
metric space `X` is decomposable as the union of two proper infinite connected subsets, and
consequently the collection of all proper infinite connected subsets of `X` is infinite.
-/

namespace OMA.S_mo_37411

/-- The collection of all proper infinite connected subsets of a topological space `X`. -/
def properInfiniteConnected (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  { A : Set X | A ⊂ Set.univ ∧ A.Infinite ∧ IsConnected A }

theorem main :
    ∀ (X : Type) [MetricSpace X] [ConnectedSpace X] [Nontrivial X],
      (∃ A B : Set X,
        A ∈ properInfiniteConnected X ∧
        B ∈ properInfiniteConnected X ∧
        A ∪ B = Set.univ) ∧
      (properInfiniteConnected X).Infinite := by
  sorry

end OMA.S_mo_37411
