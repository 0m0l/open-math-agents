import Mathlib

/-!
Erde, Gollin, Joó, Knappe, and Pitz, arXiv:1907.09338, §4.
The indices of the packing and covering are finite, while the multigraph
may have infinitely many vertices and edges. Separate edge indices allow
parallel edges, and the chosen orientation only defines the signed incidence
vectors.

A spanning tree is expressed using its incidence vectors over ℚ. Independence
is the forest condition (a finite cycle gives exactly a circuit), and spanning
all differences of vertex unit vectors is the connectivity condition. A path
gives such a difference by telescoping. Conversely, summing coordinates on one
connected component rules out spanning a difference between components.
-/

open Set

namespace OMA.S_arxiv_1907_09338

universe u v

variable {V : Type u} {E : Type v}

noncomputable def incidence (source target : E → V) (e : E) : V →₀ ℚ :=
  Finsupp.single (target e) 1 - Finsupp.single (source e) 1

def SpanningTree (source target : E → V) (B : Set E) : Prop :=
  LinearIndepOn ℚ (incidence source target) B ∧
  ∀ x y : V, Finsupp.single y (1 : ℚ) - Finsupp.single x 1 ∈
    Submodule.span ℚ (incidence source target '' B)

theorem main : ∀ (V : Type u) (E : Type v) (source target : E → V),
    (∀ e, source e ≠ target e) → ∀ k : ℕ,
    ((∃ P : Fin k → Set E, (∀ i, SpanningTree source target (P i)) ∧
        univ.PairwiseDisjoint P) ∧
      (∃ Q : Fin k → Set E, (∀ i, SpanningTree source target (Q i)) ∧
        (⋃ i, Q i) = univ)) ↔
    (∃ T : Fin k → Set E, (∀ i, SpanningTree source target (T i)) ∧
      univ.PairwiseDisjoint T ∧ (⋃ i, T i) = univ) := by
  sorry

end OMA.S_arxiv_1907_09338
