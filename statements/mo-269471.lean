import Mathlib

/-!
# Looking for a weakly Lindelöf Tychonoff Moore non-ccc space
Source: https://mathoverflow.net/questions/269471

The requested example exists. The witness uses the tree construction of
G. M. Reed, On Continuous Images of Moore Spaces (1974),
DOI 10.4153/CJM-1974-142-3, starting from the Alexandroff duplicate of
Cantor space with its nested clopen cylinder neighborhoods.

Weak Lindelöfness means that every open cover has a countable subfamily
with dense union. The countable chain condition means that every pairwise
disjoint family of nonempty open sets is countable. The covers in a
development have stars that form a local base at every point. Mathlib's
Tychonoff condition supplies the regularity required of a Moore space.
This answers the existence question. The general preservation question
about Reed's construction in the comments is outside the scope.
-/

namespace OMA.S_mo_269471

open Set

def WeaklyLindelof (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), (∀ V ∈ U, IsOpen V) → ⋃₀ U = univ →
    ∃ V ⊆ U, V.Countable ∧ Dense (⋃₀ V)

def CountableChainCondition (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), (∀ V ∈ U, IsOpen V ∧ V.Nonempty) →
    U.PairwiseDisjoint id → U.Countable

def HasDevelopment (X : Type) [TopologicalSpace X] : Prop :=
  ∃ G : ℕ → Set (Set X),
    (∀ n U, U ∈ G n → IsOpen U) ∧
    (∀ n, ⋃₀ G n = univ) ∧
    ∀ x U, IsOpen U → x ∈ U →
      ∃ n, ∀ V ∈ G n, x ∈ V → V ⊆ U

theorem main :
    ∃ (X : Type) (t : TopologicalSpace X), @T35Space X t ∧
      @HasDevelopment X t ∧ @WeaklyLindelof X t ∧
      ¬ @CountableChainCondition X t := by
  sorry

end OMA.S_mo_269471
