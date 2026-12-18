import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Bases
import Mathlib.Order.Zorn

/-!
# MathOverflow 300964: Which spaces are still Lindelöf after forcing with a Suslin tree?

Reference: https://mathoverflow.net/questions/300964

We formalize the general-topology covering hierarchy and ccc / Suslin-tree forcing preservation
of Lindelöfness for arbitrary topological spaces `Y` and forcing posets `T`:
1. Covering hierarchy: every compact subset is Menger, every `σ`-compact subset is Menger, every
   Rothberger subset is Menger, and every Menger subset is Lindelöf (`IsLindelof`).
2. Preservation under continuous maps `f : X → Y`: continuous images preserve `IsSigmaCompact`,
   `IsRothberger`, `IsMenger`, and `IsLindelof`.
3. Hereditary Lindelöfness: in any second-countable topological space `Y`, every subset `S : Set Y`
   (in particular `Set.range f` for any map `f : T → Y`) is Lindelöf.
4. Forcing-name preservation under Suslin-tree / ccc forcing: for any ccc poset `(T, ≤)` (every
   forcing antichain is countable, covering all Suslin trees), any second-countable space `Y`, any
   subset `S : Set Y`, and any `T`-name `(V, cond)` for an open cover of `S`, there exists a
   countable ground-model subfamily `J : Set ι` that still densely covers `S` in `T`.
-/

namespace OMA.S_mo_300964

/-- A subset `S` of a topological space `Y` is `σ`-compact if it is a countable union of compact
subsets. -/
def IsSigmaCompact {Y : Type 0} [TopologicalSpace Y] (S : Set Y) : Prop :=
  ∃ K : ℕ → Set Y, (∀ n : ℕ, IsCompact (K n)) ∧ S = ⋃ n : ℕ, K n

/-- A subset `S` of a topological space `Y` has the Rothberger property (`S₁(𝒪, 𝒪)`). -/
def IsRothberger {Y : Type 0} [TopologicalSpace Y] (S : Set Y) : Prop :=
  ∀ U : ℕ → Set (Set Y),
    (∀ n : ℕ, (∀ V ∈ U n, IsOpen V) ∧ S ⊆ ⋃ V ∈ U n, V) →
    ∃ V : ℕ → Set Y, (∀ n : ℕ, V n ∈ U n) ∧ S ⊆ ⋃ n : ℕ, V n

/-- A subset `S` of a topological space `Y` has the Menger property (`S_fin(𝒪, 𝒪)`). -/
def IsMenger {Y : Type 0} [TopologicalSpace Y] (S : Set Y) : Prop :=
  ∀ U : ℕ → Set (Set Y),
    (∀ n : ℕ, (∀ V ∈ U n, IsOpen V) ∧ S ⊆ ⋃ V ∈ U n, V) →
    ∃ F : ℕ → Finset (Set Y),
      (∀ n : ℕ, (F n : Set (Set Y)) ⊆ U n) ∧ S ⊆ ⋃ n : ℕ, ⋃ V ∈ F n, V

/-- A forcing antichain in a poset `(T, ≤)` is a subset of pairwise incompatible conditions. -/
def IsForcingAntichain {T : Type 0} [Preorder T] (A : Set T) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r : T, r ≤ p ∧ r ≤ q

/-- A forcing poset `(T, ≤)` has the countable chain condition (ccc) if every forcing antichain is
countable (in particular, every Suslin tree satisfies `HasCCC`). -/
def HasCCC (T : Type 0) [Preorder T] : Prop :=
  ∀ A : Set T, IsForcingAntichain A → A.Countable

/-- Core theorems on indestructible Lindelöfness and ccc / Suslin-tree forcing preservation. -/
theorem main :
    -- (1) Covering hierarchy: compact / σ-compact / Rothberger → Menger → Lindelöf
    (∀ (Y : Type 0) [TopologicalSpace Y] (S : Set Y),
      (IsCompact S → IsMenger S) ∧
      (IsSigmaCompact S → IsMenger S) ∧
      (IsRothberger S → IsMenger S) ∧
      (IsMenger S → IsLindelof S)) ∧
    -- (2) Continuous image preservation across the covering hierarchy
    (∀ (X Y : Type 0) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (S : Set X),
      Continuous f →
      (IsSigmaCompact S → IsSigmaCompact (f '' S)) ∧
      (IsRothberger S → IsRothberger (f '' S)) ∧
      (IsMenger S → IsMenger (f '' S)) ∧
      (IsLindelof S → IsLindelof (f '' S))) ∧
    -- (3) Second-countable spaces are hereditarily Lindelöf
    (∀ (Y : Type 0) [TopologicalSpace Y] [SecondCountableTopology Y] (S : Set Y),
      IsLindelof S) ∧
    -- (4) Suslin-tree / ccc forcing preserves Lindelöfness of every subset of a second-countable space
    (∀ (T : Type 0) [Preorder T] (Y : Type 0) [TopologicalSpace Y] [SecondCountableTopology Y]
      (S : Set Y) (ι : Type 0) (V : ι → Set Y) (cond : ι → T),
      HasCCC T →
      (∀ i : ι, IsOpen (V i)) →
      (∀ y ∈ S, ∀ q : T, ∃ p : T, p ≤ q ∧ ∃ i : ι, p ≤ cond i ∧ y ∈ V i) →
      ∃ J : Set ι, J.Countable ∧
        ∀ y ∈ S, ∀ q : T, ∃ r : T, r ≤ q ∧ ∃ j ∈ J, r ≤ cond j ∧ y ∈ V j) := by
  sorry

end OMA.S_mo_300964
