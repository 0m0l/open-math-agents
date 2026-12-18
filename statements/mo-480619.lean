import Mathlib

/-!
# Is the poset in the following construction stationary ℵ_(α + 2)-linked?

Source: https://mathoverflow.net/questions/480619

The answer is yes for every λ in the question. Georgios Marangelis states the
same result in the proof of Theorem 6.6 of *Shelah's conjecture fails for
higher cardinalities* (https://arxiv.org/abs/2410.19515). The proof here supplies
the ordinal coding for the restriction and club argument.

Write κ = ℵ_α. A node at level ξ is a pair (ξ, i) with i < κ. This is the
usual fixed level labelling of the forcing trees: any level of size at most κ
can be labelled injectively this way. The strict tree order is transitive and
has exactly one predecessor at each lower level. Those predecessors are
ordered by level, so the first coordinate really is the node's height.
The top level β is inhabited and there are no nodes above it, giving height
β + 1. An initial segment retains exactly the nodes and the inherited order
through level β.

A condition is such a tree together with a partial function on the initial
ordinal of λ. Its domain has cardinality κ and its range is the whole top
level, represented by the indices i at that level. The order is the stated
tree end-extension and domain extension, with equality of the assigned
nodes at equal heights and strict tree extension at unequal heights.

In `StationaryLinked μ`, the sequence and the regressive map are indexed by
the well-ordered type of ordinals below the initial ordinal of μ⁺. An index
has an earlier index precisely when it is nonzero. `IsClub` means closed and
cofinal in that order. `Order.cof (Iio i)` is the cofinality of index i, and
a common lower bound expresses compatibility. Here μ = ℵ_(α + 1), so μ⁺ =
ℵ_(α + 2). The theorem takes the cardinal arithmetic 2^κ = κ⁺ directly.
SMP, GMA and weak inaccessibility of 2^(κ⁺) are unnecessary for linkedness.
-/

namespace OMA.S_mo_480619

universe u

open Cardinal Set

/-- The well-ordered type corresponding to a cardinal's initial ordinal. -/
abbrev Index (κ : Cardinal.{u}) := κ.ord.ToType

/-- A level below κ⁺ together with a node index below κ. -/
abbrev Node (κ : Cardinal.{u}) := Index (Order.succ κ) × Index κ

/-- Trees of successor height below the initial ordinal of κ⁺, with width at most κ. -/
structure Tree (κ : Cardinal.{u}) where
  lastLevel : Index (Order.succ κ)
  nodes : Set (Node κ)
  below : Set (Node κ × Node κ)
  levels : ∀ x ∈ nodes, x.1 ≤ lastLevel
  top_nonempty : ∃ i : Index κ, (lastLevel, i) ∈ nodes
  below_levels : ∀ ⦃x y⦄, (x, y) ∈ below → x ∈ nodes ∧ y ∈ nodes ∧ x.1 < y.1
  below_trans : ∀ ⦃x y z⦄, (x, y) ∈ below → (y, z) ∈ below → (x, z) ∈ below
  predecessor : ∀ y ∈ nodes, ∀ ξ < y.1, ∃! x, x.1 = ξ ∧ (x, y) ∈ below

/-- The labels of the nodes on the last level. -/
def Tree.top {κ : Cardinal.{u}} (t : Tree κ) : Set (Index κ) :=
  {i | (t.lastLevel, i) ∈ t.nodes}

/-- Keep exactly the nodes and the inherited order through the shorter tree's last level. -/
def Tree.IsInitialSegment {κ : Cardinal.{u}} (t v : Tree κ) : Prop :=
  t.lastLevel ≤ v.lastLevel ∧
  (∀ x, x ∈ t.nodes ↔ x ∈ v.nodes ∧ x.1 ≤ t.lastLevel) ∧
  (∀ x y, (x, y) ∈ t.below ↔
    (x, y) ∈ v.below ∧ x.1 ≤ t.lastLevel ∧ y.1 ≤ t.lastLevel)

/-- Kurepa-tree forcing conditions with branch labels below λ. -/
structure Condition (κ lam : Cardinal.{u}) where
  tree : Tree κ
  labels : PFun (Index lam) (Index κ)
  dom_card : #labels.Dom = κ
  ran_eq_top : labels.ran = tree.top

/-- The forcing order, with stronger conditions below weaker ones. -/
instance {κ lam : Cardinal.{u}} : LE (Condition κ lam) where
  le q p :=
    p.tree.IsInitialSegment q.tree ∧ p.labels.Dom ⊆ q.labels.Dom ∧
    ∀ ⦃δ i j⦄, i ∈ p.labels δ → j ∈ q.labels δ →
      if p.tree.lastLevel = q.tree.lastLevel then i = j
      else ((p.tree.lastLevel, i), (q.tree.lastLevel, j)) ∈ q.tree.below

/-- The stationary μ⁺-linked property with the regressivity requirement at every nonzero index. -/
def StationaryLinked (μ : Cardinal.{u}) (P : Type u) [LE P] : Prop :=
  ∀ p : Index (Order.succ μ) → P,
    ∃ r : Index (Order.succ μ) → Index (Order.succ μ),
      (∀ i, (∃ j, j < i) → r i < i) ∧
      ∃ C : Set (Index (Order.succ μ)), IsClub C ∧
        ∀ i j, i ∈ C → j ∈ C → Order.cof (Iio i) = μ → Order.cof (Iio j) = μ →
          r i = r j → ∃ q : P, q ≤ p i ∧ q ≤ p j

theorem main : ∀ (α : Ordinal.{u}) (lam : Cardinal.{u}),
    α.card ≤ ℵ₀ →
    (2 : Cardinal.{u}) ^ (ℵ_ α) = ℵ_ (α + 1) →
    (ℵ_ (α + 2)) ≤ lam → lam < (2 : Cardinal.{u}) ^ (ℵ_ (α + 1)) →
    StationaryLinked (ℵ_ (α + 1)) (Condition (ℵ_ α) lam) := by
  sorry

end OMA.S_mo_480619
