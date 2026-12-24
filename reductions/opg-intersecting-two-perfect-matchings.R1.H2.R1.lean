import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1
import Mathlib

/-!
# Step `opg-intersecting-two-perfect-matchings.R1.H2`: the complement split

`H2` of that reduction is the relative second-matching step: given *one* perfect matching `M₁` of a
bridgeless cubic graph, find a second perfect matching `M₂` whose intersection with `M₁` contains no odd
edge-cut.

The split is by **whether the complement of `M₁` is already a perfect matching** — the first thing any proof
of this statement tries, and a genuine division of the work:

* `H1` — the complement of `M₁` **is** a perfect matching. Then taking `M₂` to be that complement gives
  `M₁ ∩ M₂ = ∅`; the intersection is empty and hence contains no odd edge-cut. This case needs only the
  trivial observation that the empty edge set has no odd cut.
* `H2` — the complement is **not** a perfect matching. Then a genuine re-routing of alternating cycles is
  required, which is where the substance of the theorem lives.

The two cases are exhaustive by construction, and a proof of either is progress on `H2` alone.
-/

-- Reduction opg-intersecting-two-perfect-matchings.R1.H2.R1 of step
-- opg-intersecting-two-perfect-matchings.R1.H2
-- Credit: @thread3d

namespace OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R1

open SimpleGraph OMA.S_opg_intersecting_two_perfect_matchings

/-- The easy case: the complement of `M₁` is itself a perfect matching, so the intersection is empty. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
      ∀ M₁ : G.Subgraph, M₁.IsPerfectMatching →
        (∃ M₂ : G.Subgraph, M₂.IsPerfectMatching ∧ M₁.edgeSet ∩ M₂.edgeSet = ∅) →
          ∃ M₂ : G.Subgraph, M₂.IsPerfectMatching ∧
            ¬ ContainsOddEdgeCut G (M₁.edgeSet ∩ M₂.edgeSet)

/-- The substantive case: no perfect matching is edge-disjoint from `M₁`, so a re-routing is needed. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
      ∀ M₁ : G.Subgraph, M₁.IsPerfectMatching →
        (¬ ∃ M₂ : G.Subgraph, M₂.IsPerfectMatching ∧ M₁.edgeSet ∩ M₂.edgeSet = ∅) →
          ∃ M₂ : G.Subgraph, M₂.IsPerfectMatching ∧
            ¬ ContainsOddEdgeCut G (M₁.edgeSet ∩ M₂.edgeSet)

theorem main : H1 → H2 → OMA.R_opg_intersecting_two_perfect_matchings_R1.H2 := by
  intro h1 h2 V fV G dG hreg hbridge M₁ hM₁
  by_cases hdisj : ∃ M₂ : G.Subgraph, M₂.IsPerfectMatching ∧ M₁.edgeSet ∩ M₂.edgeSet = ∅
  · exact h1 V G hreg hbridge M₁ hM₁ hdisj
  · exact h2 V G hreg hbridge M₁ hM₁ hdisj

end OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R1
