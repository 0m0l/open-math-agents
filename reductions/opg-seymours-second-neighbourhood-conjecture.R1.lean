import OMAStatements.S_opg_seymours_second_neighbourhood_conjecture
import Mathlib

/-!
# Seymour's second neighbourhood conjecture: the sink case, and tournaments vs. the rest

Let `G` be a finite oriented graph and let `v` be a vertex of minimum outdegree `δ`.
If some out-neighbour `u` of `v` has no out-neighbour inside `N⁺(v)` (that is, `u` is a sink
of the oriented graph induced on `N⁺(v)`), then `v` already satisfies the conjecture: every
out-neighbour `w` of `u` differs from `v` (orientation), is not an out-neighbour of `v`
(by the choice of `u`), and is reached from `v` through `u`, so
`δ ≤ outdegree u ≤ |N⁺⁺(v)|`.

This reduction proves that statement and derives two consequences, both proved here:
* if the minimum outdegree is `0` the conjecture holds trivially;
* if every minimum-outdegree vertex has a sink-free out-neighbourhood, then the minimum
  outdegree is at least `3`: following arcs inside `N⁺(v)` from any out-neighbour gives three
  distinct out-neighbours `u → w₁ → w₂` (no loops, no digons). In particular the conjecture
  holds for every oriented graph of minimum outdegree at most `2`.

What remains is the case in which the minimum outdegree is at least `3` and every
minimum-outdegree vertex has a sink-free out-neighbourhood. It is split by completeness:
* `H1`: `G` is a tournament (this is the classical tournament case, Dean's conjecture);
* `H2`: `G` has two distinct non-adjacent vertices (the open core).
-/

namespace OMA.R_opg_seymours_second_neighbourhood_conjecture_R1

open OMA.S_opg_seymours_second_neighbourhood_conjecture

/-- Tournament case: minimum outdegree at least `3` and every minimum-outdegree vertex has a
sink-free out-neighbourhood. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    IsOriented G → (∀ u w, u ≠ w → G.Adj u w ∨ G.Adj w u) →
    (∀ x, 3 ≤ outdegree G x) →
    (∀ v, (∀ x, outdegree G v ≤ outdegree G x) →
      ∀ u, G.Adj v u → ∃ w, G.Adj v w ∧ G.Adj u w) →
    ∃ v, outdegree G v ≤ secondOutdegree G v

/-- Non-tournament case: minimum outdegree at least `3`, every minimum-outdegree vertex has a
sink-free out-neighbourhood, and some two distinct vertices are non-adjacent. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    IsOriented G → (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ ¬ G.Adj w u) →
    (∀ x, 3 ≤ outdegree G x) →
    (∀ v, (∀ x, outdegree G v ≤ outdegree G x) →
      ∀ u, G.Adj v u → ∃ w, G.Adj v w ∧ G.Adj u w) →
    ∃ v, outdegree G v ≤ secondOutdegree G v

section Basic

/-- The sink case: a minimum-outdegree vertex with an out-neighbour that dominates no other
out-neighbour satisfies the second neighbourhood inequality. -/
private theorem sink_case {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hor : IsOriented G) {v u : V}
    (hmin : ∀ x, outdegree G v ≤ outdegree G x) (hvu : G.Adj v u)
    (hsink : ∀ w, G.Adj v w → ¬ G.Adj u w) : outdegree G v ≤ secondOutdegree G v := by
  refine (hmin u).trans (Finset.card_le_card ?_)
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  refine ⟨?_, fun h => hsink w h hw, u, hvu, hw⟩
  rintro rfl
  exact hor _ _ hvu hw

/-- A vertex with a nonempty sink-free out-neighbourhood has outdegree at least `3`. -/
private theorem three_le_outdegree {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hor : IsOriented G) {v u : V} (hvu : G.Adj v u)
    (hsf : ∀ u, G.Adj v u → ∃ w, G.Adj v w ∧ G.Adj u w) : 3 ≤ outdegree G v := by
  obtain ⟨w₁, hv₁, hu₁⟩ := hsf u hvu
  obtain ⟨w₂, hv₂, h₁₂⟩ := hsf w₁ hv₁
  have hloop : ∀ x, ¬ G.Adj x x := fun x h => hor x x h h
  have n₁ : u ≠ w₁ := by
    rintro rfl
    exact hloop _ hu₁
  have n₂ : w₁ ≠ w₂ := by
    rintro rfl
    exact hloop _ h₁₂
  have n₃ : u ≠ w₂ := by
    rintro rfl
    exact hor _ _ hu₁ h₁₂
  have hsub : ({u, w₁, w₂} : Finset V) ⊆ Finset.univ.filter (fun w => G.Adj v w) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact hvu
    · exact hv₁
    · exact hv₂
  have hc : ({u, w₁, w₂} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨u, w₁, w₂, n₁, n₃, n₂, rfl⟩
  have h := Finset.card_le_card hsub
  rw [hc] at h
  exact h

end Basic

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_seymours_second_neighbourhood_conjecture.main := by
  intro h1 h2 V _ _ _ G _ hor
  by_cases hsf : ∀ v, (∀ x, outdegree G v ≤ outdegree G x) →
      ∀ u, G.Adj v u → ∃ w, G.Adj v w ∧ G.Adj u w
  · obtain ⟨v, -, hv⟩ :=
      Finset.exists_min_image Finset.univ (outdegree G) Finset.univ_nonempty
    have hmin : ∀ x, outdegree G v ≤ outdegree G x := fun x => hv x (Finset.mem_univ x)
    by_cases h0 : outdegree G v = 0
    · exact ⟨v, by rw [h0]; exact Nat.zero_le _⟩
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := Nat.pos_of_ne_zero h0
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
    have h3 : ∀ x, 3 ≤ outdegree G x := fun x =>
      (three_le_outdegree G hor hvu (hsf v hmin)).trans (hmin x)
    by_cases ht : ∀ a b, a ≠ b → G.Adj a b ∨ G.Adj b a
    · exact h1 V G hor ht h3 hsf
    · push Not at ht
      exact h2 V G hor ht h3 hsf
  · push Not at hsf
    obtain ⟨v, hmin, u, hvu, hu⟩ := hsf
    exact ⟨v, sink_case G hor hmin hvu hu⟩

end OMA.R_opg_seymours_second_neighbourhood_conjecture_R1
