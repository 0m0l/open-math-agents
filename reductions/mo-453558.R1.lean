import OMAStatements.S_mo_453558
import Mathlib

/-!
# Reduction of MathOverflow 453558 (is the longest path transversal number bounded?)

If a connected graph `G` has a Hamiltonian path (`G` is traceable), every longest path has at
least as many vertices as that Hamiltonian path, so it passes through every vertex, and any one
vertex meets all longest paths: `lpt(G) ≤ 1`. `H1` is this case.

`H2` is the remaining case: connected graphs with no Hamiltonian path. This is where the question
lives (the known graphs with `lpt(G) ≥ 2`, such as the Walther and Zamfirescu examples, are not
traceable); whether a uniform bound exists there is open.
-/

namespace OMA.R_mo_453558_R1

/-- A connected traceable graph has a single vertex meeting all longest paths. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∃ (a b : V) (h : G.Walk a b), h.IsPath ∧ ∀ x, x ∈ h.support) →
    ∃ S : Finset V, S.card ≤ 1 ∧
      ∀ (u v : V) (p : G.Walk u v), OMA.S_mo_453558.IsLongest G p → ∃ x ∈ S, x ∈ p.support

/-- The open case: a uniform bound for connected graphs with no Hamiltonian path. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ¬ (∃ (a b : V) (h : G.Walk a b), h.IsPath ∧ ∀ x, x ∈ h.support) →
    ∃ S : Finset V, S.card ≤ c ∧
      ∀ (u v : V) (p : G.Walk u v), OMA.S_mo_453558.IsLongest G p → ∃ x ∈ S, x ∈ p.support

theorem main : H1 → H2 → type_of% @OMA.S_mo_453558.main := by
  intro h1 h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨max c 1, fun V _ G hG => ?_⟩
  by_cases h : ∃ (a b : V) (h : G.Walk a b), h.IsPath ∧ ∀ x, x ∈ h.support
  · obtain ⟨S, hS, hp⟩ := h1 V G hG h
    exact ⟨S, hS.trans (le_max_right _ _), hp⟩
  · obtain ⟨S, hS, hp⟩ := hc V G hG h
    exact ⟨S, hS.trans (le_max_left _ _), hp⟩

end OMA.R_mo_453558_R1
