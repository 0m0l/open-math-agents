import OMAReductions.R_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever_R1

/-!
Splits `wp-is-every-reversible-cellular-automaton-in-three-or-more-dimensions-locally-rever.R1.H2`
into three-dimensional reversible cellular automata (`d = 3`) and higher dimensions (`4 ≤ d`).
-/

open OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever

namespace OMA.R_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever_R1_H2_R1

/-- Reversible non-unidirectional cellular automata in dimension `d = 3`. -/
def H1 : Prop :=
  ∀ (q : ℕ) (F : Configuration 3 q → Configuration 3 q),
    0 < q → IsCellularAutomaton F → Function.Bijective F →
    (∀ (a : Fin 3) (N : Finset (Position 3)) (update : (↥N → Fin q) → Fin q),
      (∀ c i, F c i = update (fun k => c (i + k.val))) →
      ∃ u ∈ N, ∃ v ∈ N, ∃ j, j ≠ a ∧ u j ≠ v j) →
    ∃ operations : List (Configuration 3 q → Configuration 3 q),
      (∀ G ∈ operations, IsBlockPermutation G ∨ IsPartialShift G) ∧
      operations.foldr Function.comp id = F

/-- Reversible non-unidirectional cellular automata in dimension `4 ≤ d`. -/
def H2 : Prop :=
  ∀ (d q : ℕ) (F : Configuration d q → Configuration d q),
    4 ≤ d → 0 < q → IsCellularAutomaton F → Function.Bijective F →
    (∀ (a : Fin d) (N : Finset (Position d)) (update : (↥N → Fin q) → Fin q),
      (∀ c i, F c i = update (fun k => c (i + k.val))) →
      ∃ u ∈ N, ∃ v ∈ N, ∃ j, j ≠ a ∧ u j ≠ v j) →
    ∃ operations : List (Configuration d q → Configuration d q),
      (∀ G ∈ operations, IsBlockPermutation G ∨ IsPartialShift G) ∧
      operations.foldr Function.comp id = F

theorem main : H1 → H2 →
    OMA.R_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever_R1.H2 := by
  intro h1 h2 d q F hd hq hca hbij hnon1d
  by_cases hd3 : d = 3
  · subst hd3
    exact h1 q F hq hca hbij hnon1d
  · exact h2 d q F (by omega) hq hca hbij hnon1d

end OMA.R_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever_R1_H2_R1
