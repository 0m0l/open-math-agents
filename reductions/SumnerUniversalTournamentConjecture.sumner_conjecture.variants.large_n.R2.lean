import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture

-- Credit: @bigdegenenergy

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_variants_large_n_R2

open Digraph SumnerUniversalTournamentConjecture

/-- The two consistently oriented stars embed at the exact tournament size bound. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (∃ c : W, (∀ x y : W, D.Adj x y ↔ x = c ∧ y ≠ c) ∨
        (∀ x y : W, D.Adj x y ↔ x ≠ c ∧ y = c)) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G

/-- The sufficiently large case restricted to trees that are neither kind of star. -/
def H2 : Prop :=
  ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      ¬ (∃ c : W, (∀ x y : W, D.Adj x y ↔ x = c ∧ y ≠ c) ∨
        (∀ x y : W, D.Adj x y ↔ x ≠ c ∧ y = c)) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G

theorem main : H1 → H2 →
    type_of% @SumnerUniversalTournamentConjecture.sumner_conjecture.variants.large_n := by
  intro hstar hrest
  rcases hrest with ⟨n₀, hrest⟩
  refine ⟨max 2 n₀, ?_⟩
  intro n hn W _ _ D _ hW hD V _ _ G _ hV hG
  by_cases hs : ∃ c : W, (∀ x y : W, D.Adj x y ↔ x = c ∧ y ≠ c) ∨
      (∀ x y : W, D.Adj x y ↔ x ≠ c ∧ y = c)
  · exact hstar n ((le_max_left 2 n₀).trans hn) D hW hD hs G hV hG
  · exact hrest n ((le_max_right 2 n₀).trans hn) D hW hD hs G hV hG

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_variants_large_n_R2
