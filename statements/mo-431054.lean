import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The determinacy number is the continuum

Source: https://mathoverflow.net/questions/431054
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We state the author's proposed obstruction to a small determinacy number. For each cardinal
strictly below the continuum, there is a payoff set for which neither player has a family
of that many strategies that collectively defeats every strategy of the opponent.
-/

namespace OMA.S_mo_431054

open Cardinal

abbrev Strategy := List ℕ → ℕ

/-- The first n moves produced by two strategies, with player I moving first. -/
def history (s t : Strategy) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let h := history s t n
    h ++ [if n % 2 = 0 then s h else t h]

/-- The infinite play produced by two strategies. -/
def play (s t : Strategy) (n : ℕ) : ℕ :=
  if n % 2 = 0 then s (history s t n) else t (history s t n)

theorem main : ∀ κ : Cardinal.{0}, κ < 𝔠 →
    ∃ A : Set (ℕ → ℕ),
      (∀ S : Set Strategy, #S ≤ κ → ∃ t : Strategy, ∀ s ∈ S, play s t ∉ A) ∧
      (∀ T : Set Strategy, #T ≤ κ → ∃ s : Strategy, ∀ t ∈ T, play s t ∈ A) := by
  sorry

end OMA.S_mo_431054
