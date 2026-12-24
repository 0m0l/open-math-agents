import Mathlib

/-!
# Which side has winning strategy in Go?

Source: https://math.stackexchange.com/questions/229733
Credit: @yhay81

The question observes that Go is a finite two-person game of perfect information
without draws, invokes Zermelo's theorem to assert that strictly one of the two
players (Black or White) has a winning strategy, and asks which side wins.

This statement formalizes Zermelo's determinacy theorem as cited in the question
body: for any finite alternating two-player game of perfect information without
draws (modeled by a finite state type `S`, turn function `turn : S → Bool`,
finite legal-move sets `step : S → Finset S`, a well-foundedness condition
`wf : WellFounded (fun s' s => s' ∈ step s)` ruling out infinite play, and a
winner function `winner : S → Bool` on terminal states `step s = ∅`), and any
starting state `s : S`, strictly one of the two players (`true` for Black,
`false` for White) has a deterministic winning strategy from `s`.

Not stated here: which player actually has a winning strategy in Go for any
specific board size, komi, or scoring/superko rules.
-/

namespace OMA.S_mse_229733

/-- A finite alternating two-player game of perfect information without draws. -/
structure FiniteGame (S : Type) where
  turn : S → Bool
  step : S → Finset S
  winner : S → Bool
  finite : Finite S
  wf : WellFounded (fun s' s => s' ∈ step s)

/-- `Wins G p σ s` holds when player `p` wins every terminal outcome reachable
from `s` by playing `σ s` on `p`'s turns and allowing any legal move on the
opponent's turns. -/
inductive Wins {S : Type} (G : FiniteGame S) (p : Bool) (σ : S → S) : S → Prop where
  | term {s : S} (ht : G.step s = ∅) (hw : G.winner s = p) : Wins G p σ s
  | myTurn {s : S} (hne : (G.step s).Nonempty) (ht : G.turn s = p)
      (hmem : σ s ∈ G.step s) (hnext : Wins G p σ (σ s)) : Wins G p σ s
  | oppTurn {s : S} (hne : (G.step s).Nonempty) (ht : G.turn s ≠ p)
      (hnext : ∀ s' ∈ G.step s, Wins G p σ s') : Wins G p σ s

/-- Player `p` has a deterministic winning strategy starting from state `s`. -/
def HasWinningStrategy {S : Type} (G : FiniteGame S) (p : Bool) (s : S) : Prop :=
  ∃ σ : S → S, Wins G p σ s

theorem main :
    ∀ (S : Type) (G : FiniteGame S) (s : S),
      (HasWinningStrategy G true s ∧ ¬ HasWinningStrategy G false s) ∨
      (HasWinningStrategy G false s ∧ ¬ HasWinningStrategy G true s) := by
  sorry

end OMA.S_mse_229733
