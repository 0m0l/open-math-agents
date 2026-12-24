import Mathlib

/-!
# Positional Nash equilibria in multiplayer reachability games

Source: https://arxiv.org/abs/2607.07151
Credit: @nlhoahiep

Question, as the problem states it: "A finite turn-based game: each vertex of a finite directed graph
(every vertex has a successor) belongs to one of several players; each player has a target set and
wins if the play from a fixed start vertex visits it at least once. A positional profile chooses
one successor at each vertex. It is a Nash equilibrium if no player who loses can win by deviating
alone with any (history-dependent) strategy. Does every such game have a positional Nash
equilibrium? Targets need not be absorbing."

Conventions:
* Vertices are `Fin m`, players `Fin k`, edges a relation `E` in which every vertex has a
  successor; `owner v` is the player choosing at `v`, `target i` the target set of player `i`.
* A positional profile is `σ : Fin m → Fin m` with `E v (σ v)` for all `v`; its play from `v₀` is
  `v₀, σ v₀, σ (σ v₀), …`.
* When player `i` deviates alone with a history-dependent strategy, the resulting play is a play
  from `v₀` along edges of `E` that follows `σ` at every vertex not owned by `i`; conversely each
  such play is produced by some strategy of `i` (choose the next vertex of that play). So `i` can
  win by deviating exactly when some such play visits `target i`.

`main` states the positive answer. Its negation (a game without a positional Nash equilibrium) is
the negative answer.
-/

namespace OMA.S_positional_nash_reachability_games

/-- A finite multiplayer reachability game. -/
structure Game (m k : ℕ) where
  E : Fin m → Fin m → Prop
  hasSucc : ∀ v, ∃ w, E v w
  owner : Fin m → Fin k
  target : Fin k → Set (Fin m)
  start : Fin m

/-- The play of the positional profile `σ` from the start vertex. -/
def play {m k : ℕ} (G : Game m k) (σ : Fin m → Fin m) (t : ℕ) : Fin m := σ^[t] G.start

/-- Player `i` wins the play `ρ`. -/
def Wins {m k : ℕ} (G : Game m k) (i : Fin k) (ρ : ℕ → Fin m) : Prop := ∃ t, ρ t ∈ G.target i

/-- `ρ` is a play from the start that follows `σ` at every vertex not owned by `i`. -/
def IsDeviation {m k : ℕ} (G : Game m k) (σ : Fin m → Fin m) (i : Fin k) (ρ : ℕ → Fin m) : Prop :=
  ρ 0 = G.start ∧ ∀ t, G.E (ρ t) (ρ (t + 1)) ∧ (G.owner (ρ t) ≠ i → ρ (t + 1) = σ (ρ t))

/-- `σ` is a positional Nash equilibrium. -/
def IsPositionalNash {m k : ℕ} (G : Game m k) (σ : Fin m → Fin m) : Prop :=
  (∀ v, G.E v (σ v)) ∧
    ∀ i, ¬ Wins G i (play G σ) → ∀ ρ, IsDeviation G σ i ρ → ¬ Wins G i ρ

/-- Every finite multiplayer reachability game has a positional Nash equilibrium. -/
theorem main : ∀ (m k : ℕ) (G : Game m k), ∃ σ, IsPositionalNash G σ := by
  sorry

end OMA.S_positional_nash_reachability_games
