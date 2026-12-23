import Mathlib

/-!
# Optimal positional strategies in finite win-draw-loss stochastic games
Source: https://mathoverflow.net/questions/194732

A finite state set `S`; every state `s` has an owner (`owner s = true` means player 1, `false` player 2)
and finitely many (`k s > 0`) available actions. Action `a` at `s` is a probability distribution:
`win s a` is the probability that the game ends with the owner of `s` scoring +1,
`lose s a` the probability that it ends with the owner scoring -1, and `trans s a t` the probability of moving
to the state `t`. An infinite play scores 0 for both players.

A (behavioural, history dependent, randomised) strategy profile `τ` gives, for every history `h` and current
state `s`, the probabilities `τ h s a` of the actions `a` of the player owning `s`.
`payoff ... lam τ n h s` is the expected score of player 1 for the game truncated after `n` moves
(discount factor `lam`; `lam = 1` is the real game), started at state `s` after the history `h`.
The expected payoff of the real game is the limit of these truncated payoffs; the statement below says that
player 1 can guarantee `v - ε` and player 2 can hold player 1 to `v + ε` in all large truncations, for every
`ε > 0`, against all strategies of the opponent, by deterministic memoryless strategies `σ` and `ρ`.
So both players have optimal deterministic and memoryless strategies, and `v` is the value of the game.
-/

namespace OMA.S_mo_194732

/-- Score of player 1 when the game stops right after the action `a` taken at `s`. -/
noncomputable def reward {S : Type} {k : S → ℕ} (owner : S → Bool)
    (win lose : (s : S) → Fin (k s) → ℝ) (s : S) (a : Fin (k s)) : ℝ :=
  (if owner s then 1 else -1) * (win s a - lose s a)

/-- Expected score of player 1 in the game truncated after `n` moves, from state `s` after history `h`. -/
noncomputable def payoff {S : Type} [Fintype S] {k : S → ℕ} (owner : S → Bool)
    (win lose : (s : S) → Fin (k s) → ℝ) (trans : (s : S) → Fin (k s) → S → ℝ)
    (τ : List S → (s : S) → Fin (k s) → ℝ) (lam : ℝ) : ℕ → List S → S → ℝ
  | 0, _, _ => 0
  | n + 1, h, s => ∑ a : Fin (k s), τ h s a *
      (reward owner win lose s a + lam * ∑ t : S, trans s a t * payoff owner win lose trans τ lam n (h ++ [s]) t)

/-- `τ` is a randomised behavioural strategy profile. -/
def IsStrategy {S : Type} {k : S → ℕ} (τ : List S → (s : S) → Fin (k s) → ℝ) : Prop :=
  ∀ (h : List S) (s : S), (∀ a, 0 ≤ τ h s a) ∧ ∑ a, τ h s a = 1

theorem main : ∀ (S : Type) [Fintype S] (k : S → ℕ), (∀ s, 0 < k s) →
    ∀ (owner : S → Bool) (win lose : (s : S) → Fin (k s) → ℝ) (trans : (s : S) → Fin (k s) → S → ℝ),
    (∀ s a, 0 ≤ win s a ∧ 0 ≤ lose s a ∧ ∀ t, 0 ≤ trans s a t) →
    (∀ s a, win s a + lose s a + ∑ t, trans s a t = 1) →
    ∀ s0 : S, ∃ (v : ℝ) (σ ρ : (s : S) → Fin (k s)),
      (∀ τ : List S → (s : S) → Fin (k s) → ℝ, IsStrategy τ →
        (∀ h s, owner s = true → τ h s = fun a => if a = σ s then 1 else 0) →
        ∀ ε > 0, ∀ᶠ n in Filter.atTop, v - ε ≤ payoff owner win lose trans τ 1 n [] s0) ∧
      (∀ τ : List S → (s : S) → Fin (k s) → ℝ, IsStrategy τ →
        (∀ h s, owner s = false → τ h s = fun a => if a = ρ s then 1 else 0) →
        ∀ ε > 0, ∀ᶠ n in Filter.atTop, payoff owner win lose trans τ 1 n [] s0 ≤ v + ε) := by
  sorry

end OMA.S_mo_194732
