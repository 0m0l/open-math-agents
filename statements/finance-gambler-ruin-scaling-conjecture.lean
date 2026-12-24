import Mathlib

/-!
# Diaconis-Ethier scaling conjecture for the three-player gambler's ruin

Source: https://arxiv.org/abs/2011.07610
Credit: @SkylerIreland

Three players start with `A, B, C ≥ 1` chips. In each round an ordered pair `(i, j)` of distinct
players who still have chips is chosen uniformly at random, and one chip passes from player `i` to
player `j`. A player with `0` chips is eliminated and plays no further. The game ends when one
player holds all `N = A + B + C` chips. For a permutation `σ` of `{1, 2, 3}` let `P_{A,B,C}(σ)` be
the probability that player `σ(1)` is eliminated first, player `σ(2)` second, and player `σ(3)`
wins. Prove or disprove: for all integers `A, B, C ≥ 1`, all `n ≥ 2` and all `σ`,
`|P_{nA,nB,nC}(σ) - P_{A,B,C}(σ)| < 0.0004`.

Players are `0, 1, 2` and `σ` is a permutation of `Fin 3`. While three players have chips a round
picks one of the six ordered pairs, each with probability `1/6`; with two players left it picks
one of the two, each with probability `1/2`. The probability of an outcome is the limit (the
supremum) of the probability that it has happened within `T` rounds.
-/

namespace OMA.S_finance_gambler_ruin_scaling_conjecture

/-- Two players with `y` and `z` chips: the probability that the second has won within `T`
rounds. -/
noncomputable def win2 : ℕ → ℕ → ℕ → ℝ
  | 0, y, _ => if y = 0 then 1 else 0
  | T + 1, y, z =>
    if y = 0 then 1 else if z = 0 then 0 else
      (win2 T (y - 1) (z + 1) + win2 T (y + 1) (z - 1)) / 2

/-- From the chip counts `x`, the probability that within `T` rounds player `σ 0` is eliminated
first and player `σ 2` then wins. -/
noncomputable def order3 (σ : Equiv.Perm (Fin 3)) : ℕ → (Fin 3 → ℕ) → ℝ
  | 0, _ => 0
  | T + 1, x =>
    if x (σ 0) = 0 then win2 T (x (σ 1)) (x (σ 2))
    else if x (σ 1) = 0 ∨ x (σ 2) = 0 then 0
    else ∑ i : Fin 3, ∑ j : Fin 3, if i = j then 0 else
      order3 σ T (fun l => if l = i then x l - 1 else if l = j then x l + 1 else x l) / 6

/-- `P_{A,B,C}(σ)`. -/
noncomputable def P (A B C : ℕ) (σ : Equiv.Perm (Fin 3)) : ℝ :=
  ⨆ T, order3 σ T ![A, B, C]

theorem main : ∀ A B C : ℕ, 1 ≤ A → 1 ≤ B → 1 ≤ C → ∀ n : ℕ, 2 ≤ n →
    ∀ σ : Equiv.Perm (Fin 3), |P (n * A) (n * B) (n * C) σ - P A B C σ| < 0.0004 := by
  sorry

end OMA.S_finance_gambler_ruin_scaling_conjecture
