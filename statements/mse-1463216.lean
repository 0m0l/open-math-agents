import Mathlib.Analysis.Real.Sqrt

/-!
# Asymptotic value of the red-black card drawing game

Source: https://math.stackexchange.com/questions/1463216/asymptotic-value-of-card-drawing-game

A deck contains `r₀` red cards and `b₀` black cards, shuffled uniformly at random.
Cards are turned over one by one: each red card pays `+1` and each black card
costs `-1` (debt is allowed), and the player may stop at any time.
Let `fDelta Δ r b` be the value of the game from state `(r, b)` remaining cards
when the initial excess was `Δ = r₀ - b₀`, satisfying the optimal stopping recurrence
`fDelta Δ r b = max (b - r + Δ) ((r / (r + b)) * fDelta Δ (r - 1) b + (b / (r + b)) * fDelta Δ r (b - 1))`
with boundary value `fDelta Δ 0 0 = Δ`. The initial value of the game is
`gameValue r₀ b₀ = fDelta (r₀ - b₀) r₀ b₀`.

We formalize the asymptotic growth order asked in MSE 1463216: for every fixed
`Δ ∈ ℤ`, `gameValue (n + Δ) n = Θ(√n)` as `n → ∞` (in particular, `gameValue n n = Θ(√n)`).
-/

namespace OMA.S_mse_1463216

/-- Optimal value of the card drawing game from `(r, b)` remaining cards given initial
imbalance `Δ = r₀ - b₀`. -/
noncomputable def fDelta (Δ : ℤ) : ℕ → ℕ → ℝ
  | 0, 0 => (Δ : ℝ)
  | 0, b + 1 => max ((b + 1 : ℝ) + (Δ : ℝ)) (fDelta Δ 0 b)
  | r + 1, 0 => max (-(r + 1 : ℝ) + (Δ : ℝ)) (fDelta Δ r 0)
  | r + 1, b + 1 =>
    max ((b + 1 : ℝ) - (r + 1 : ℝ) + (Δ : ℝ))
      (((r + 1 : ℝ) / ((r + 1 : ℝ) + (b + 1 : ℝ))) * fDelta Δ r (b + 1) +
       ((b + 1 : ℝ) / ((r + 1 : ℝ) + (b + 1 : ℝ))) * fDelta Δ (r + 1) b)

/-- Initial value `f(r₀, b₀)` of the card drawing game starting with `r₀` red and `b₀` black cards. -/
noncomputable def gameValue (r₀ b₀ : ℕ) : ℝ :=
  fDelta ((r₀ : ℤ) - (b₀ : ℤ)) r₀ b₀

/-- For every fixed `Δ : ℤ`, the game value `f(n + Δ, n)` grows as `Θ(√n)` as `n → ∞`. -/
theorem main :
    ∀ Δ : ℤ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → 0 ≤ (n : ℤ) + Δ →
        c₁ * Real.sqrt n ≤ gameValue ((n : ℤ) + Δ).toNat n ∧
        gameValue ((n : ℤ) + Δ).toNat n ≤ c₂ * Real.sqrt n := by
  sorry

end OMA.S_mse_1463216
