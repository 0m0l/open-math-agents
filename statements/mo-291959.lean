import Mathlib

/-!
# Solve Huber's M-Estimation using quadratic programming

Source: https://mathoverflow.net/questions/291959
Credit: @bufoproover

Let `m` and `n` be arbitrary natural numbers. Let `A` be a real `m` by `n`
matrix and `b` a real vector of length `m`. Row and column indices are
zero-based, in `Fin m` and `Fin n`, respectively. Assume `γ > 0` and `α ≥ 0`.

The Huber M-estimation problem is to minimize
`Σᵢ ρ(bᵢ - (Ax)ᵢ) + α Σⱼ |xⱼ|` over all real vectors `x` of length `n`,
where `ρ(t) = t² / (2γ)` if `|t| < γ` and `ρ(t) = |t| - γ/2` if
`|t| ≥ γ`. Each sum runs over all indices of the indicated vector.

Write `r = b - Ax`. The quadratic program minimizes
`Σᵢ (pᵢ² / (2γ) + qᵢ) + α Σⱼ uⱼ` over `x`, real residual slacks `p, q`
of length `m`, and a real absolute-value slack `u` of length `n`, subject to
`-p - q ≤ r ≤ p + q`, `0 ≤ p ≤ γ`, `q ≥ 0`, and `-u ≤ x ≤ u`, all
coordinatewise. The objective is normalized by omitting the constant
`-mγ/2` in the source's quadratic objective.

Exactness means that for each fixed `x`, the slacks
`pᵢ = min(|rᵢ|, γ)`, `qᵢ = max(|rᵢ| - γ, 0)`, and `uⱼ = |xⱼ|` are
feasible and attain the original objective value, and every feasible choice
of slacks for that same `x` gives at least that value.
-/

namespace OMA.S_mo_291959

noncomputable def huberLoss (γ t : ℝ) : ℝ :=
  if |t| < γ then t ^ 2 / (2 * γ) else |t| - γ / 2

noncomputable def huberObjective {m n : ℕ} (γ α : ℝ)
    (r : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.sum Finset.univ (fun i => huberLoss γ (r i)) +
    α * Finset.sum Finset.univ (fun j => |x j|)

def slackFeasible {m n : ℕ} (γ : ℝ)
    (r : Fin m → ℝ) (x : Fin n → ℝ)
    (p q : Fin m → ℝ) (u : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i ∧ p i ≤ γ ∧ 0 ≤ q i ∧
    -(p i) - q i ≤ r i ∧ r i ≤ p i + q i) ∧
  (∀ j, -(u j) ≤ x j ∧ x j ≤ u j)

noncomputable def quadraticObjective {m n : ℕ} (γ α : ℝ)
    (p q : Fin m → ℝ) (u : Fin n → ℝ) : ℝ :=
  Finset.sum Finset.univ (fun i => (p i) ^ 2 / (2 * γ) + q i) +
    α * Finset.sum Finset.univ u

theorem main :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
      (γ α : ℝ), 0 < γ → 0 ≤ α → ∀ x : Fin n → ℝ,
      let r : Fin m → ℝ := fun i => b i - (Matrix.mulVec A x) i
      let p₀ : Fin m → ℝ := fun i => min (|r i|) γ
      let q₀ : Fin m → ℝ := fun i => max (|r i| - γ) 0
      let u₀ : Fin n → ℝ := fun j => |x j|
      slackFeasible γ r x p₀ q₀ u₀ ∧
        quadraticObjective γ α p₀ q₀ u₀ = huberObjective γ α r x ∧
        (∀ (p q : Fin m → ℝ) (u : Fin n → ℝ),
          slackFeasible γ r x p q u →
            huberObjective γ α r x ≤ quadraticObjective γ α p q u) := by
  sorry

end OMA.S_mo_291959
