import Mathlib

/-!
# Synchronization frequency of the Kuramoto model with constant-row coupling

Source: https://mathoverflow.net/questions/69752
Credit: @dr-jun

What is stated: for the coupled Kuramoto oscillator system
`dθ_i/dt = c_i * (ω₀ + K₀ * ∑_j sin(θ_j - θ_i))`, where each oscillator has rate factor `c_i`,
base frequency `ω₀`, and coupling strength `K₀`:
1. Any frequency-synchronized solution with `c_i ≠ 0` and common limiting frequency `Ω` satisfies
   the exact reciprocal-rate balance `Ω * ∑_i c_i⁻¹ = n * ω₀`. In particular, for positive rates
   `c_i > 0` and `ω₀ > 0`, `Ω` is the harmonic mean of `c_i * ω₀`, which is at most the arithmetic
   mean and strictly smaller whenever the rates are not all equal.
2. For two oscillators with positive rates `c₁, c₂ > 0`, a constant-frequency phase-locked
   solution exists if and only if `|ω₀ * (c₂ - c₁)| ≤ |K₀| * (c₁ + c₂)`, and its frequency is
   uniquely the harmonic mean `2 * c₁ * c₂ * ω₀ / (c₁ + c₂)`.

How it is settled: proved in `proofs/mo-69752.lean`.
-/

namespace OMA.S_mo_69752

open Filter Topology

/-- A differentiable trajectory solving the constant-row Kuramoto system. -/
def IsKuramotoSol {n : ℕ} (c : Fin n → ℝ) (ω₀ K₀ : ℝ) (θ : Fin n → ℝ → ℝ) : Prop :=
  ∀ i t, HasDerivAt (θ i) (c i * (ω₀ + K₀ * ∑ j, Real.sin (θ j t - θ i t))) t

/-- Exact reciprocal-rate balance, AM-HM comparison against the arithmetic mean, and sharp
two-oscillator phase-locking threshold for the constant-row Kuramoto model. -/
theorem main :
    (∀ (n : ℕ) (c : Fin n → ℝ) (ω₀ K₀ Ω : ℝ) (θ : Fin n → ℝ → ℝ),
      (∀ i, c i ≠ 0) →
      IsKuramotoSol c ω₀ K₀ θ →
      (∀ i, Tendsto (deriv (θ i)) atTop (𝓝 Ω)) →
      Ω * (∑ i, (c i)⁻¹) = (n : ℝ) * ω₀ ∧
        (0 < ω₀ → (∀ i, 0 < c i) →
          (n : ℝ) * Ω ≤ ∑ i, c i * ω₀ ∧
            ((∃ i j, c i ≠ c j) → (n : ℝ) * Ω < ∑ i, c i * ω₀))) ∧
    (∀ c₁ c₂ ω₀ K₀ : ℝ, 0 < c₁ → 0 < c₂ →
      ((∃ (θ : Fin 2 → ℝ → ℝ) (Ω : ℝ),
        IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ ∧ ∀ i t, HasDerivAt (θ i) Ω t) ↔
        |ω₀ * (c₂ - c₁)| ≤ |K₀| * (c₁ + c₂)) ∧
      (∀ (θ : Fin 2 → ℝ → ℝ) (Ω : ℝ),
        IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ → (∀ i t, HasDerivAt (θ i) Ω t) →
        Ω = 2 * c₁ * c₂ * ω₀ / (c₁ + c₂))) := by
  sorry

end OMA.S_mo_69752
