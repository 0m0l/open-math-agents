import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2
import Mathlib

/-!
# Global ConvexSlope–Schoenfeld Bridge for `Lagarias H4` (`74,500` Cutoff + Consecutive-Prime Support)

Splits `RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4` globally across all colossally abundant extremal integers `m > 5040`:
* `H1`: unconditional Consecutive-Prime Support & `5 ≤ ω(m)` Theorem (`0 < e ≤ 1/28` forces
  `(2, 3, 5, 7, 11) ⊆ m.primeFactors` and downward prime closure `p < q, q ∈ m.primeFactors → p ∈ m.primeFactors`).
* `H2`: unconditional High-Altitude Log-Abundancy & Convex Slope Bridge (`74500 ≤ log m`),
  reducing Robin's inequality at `m` directly to 1D upper and lower prime benchmarks at `H = log m`.
* `H3`: finite unconditional colossally abundant box `log m < 74500` (free of `RiemannHypothesis`,
  equipped with `5 ≤ ω(m)` and consecutive-prime support).
* `H4`: pure 1D analytic RH prime benchmarks for `74500 ≤ H` (free of `m`, `σ_1`, and `∀ T`).
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2

open Real Finset
open scoped ArithmeticFunction.sigma

/-- Unconditional consecutive-prime support and `ω(m) ≥ 5` for all extremal integers `m > 5040`. -/
def H1 : Prop :=
  ∀ m : ℕ, 5040 < m →
    (∃ e : ℝ, 0 < e ∧ e ≤ (1 : ℝ) / 28 ∧ ∀ k : ℕ, 0 < k →
      (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    5 ≤ m.primeFactors.card ∧
      ∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors

/-- Unconditional convex slope & log-abundancy bridge for all `m > 5040` with `74500 ≤ log m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 5040 < m → 74500 ≤ Real.log (m : ℝ) →
    ((∑ p ∈ Nat.primesLE ⌊Real.log (m : ℝ)⌋₊,
        (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ))))) +
      1 / (⌊Real.log (m : ℝ)⌋₊ : ℝ) + Real.log (m : ℝ) / (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ))) <
      eulerMascheroniConstant + Real.log (Real.log (Real.log (m : ℝ))) +
        (113 / 50 : ℝ) * ((Real.log (m : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.log (Real.log (m : ℝ)))⁻¹)) →
    ((113 / 50 : ℝ) * ((Real.log (m : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.log (Real.log (m : ℝ)))⁻¹) ≤
      ∑ p ∈ Nat.primesLE ⌊Real.log (m : ℝ) / 2⌋₊,
        min (Real.log (p : ℝ) / (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)))) ((p : ℝ)⁻¹ ^ 2)) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m)

/-- Finite unconditional colossally abundant box `5040 < m` with `log m < 74500`. -/
def H3 : Prop :=
  ∀ m : ℕ, 5040 < m → Real.log (m : ℝ) < 74500 → 5 ≤ m.primeFactors.card →
    (∀ p q : ℕ, p.Prime → q ∈ m.primeFactors → p < q → p ∈ m.primeFactors) →
    (∃ e : ℝ, 0 < e ∧ e ≤ (1 : ℝ) / 28 ∧ ∀ k : ℕ, 0 < k →
      (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * Real.log (Real.log m)

/-- Pure 1D analytic RH benchmarks for `74500 ≤ H` (freed of `m : ℕ`, `σ_1`, and `∀ T : Finset ℕ`). -/
def H4 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H →
    ((∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)) ∧
    ((113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) ≤
      ∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (Real.log (p : ℝ) / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2.H4 := by
  intro h_supp h_bridge h_fin h_rh hRH m hm _hcard4 hextr
  obtain ⟨hcard5, hconsec⟩ := h_supp m hm hextr
  by_cases hH : Real.log (m : ℝ) < 74500
  · exact h_fin m hm hH hcard5 hconsec hextr
  · have hH_ge : 74500 ≤ Real.log (m : ℝ) := le_of_not_gt hH
    obtain ⟨h_up, h_lo⟩ := h_rh hRH (Real.log (m : ℝ)) hH_ge
    exact h_bridge m hm hH_ge h_up h_lo

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2
