import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1
import Mathlib

-- Source: decomposition of the Lagarias large-log branch from kimihiro64/Robin1984
-- (Apache-2.0) and PrimeNumberTheoremAnd (Apache-2.0) into Hadamard factorization,
-- finite order of Riemann's xi function, and the Robin (1984) weighted explicit formula.

namespace OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1

open Real MeasureTheory
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ f : ℂ → ℂ,
    (Differentiable ℂ f ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ exp (C * (1 + ‖z‖) ^ (1 + ε))) →
    f 0 ≠ 0 →
    ∃ (ι : Type) (ρ : ι → ℂ),
      (∀ p : ι, ρ p ≠ 0) ∧
      (∀ p : ι, f (ρ p) = 0) ∧
      (∀ a : ℝ, 1 < a → Summable (fun p : ι => ‖ρ p‖⁻¹ ^ a)) ∧
      (∀ s : ℂ, (∀ p : ι, s ≠ ρ p) →
        logDeriv f s = logDeriv f 0 + ∑' p : ι, (1 / (s - ρ p) + 1 / ρ p))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
    ‖(z * (z - 1) * completedRiemannZeta₀ z + 1) / 2‖ ≤ exp (C * (1 + ‖z‖) ^ (1 + ε))

def H3 : Prop :=
  (∀ f : ℂ → ℂ,
    (Differentiable ℂ f ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ exp (C * (1 + ‖z‖) ^ (1 + ε))) →
    f 0 ≠ 0 →
    ∃ (ι : Type) (ρ : ι → ℂ),
      (∀ p : ι, ρ p ≠ 0) ∧
      (∀ p : ι, f (ρ p) = 0) ∧
      (∀ a : ℝ, 1 < a → Summable (fun p : ι => ‖ρ p‖⁻¹ ^ a)) ∧
      (∀ s : ℂ, (∀ p : ι, s ≠ ρ p) →
        logDeriv f s = logDeriv f 0 + ∑' p : ι, (1 / (s - ρ p) + 1 / ρ p))) →
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
    ‖(z * (z - 1) * completedRiemannZeta₀ z + 1) / 2‖ ≤ exp (C * (1 + ‖z‖) ^ (1 + ε))) →
  (∃ M : ℝ,
    IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + log y) / (y ^ 2 * (log y) ^ 2)) (Set.Ioi 2) ∧
    IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / log y + 1 / (log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
    (∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
        log (log x) + M + (Chebyshev.theta x - x) / (x * log x) -
          ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + log y) / (y ^ 2 * (log y) ^ 2)) ∧
    Summable (fun p : ℕ => if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
    (∑' p : ℕ, (if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
      M - eulerMascheroniConstant) →
  RiemannHypothesis → ∀ n : ℕ, 74500 ≤ log (n : ℝ) →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

theorem main : H1 → H2 → H3 → OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1.H3 :=
  fun h1 h2 h3 => h3 h1 h2

end OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1
