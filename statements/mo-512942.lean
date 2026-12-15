import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sharp change of a remote test probability after conditioning on local success

Source: https://mathoverflow.net/questions/512942

For a local filter with success effect between m and M, a remote test of probability q
has joint success probabilities a and p-a in its two outcomes. The model records the
two interval constraints obtained from the success effect. The resulting conditional
bias has sharp bounds, both at a fixed success probability p and with p unconstrained.
-/

namespace OMA.S_mo_512942

/-- The two outcome classes and the bounds on their joint successful probabilities. -/
def Admissible (m M p q a : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ m * q ≤ a ∧ a ≤ M * q ∧
    m * (1 - q) ≤ p - a ∧ p - a ≤ M * (1 - q)

/-- Exact bias envelope when the total success probability is fixed. -/
noncomputable def fixedBias (m M p : ℝ) : ℝ := (M - p) * (p - m) / (p * (M - m))

open Matrix
open scoped ComplexOrder Kronecker

/-- Expectation of a finite-dimensional test in an input matrix. -/
def expectation {n : Type*} [Fintype n] (ρ X : Matrix n n ℂ) : ℝ :=
  (X * ρ).trace.re

/-- Sharp conditional probability bounds with equality in the two-outcome model. -/
theorem main :
    (∀ m M p : ℝ, 0 ≤ m → m < M → 0 < p → m ≤ p → p ≤ M →
      (∀ q a, Admissible m M p q a → |a / p - q| ≤ fixedBias m M p) ∧
      (∃ q a, Admissible m M p q a ∧ |a / p - q| = fixedBias m M p)) ∧
    (∀ l u : ℝ, 0 < l → l < u →
      (∀ p q a, Admissible (l ^ 2) (u ^ 2) p q a →
        |a / p - q| ≤ (u - l) / (u + l)) ∧
      (∃ q a, Admissible (l ^ 2) (u ^ 2) (l * u) q a ∧
        |a / (l * u) - q| = (u - l) / (u + l))) ∧
    (∀ (n k : ℕ) (ρ : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ)
      (E : Matrix (Fin n) (Fin n) ℂ) (T : Matrix (Fin k) (Fin k) ℂ) (m M : ℝ),
      ρ.PosSemidef → ρ.trace.re = 1 → (E - m • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef →
      (M • (1 : Matrix (Fin n) (Fin n) ℂ) - E).PosSemidef →
      T.PosSemidef → ((1 : Matrix (Fin k) (Fin k) ℂ) - T).PosSemidef →
      Admissible m M
        (expectation ρ (E ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)))
        (expectation ρ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ T))
        (expectation ρ (E ⊗ₖ T))) ∧
    (∀ m M q : ℝ, 0 ≤ m → m ≤ M → M ≤ 1 → 0 ≤ q → q ≤ 1 →
      ∃ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (E T : Matrix (Fin 2) (Fin 2) ℂ),
        ρ.PosSemidef ∧ ρ.trace.re = 1 ∧
        E.PosSemidef ∧ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - E).PosSemidef ∧
        (E - m • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
        (M • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E).PosSemidef ∧
        T.PosSemidef ∧ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - T).PosSemidef ∧
        expectation ρ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ T) = q ∧
        expectation ρ (E ⊗ₖ T) = M * q ∧
        expectation ρ (E ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = M * q + m * (1 - q)) := by
  sorry

end OMA.S_mo_512942
