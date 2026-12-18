import Mathlib

/-!
# Smooth dependency of eigenvalues of parametrized unitary matrices

Source: https://mathoverflow.net/questions/96308

Given a smooth (`C^∞`) one-parameter family `A : ℝ → Matrix (Fin n) (Fin n) ℂ` of
`n × n` unitary matrices (`n ≥ 1`), meaning each matrix entry `t ↦ A t i j` is smooth on
`ℝ`, the question asks whether the eigenvalues of `A(t)` (counted with algebraic
multiplicity via the characteristic polynomial) can always be labeled as
`exp (I * θ₁(t)), ..., exp (I * θₙ(t))` so that these eigenvalue functions are smooth in
`t`, either globally on `ℝ` or at least locally around every `t₀ ∈ ℝ`.
-/

namespace OMA.S_mo_96308

open scoped BigOperators ContDiff

/-- A smooth family of `n × n` unitary matrices admits a global smooth eigenvalue
parameterization `exp (I * θ k t)` on `ℝ`. -/
def HasGlobalSmoothEigenvalues {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ θ : Fin n → ℝ → ℝ,
    (∀ k : Fin n, ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * (θ k t : ℂ)))) ∧
    (∀ t : ℝ, (A t).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (θ k t : ℂ)))))

/-- A smooth family of `n × n` unitary matrices admits a local smooth eigenvalue
parameterization `exp (I * θ k t)` in a neighborhood of every `t₀ ∈ ℝ`. -/
def HasLocalSmoothEigenvalues {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ t₀ : ℝ, ∃ U ∈ nhds t₀, ∃ θ : Fin n → ℝ → ℝ,
    (∀ k : Fin n, ContDiffOn ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * (θ k t : ℂ))) U) ∧
    (∀ t ∈ U, (A t).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (θ k t : ℂ)))))

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (A : ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ t : ℝ, A t ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      (∀ i j : Fin n, ContDiff ℝ ∞ (fun t : ℝ => A t i j)) →
      HasGlobalSmoothEigenvalues A ∨ HasLocalSmoothEigenvalues A := by
  sorry

end OMA.S_mo_96308
