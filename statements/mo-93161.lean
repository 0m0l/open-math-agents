import Mathlib

/-!
# Stochastic control / geometric mean

Source: https://mathoverflow.net/questions/93161 (asked 4 April 2012)
Credit: @ricnov

The question. Given two symmetric positive definite matrices `Ω` and `U`, choose a matrix `K` to
minimize the expectation of `xᵀ Ω x + xᵀ Kᵀ U K x` when `x` follows the invariant distribution of
the Ornstein-Uhlenbeck process `dx_t = -K x_t dt + Σ dW_t`. The asker states that the solution is
`K* = U⁻¹ (U ♯ Ω)`, where `U ♯ Ω` is the geometric mean of `U` and `Ω`, says that they obtained it
in a convoluted way (through the variance of the invariant distribution, which satisfies an
algebraic matrix equation), and asks for a more elegant proof. This file states that result.

Prior work. The result itself is not new: the asker reports a derivation, and it also follows from
the standard theory of the algebraic Riccati equation (here `X U⁻¹ X = Ω`, whose positive definite
solution is `U ♯ Ω`). What is new is only the machine-checked statement and proof.

Conventions.
* Matrices are real and indexed by `Fin n`. The Brownian motion `W` is `m`-dimensional and the
  diffusion matrix `Σ` (called `Sg` here, since `Σ` is reserved syntax in Lean) is an `n × m`
  matrix; no condition is put on it.
* `U ♯ Ω` is the usual geometric mean `U^(1/2) (U^(-1/2) Ω U^(-1/2))^(1/2) U^(1/2)` of positive
  definite matrices, with Mathlib's matrix square root `CFC.sqrt`.
* Invariant laws are described by their second-moment matrix `P = E[x xᵀ]`. For a law with finite
  second moments that is invariant for `dx = -K x dt + Σ dW`, Itô's formula gives
  `K P + P Kᵀ = Σ Σᵀ`, and `P` is positive semidefinite; conversely, for every positive semidefinite
  `P` with `K P + P Kᵀ = Σ Σᵀ`, the centered Gaussian law with covariance `P` is invariant. The
  expected cost under such a law is `E[xᵀ Ω x + xᵀ Kᵀ U K x] = trace((Ω + Kᵀ U K) P)`. An invariant
  law without finite second moments has infinite expected cost, since `Ω` is positive definite.
* The claim that `K*` is the solution is stated in three parts: the process with `K*` has an
  invariant law; under any of its invariant laws the expected cost is at most the expected cost of
  any `K` under any invariant law of that `K`; and when `Σ Σᵀ` is positive definite (non-degenerate
  noise), `K*` is the only matrix that attains this minimum. Without non-degenerate noise the
  minimizer need not be unique (for `Σ = 0`, every `K` attains the minimum `0` under the invariant
  law concentrated at `0`).
-/

namespace OMA.S_mo_93161

open Matrix
open scoped MatrixOrder

/-- The geometric mean `A ♯ B = A^(1/2) (A^(-1/2) B A^(-1/2))^(1/2) A^(1/2)`. -/
noncomputable def geomMean {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt A * CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A

/-- The claimed optimal feedback `K* = U⁻¹ (U ♯ Ω)`. -/
noncomputable def Kstar {n : ℕ} (U Ω : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U⁻¹ * geomMean U Ω

/-- `P` is the second-moment matrix of an invariant law of `dx = -K x dt + Sg dW`. -/
def IsInvariantMoment {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (Sg : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosSemidef ∧ K * P + P * Kᵀ = Sg * Sgᵀ

/-- The expected cost `E[xᵀ Ω x + xᵀ Kᵀ U K x]` when `E[x xᵀ] = P`. -/
noncomputable def cost {n : ℕ} (Ω U K P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((Ω + Kᵀ * U * K) * P).trace

theorem main : ∀ (n m : ℕ) (Ω U : Matrix (Fin n) (Fin n) ℝ) (Sg : Matrix (Fin n) (Fin m) ℝ),
    Ω.PosDef → U.PosDef →
    (∃ P₀, IsInvariantMoment (Kstar U Ω) Sg P₀) ∧
    (∀ P₀, IsInvariantMoment (Kstar U Ω) Sg P₀ → ∀ K P, IsInvariantMoment K Sg P →
      cost Ω U (Kstar U Ω) P₀ ≤ cost Ω U K P) ∧
    ((Sg * Sgᵀ).PosDef → ∀ P₀, IsInvariantMoment (Kstar U Ω) Sg P₀ → ∀ K P,
      IsInvariantMoment K Sg P → cost Ω U K P = cost Ω U (Kstar U Ω) P₀ → K = Kstar U Ω) := by
  sorry

end OMA.S_mo_93161
