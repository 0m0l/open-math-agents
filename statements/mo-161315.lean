import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Problem: mo-161315 — Is it true that a nondegenerate minimizing periodic orbit of a
mechanical Hamiltonian system is hyperbolic?
Source: https://mathoverflow.net/questions/161315
LeftToSolve: https://lefttosolve.com/p/mo-161315

Consider a mechanical Hamiltonian system on `T^* 𝕋^n` of the form
  `H(p, q) = ‖p‖² / 2 + V(q)`,
with Lagrangian `L(q, q') = ‖q'‖² / 2 - V(q)` and equations of motion `q'' = -∇V(q)`.
Suppose `γ` is a `T`-periodic orbit on `𝕋^n = ℝ^n / (2πℤ)^n` that locally minimizes the
Lagrangian action `∫_0^T L(q, q') dt` and whose second variation is nondegenerate (strictly
positive definite on nonzero `T`-periodic variations orthogonal to the time-shift `γ'`).
The question asks whether `γ` must necessarily be hyperbolic (i.e., have no nontrivial
unit-modulus transverse Floquet multipliers).
-/

namespace OMA.S_mo_161315

/-- Lattice translation vector `(2π k_0, ..., 2π k_{n-1}) ∈ ℝ^n` for `k : Fin n → ℤ`. -/
noncomputable def latticeVec {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (2 * Real.pi) * (k i : ℝ))

/-- A potential `V : ℝ^n → ℝ` descends to the torus `𝕋^n = ℝ^n / (2πℤ)^n`. -/
def IsTorusPeriodic {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (q : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ), V (q + latticeVec k) = V q

/-- Mechanical Lagrangian action `∫_0^T (‖q'(t)‖² / 2 - V(q(t))) dt`. -/
noncomputable def action {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖deriv q t‖ ^ 2 - V (q t))

/-- Second variation of the Lagrangian action at `γ` in direction `ξ`:
`∫_0^T (‖ξ'(t)‖² - ⟨∇²V(γ(t)) ξ(t), ξ(t)⟩) dt`. -/
noncomputable def secondVariation {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ)
    (γ ξ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (‖deriv ξ t‖ ^ 2 - inner ℝ (fderiv ℝ (gradient V) (γ t) (ξ t)) (ξ t))

/-- `γ` is a non-constant `T`-periodic orbit on `𝕋^n` of the mechanical Hamiltonian system
`H(p, q) = ‖p‖² / 2 + V(q)` (equivalently `γ''(t) = -∇V(γ(t))`) with winding vector `k`. -/
def IsMechanicalPeriodicOrbit {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℝ) (k : Fin n → ℤ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < T ∧
  ContDiff ℝ (⊤ : ℕ∞) γ ∧
  (∀ t, γ (t + T) = γ t + latticeVec k) ∧
  (∀ t, deriv γ t ≠ 0) ∧
  (∀ t, deriv (deriv γ) t = -gradient V (γ t))

/-- `γ` locally minimizes the Lagrangian action `∫_0^T L(q, q') dt` among `C¹` loops on `𝕋^n`
in the same free homotopy class `k`. -/
def IsLocalActionMinimizer {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℝ) (k : Fin n → ℤ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ q : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 q →
      (∀ t, q (t + T) = q t + latticeVec k) →
      (∀ t, ‖q t - γ t‖ < δ) →
      action V T γ ≤ action V T q

/-- Nondegeneracy of the second variation at `γ`: strictly positive definite on all nonzero
`C¹` `T`-periodic variations orthogonal to the time-shift direction `γ'`. In particular, its
restriction to any finite-dimensional transverse subspace is nondegenerate. -/
def IsNondegenerateSecondVariation {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
    ContDiff ℝ 1 ξ →
    (∀ t, ξ (t + T) = ξ t) →
    (∫ t in (0 : ℝ)..T, inner ℝ (ξ t) (deriv γ t)) = 0 →
    (∃ t, ξ t ≠ 0) →
    0 < secondVariation V T γ ξ

/-- Hyperbolicity of a periodic orbit `γ`: the linearized Euler–Lagrange equation
`ξ'' + ∇²V(γ(t)) ξ = 0` admits no nontrivial unit-modulus Floquet mode
`ζ(t + T) = e^{iθ} ζ(t)` (written in real form `ζ = ξ₁ + i ξ₂`) outside the
trivial tangential direction `ℝ · γ'`. -/
def IsHyperbolicPeriodicOrbit {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (θ : ℝ) (ξ₁ ξ₂ : ℝ → EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ 2 ξ₁ →
    ContDiff ℝ 2 ξ₂ →
    (∀ t, deriv (deriv ξ₁) t = -fderiv ℝ (gradient V) (γ t) (ξ₁ t)) →
    (∀ t, deriv (deriv ξ₂) t = -fderiv ℝ (gradient V) (γ t) (ξ₂ t)) →
    (∀ t, ξ₁ (t + T) = Real.cos θ • ξ₁ t - Real.sin θ • ξ₂ t) →
    (∀ t, ξ₂ (t + T) = Real.sin θ • ξ₁ t + Real.cos θ • ξ₂ t) →
    ∃ c₁ c₂ : ℝ, ∀ t, ξ₁ t = c₁ • deriv γ t ∧ ξ₂ t = c₂ • deriv γ t

/--
Does every nondegenerate locally action-minimizing periodic orbit of a mechanical Hamiltonian
system `H(p, q) = ‖p‖² / 2 + V(q)` on `T^* 𝕋^n` have to be hyperbolic?
-/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (V : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) V →
      IsTorusPeriodic V →
      ∀ (T : ℝ) (k : Fin n → ℤ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
        IsMechanicalPeriodicOrbit V T k γ →
        IsLocalActionMinimizer V T k γ →
        IsNondegenerateSecondVariation V T γ →
        IsHyperbolicPeriodicOrbit V T γ := by
  sorry

end OMA.S_mo_161315
