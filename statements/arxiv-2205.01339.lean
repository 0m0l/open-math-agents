import Mathlib

/-!
# Negative curvature upper bound for averaged conformal metrics

Source: https://arxiv.org/abs/2205.01339 (Long geodesics in the space of Kähler metrics, Section 4, Proposition before the bibliography)
Credit: @yhay81

Claim: Let `(g_ω)` be a family of positive conformal metrics on a domain in `ℂ` with Gaussian
curvature bounded above by `-a` (`a > 0`), i.e., `Δ log g_ω ≥ a g_ω` where `Δ = ∂² / (∂τ ∂τ̄)`.
If `ν` is a positive finite measure of total mass `C = ν(univ) > 0` and `g := ∫ g_ω dν(ω)`
(allowing differentiation under the integral sign via dominated derivative bounds), then
`Δ log g ≥ (a / C) g`, i.e., the curvature of `g` is bounded above by `-a / C`.

Conventions:
- A domain in `ℂ` is parametrized by real coordinates `(x, y) : ℝ × ℝ` (`τ = x + i y`).
- The complex Laplacian is `lap f x y = (∂_x² f(x, y) + ∂_y² f(x, y)) / 4`, corresponding to
  `∂² / (∂τ ∂τ̄)`.
- `DiffUnderInt ν h t₀` packages standard dominated-convergence hypotheses ensuring
  `t ↦ ∫ ω, h ω t ∂ν` is differentiable at `t₀` with derivative `∫ ω, deriv (h ω) t₀ ∂ν`.
- The pointwise curvature assumption is stated at `(x₀, y₀)` with `g_ω > 0` and `C²` regularity in
  each coordinate `x` and `y` separately at `(x₀, y₀)`, together with integrability of `g_ω`,
  `g_ω²`, `∂_x g_ω`, `∂_y g_ω`, `(∂_x g_ω)² / g_ω`, `(∂_y g_ω)² / g_ω`, and `Δ g_ω`.

Not stated here: the singular metric extension (the paper notes "possibly singular"), and the
applications to geodesics in the space of Kähler metrics (Theorem 4.2).
-/

namespace OMA.S_arxiv_2205_01339

open MeasureTheory

/-- First partial derivative in `x`. -/
noncomputable def px (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t => f t y) x

/-- First partial derivative in `y`. -/
noncomputable def py (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t => f x t) y

/-- Second partial derivative in `x`. -/
noncomputable def pxx (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t => px f t y) x

/-- Second partial derivative in `y`. -/
noncomputable def pyy (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t => py f x t) y

/-- The complex Laplacian `Δ = ∂² / (∂τ ∂τ̄) = (∂_x² + ∂_y²) / 4`. -/
noncomputable def lap (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (pxx f x y + pyy f x y) / 4

/-- Standard dominated-convergence hypotheses permitting differentiation under the integral sign
of `t ↦ ∫ ω, h ω t ∂ν` at `t₀`. -/
def DiffUnderInt {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (h : α → ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ δ > 0, ∃ B : α → ℝ,
    (∀ᶠ t in nhds t₀, AEStronglyMeasurable (fun ω => h ω t) ν) ∧
    Integrable (fun ω => h ω t₀) ν ∧
    AEStronglyMeasurable (fun ω => deriv (h ω) t₀) ν ∧
    Integrable B ν ∧
    (∀ᵐ ω ∂ν, ∀ t ∈ Metric.ball t₀ δ, ‖deriv (h ω) t‖ ≤ B ω) ∧
    (∀ᵐ ω ∂ν, ∀ t ∈ Metric.ball t₀ δ, HasDerivAt (h ω) (deriv (h ω) t) t)

theorem main :
    ∀ {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
      (g : α → ℝ → ℝ → ℝ) (a x₀ y₀ : ℝ),
      0 < a →
      0 < ν.real Set.univ →
      (∀ ω, 0 < g ω x₀ y₀) →
      (∀ ω, ∀ᶠ t in nhds x₀, DifferentiableAt ℝ (fun s => g ω s y₀) t) →
      (∀ ω, ∀ᶠ t in nhds y₀, DifferentiableAt ℝ (fun s => g ω x₀ s) t) →
      (∀ ω, DifferentiableAt ℝ (fun t => px (g ω) t y₀) x₀) →
      (∀ ω, DifferentiableAt ℝ (fun t => py (g ω) x₀ t) y₀) →
      (∃ δ > 0,
        (∀ t ∈ Metric.ball x₀ δ, DiffUnderInt ν (fun ω s => g ω s y₀) t) ∧
        (∀ t ∈ Metric.ball y₀ δ, DiffUnderInt ν (fun ω s => g ω x₀ s) t)) →
      DiffUnderInt ν (fun ω t => px (g ω) t y₀) x₀ →
      DiffUnderInt ν (fun ω t => py (g ω) x₀ t) y₀ →
      Integrable (fun ω => g ω x₀ y₀) ν →
      Integrable (fun ω => g ω x₀ y₀ ^ 2) ν →
      Integrable (fun ω => px (g ω) x₀ y₀) ν →
      Integrable (fun ω => py (g ω) x₀ y₀) ν →
      Integrable (fun ω => px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀) ν →
      Integrable (fun ω => py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀) ν →
      Integrable (fun ω => pxx (g ω) x₀ y₀) ν →
      Integrable (fun ω => pyy (g ω) x₀ y₀) ν →
      (∀ ω, a * g ω x₀ y₀ ≤ lap (fun x y => Real.log (g ω x y)) x₀ y₀) →
      0 < (∫ ω, g ω x₀ y₀ ∂ν) ∧
      (a / ν.real Set.univ) * (∫ ω, g ω x₀ y₀ ∂ν) ≤
        lap (fun x y => Real.log (∫ ω, g ω x y ∂ν)) x₀ y₀ := by
  sorry

end OMA.S_arxiv_2205_01339
