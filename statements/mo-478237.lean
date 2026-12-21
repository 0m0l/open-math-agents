import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stability of the first Dirichlet eigenfunction on spherical caps

Source: https://mathoverflow.net/questions/478237/stability-of-first-eigenfunction-of-laplace-beltrami-in-spherical-caps
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The cap xₙ > L |x′| has polar aperture π/2 − arctan L.
By positivity and simplicity, the first Dirichlet eigenfunction is invariant
under the orthogonal group of the first n − 1 coordinates. Its smooth
profile has the form q(cos θ) for a smooth function q, including at the
north pole. Conversely, a positive smooth solution of the radial Dirichlet
eigenvalue equation is a first eigenfunction. The integral weight includes
the full area of the unit sphere of dimension n − 2, so the normalization and
the comparison both use the ordinary surface measure.

The estimate uses the positive normalization and extension by zero to
the whole sphere. It expresses the requested Lipschitz estimate near L = 0.
-/

namespace OMA.S_mo_478237

open MeasureTheory Set
open scoped ContDiff

noncomputable section

def aperture (L : ℝ) : ℝ := Real.pi / 2 - Real.arctan L

def radialWeight (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin θ ^ (n - 2)

def equatorArea (n : ℕ) : ℝ :=
  let a := ((n : ℝ) - 1) / 2
  2 * Real.rpow Real.pi a / Real.Gamma a

def squaredSurfaceNorm (n : ℕ) (α : ℝ) (u : ℝ → ℝ) : ℝ :=
  equatorArea n * ∫ θ in Ioc (0 : ℝ) α, (u θ) ^ 2 * radialWeight n θ

def IsFirstProfile (n : ℕ) (α : ℝ) (q : ℝ → ℝ) : Prop :=
  let u := fun θ => q (Real.cos θ)
  ContDiff ℝ ∞ q ∧ u α = 0 ∧ (∀ θ ∈ Ico (0 : ℝ) α, 0 < u θ) ∧
  squaredSurfaceNorm n α u = 1 ∧
  ∃ eigenvalue : ℝ, 0 < eigenvalue ∧ ∀ θ ∈ Ioo (0 : ℝ) α,
    -deriv (fun t => radialWeight n t * deriv u t) θ = eigenvalue * radialWeight n θ * u θ

def zeroExtend (α : ℝ) (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if θ < α then q (Real.cos θ) else 0

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∃ q : ℝ → ℝ → ℝ,
      (∀ L : ℝ, |L| < δ → IsFirstProfile n (aperture L) (q L)) ∧
      ∀ L₁ L₂ : ℝ, |L₁| < δ → |L₂| < δ →
        Real.sqrt (squaredSurfaceNorm n Real.pi (fun θ =>
          zeroExtend (aperture L₁) (q L₁) θ - zeroExtend (aperture L₂) (q L₂) θ)) ≤
            C * |L₁ - L₂| := by
  sorry

end

end OMA.S_mo_478237
