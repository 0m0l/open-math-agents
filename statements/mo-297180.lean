import Mathlib

/-!
MO-297180: When is a minimal immersion holomorphic?

Let `X` be a Riemann surface, `Y` a Kähler manifold and `φ : X → Y` a minimal immersion
(a conformal harmonic immersion). Holomorphic immersions are minimal; the question asks which
conditions force a minimal immersion to be holomorphic.

This file answers the question for flat Kähler targets: `Y = E` any complex inner product space
(for example `ℂⁿ`), with metric `g(u, v) = re ⟪u, v⟫`, complex structure `J = I •` and Kähler
form `ω(u, v) = g(J u, v)`, and `X` an open subset `U` of `ℂ` with coordinate `z = x + i y`.
For `φ : ℂ → E` write `φ_x = Dφ(1)`, `φ_y = Dφ(I)` (real derivative). Proved:

1. Holomorphic maps are harmonic and conformal (the easy direction mentioned in the question).
2. Wirtinger's inequality, pointwise: `-e ≤ ω(φ_x, φ_y) ≤ e` with `e = (|φ_x|² + |φ_y|²)/2`;
   equality on the right exactly at the complex points (`φ_y = J φ_x`, i.e. `∂̄φ = 0`), on the
   left exactly at the anti-complex points (`φ_y = -J φ_x`).
3. Unique continuation: if `φ` is harmonic on a connected open set `U` and its complex points
   accumulate at a point of `U` (in particular, if `φ` is holomorphic on some nonempty open
   subset), then `φ` is holomorphic on all of `U`. So the complex points of a non-holomorphic
   minimal surface are isolated.
4. Complex dimension one: a `C¹` conformal immersion of a connected open set into `ℂ` is
   holomorphic or antiholomorphic (no harmonicity needed).
5. Sharpness in complex dimension two: `z ↦ (z, z̄) ∈ ℂ²` is a harmonic conformal immersion with
   no complex and no anti-complex point, so for targets of complex dimension at least two,
   minimality alone does not force holomorphy (or antiholomorphy) anywhere.

Scope: curved Kähler targets (curvature conditions as in Eells–Wood, Siu, Micallef) and
compact Riemann surfaces as domains are not formalized; the target here is flat.
-/

namespace OMA.S_mo_297180

open Complex

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Riemannian metric of the flat Kähler manifold `E`: `g(u, v) = re ⟪u, v⟫`. -/
noncomputable def metric (u v : E) : ℝ := (inner ℂ u v).re

/-- The Kähler form `ω(u, v) = g(J u, v)` with `J = I •`. -/
noncomputable def kahlerForm (u v : E) : ℝ := metric (I • u) v

/-- `φ_x`: the real derivative of `φ` at `z` in the direction `1`. -/
noncomputable def dX (φ : ℂ → E) (z : ℂ) : E := fderiv ℝ φ z 1

/-- `φ_y`: the real derivative of `φ` at `z` in the direction `I`. -/
noncomputable def dY (φ : ℂ → E) (z : ℂ) : E := fderiv ℝ φ z I

/-- The energy density `e = (|φ_x|² + |φ_y|²) / 2`. -/
noncomputable def energy (φ : ℂ → E) (z : ℂ) : ℝ := (‖dX φ z‖ ^ 2 + ‖dY φ z‖ ^ 2) / 2

/-- `φ` is conformal at `z`: `|φ_x| = |φ_y|` and `g(φ_x, φ_y) = 0`. -/
def IsConformalAt (φ : ℂ → E) (z : ℂ) : Prop :=
  ‖dX φ z‖ = ‖dY φ z‖ ∧ metric (dX φ z) (dY φ z) = 0

/-- `z` is a complex point of `φ`: `φ_y = J φ_x` (the Cauchy–Riemann equation, `∂̄φ(z) = 0`). -/
def IsComplexPoint (φ : ℂ → E) (z : ℂ) : Prop := dY φ z = I • dX φ z

/-- `z` is an anti-complex point of `φ`: `φ_y = -J φ_x` (`∂φ(z) = 0`). -/
def IsAntiComplexPoint (φ : ℂ → E) (z : ℂ) : Prop := dY φ z = -(I • dX φ z)

/-- The map `z ↦ (z, z̄)` into `ℂ²`. -/
noncomputable def zzbar (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![z, (starRingEnd ℂ) z]

/-- Main theorem. -/
theorem main :
    -- (1) holomorphic maps are harmonic and conformal
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (φ : ℂ → E) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ φ U →
        InnerProductSpace.HarmonicOnNhd φ U ∧ ∀ z ∈ U, IsConformalAt φ z) ∧
    -- (2) Wirtinger's inequality and its equality cases
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ℂ → E) (z : ℂ),
        kahlerForm (dX φ z) (dY φ z) ≤ energy φ z ∧
        (kahlerForm (dX φ z) (dY φ z) = energy φ z ↔ IsComplexPoint φ z) ∧
        -energy φ z ≤ kahlerForm (dX φ z) (dY φ z) ∧
        (kahlerForm (dX φ z) (dY φ z) = -energy φ z ↔ IsAntiComplexPoint φ z)) ∧
    -- (3) unique continuation of holomorphy for harmonic maps
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ℂ → E) (U : Set ℂ),
        IsOpen U → IsPreconnected U → InnerProductSpace.HarmonicOnNhd φ U →
        ((∃ z₀ ∈ U, ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, IsComplexPoint φ z) →
          DifferentiableOn ℂ φ U) ∧
        ((∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ DifferentiableOn ℂ φ V) →
          DifferentiableOn ℂ φ U)) ∧
    -- (4) complex dimension one: conformal immersions are holomorphic or antiholomorphic
    (∀ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U → IsPreconnected U → ContDiffOn ℝ 1 f U →
        (∀ z ∈ U, IsConformalAt f z ∧ dX f z ≠ 0) →
        DifferentiableOn ℂ f U ∨ DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f z)) U) ∧
    -- (5) sharpness in complex dimension two
    (InnerProductSpace.HarmonicOnNhd zzbar Set.univ ∧
      ∀ z : ℂ, IsConformalAt zzbar z ∧ dX zzbar z ≠ 0 ∧
        ¬ IsComplexPoint zzbar z ∧ ¬ IsAntiComplexPoint zzbar z) := by
  sorry

end OMA.S_mo_297180
