import Mathlib

/-!
# Local positivity of a Laplacian integral functional under Neumann boundary conditions

Let `Ω` be a bounded domain with smooth boundary and let
`S = {u ∈ C²(closure Ω) : ∂u/∂n = 0 on ∂Ω}`.
Given a strictly positive function `Φ ∈ S`, the question asks whether there exists `δ > 0`
such that for all `u ∈ S` with `‖u - Φ‖_{C¹(closure Ω)} < δ`,
`∫_Ω (u · ΔΦ / Φ + Φ · Δu / u) ≥ 0`.

This file formalizes the claim on the open unit disk `Ω = {(x, y) ∈ ℝ² : x² + y² < 1}`
(a bounded domain with smooth boundary `∂Ω = {(x, y) ∈ ℝ² : x² + y² = 1}`, where the
outward unit normal at `p ∈ ∂Ω` is `p` itself). Disproving this statement on the unit disk
refutes the general claim for arbitrary bounded smooth domains.

Source: https://mathoverflow.net/questions/185382
-/

namespace OMA.S_mo_185382

/-- The open unit disk in `ℝ²`. -/
def openUnitDisk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- The closed unit disk in `ℝ²`. -/
def closedUnitDisk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The unit circle in `ℝ²`, the smooth boundary of `openUnitDisk`. -/
def unitCircle : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

/-- The Laplacian `Δu = ∂²u/∂x² + ∂²u/∂y²` on `ℝ²`. -/
noncomputable def laplacian (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => deriv (fun t => u (t, p.2)) x) p.1 +
  deriv (fun y => deriv (fun t => u (p.1, t)) y) p.2

/-- Smoothness (`C²`) and homogeneous Neumann boundary condition `∂u/∂n = 0` on the unit circle
(where the outward unit normal at `p` is `p` itself). -/
def NeumannC2 (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ p ∈ unitCircle, fderiv ℝ u p p = 0

theorem main :
    ∀ Φ : ℝ × ℝ → ℝ, NeumannC2 Φ → (∀ p ∈ closedUnitDisk, 0 < Φ p) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ u : ℝ × ℝ → ℝ, NeumannC2 u →
          (∀ p ∈ closedUnitDisk, |u p - Φ p| + ‖fderiv ℝ u p - fderiv ℝ Φ p‖ < δ) →
          (∀ p ∈ closedUnitDisk, 0 < u p) →
          0 ≤ ∫ p in openUnitDisk,
            (u p * laplacian Φ p / Φ p + Φ p * laplacian u p / u p) := by
  sorry

end OMA.S_mo_185382
