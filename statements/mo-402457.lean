import Mathlib

/-!
# Invariant measure on affine charts of the complex Grassmannian
Source: https://mathoverflow.net/questions/402457

The asker wants the formula, in the coordinates `X` of the affine chart
`X ↦ rowspan (I_k | X)` of the Grassmannian of `k`-planes in `ℂ^(k+m)`, of the
`U(k+m)`-invariant measure.  The answer is the measure with density
`det (1 + X Xᴴ) ^ (-(k+m))` with respect to Lebesgue measure on the `k × m` complex matrices.

Precisely: the unitary group acts on the right on the row spans.  For a unitary
`g = [[A, B], [C, D]]` the row span of `(I | X) g = (A + X C | B + X D)` is again in the chart
exactly when `A + X C` is invertible, and then its coordinate is
`(A + X C)⁻¹ (B + X D)`.  The theorem says that this transition map between chart
coordinates preserves the measure with the above density, i.e. that this measure is the
restriction to the chart of a `U(k+m)`-invariant measure (the invariant measure being
unique up to a scalar by transitivity of the action).
-/

namespace OMA.S_mo_402457

open MeasureTheory

/-- Density of the invariant measure in the chart coordinates `X`. -/
noncomputable def density (k m : ℕ) (X : Fin k → Fin m → ℂ) : ENNReal :=
  ENNReal.ofReal (((1 + Matrix.of X * (Matrix.of X).conjTranspose).det.re ^ (k + m))⁻¹)

/-- Coordinate of the plane `rowspan (I | X) * g` in the chart, namely `(A + X C)⁻¹ (B + X D)`. -/
noncomputable def transition (k m : ℕ) (g : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ)
    (X : Fin k → Fin m → ℂ) : Fin k → Fin m → ℂ :=
  fun i j => ((g.toBlocks₁₁ + Matrix.of X * g.toBlocks₂₁)⁻¹ *
    (g.toBlocks₁₂ + Matrix.of X * g.toBlocks₂₂)) i j

theorem main : ∀ (k m : ℕ) (g : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ),
    g ∈ Matrix.unitaryGroup (Fin k ⊕ Fin m) ℂ →
    ∀ s : Set (Fin k → Fin m → ℂ), MeasurableSet s →
    (∀ X ∈ s, (g.toBlocks₁₁ + Matrix.of X * g.toBlocks₂₁).det ≠ 0) →
    (volume.withDensity (density k m)) (transition k m g '' s) =
      (volume.withDensity (density k m)) s := by
  sorry

end OMA.S_mo_402457
