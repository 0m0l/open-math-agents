import Mathlib

namespace OMA.S_mo_148723

/-- Annular shell `{x ∈ ℝ^n | r₁ < ‖x‖ ≤ r₂}` in Euclidean `n`-space. -/
def annulus (n : ℕ) (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | r₁ < ‖x‖ ∧ ‖x‖ ≤ r₂}

/-- Standard basis vector `e_i` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i 1)

/-- Spatial gradient `∇u(x, t)` as a continuous linear form on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def spatialGrad {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  fderiv ℝ (fun y => u y t) x

/-- Spatial Laplacian `Δu(x, t) = ∑ i, ∂_i ∂_i u(x, t)`. -/
noncomputable def spatialLaplacian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y => spatialGrad u y t (coordVec n i)) x (coordVec n i)

/-- Time derivative `∂_t u(x, t)` within `[0, 1]`. -/
noncomputable def timeDeriv {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  derivWithin (u x) (Set.Icc 0 1) t

/-- Caccioppoli/energy bound for backward-heat-type differential inequalities on an exterior
annular region (https://mathoverflow.net/questions/148723): if `|∂_t u + Δu| ≤ C₀ (|u| + |∇u|)`
on `(ℝ^n \ B_R) × [0, 1]` for a `C²` function `u`, then `‖|u| + |∇u|‖_{L²((B_{3R}\B_{2R})×[0, 1/2])}`
is bounded by `C' * ‖u‖_{L^∞((B_{4R}\B_R)×[0, 1])}` for a constant `C'` depending only on
`n`, `R`, and `C₀`. -/
theorem main :
    ∀ (n : ℕ) (R : ℝ), 0 < R → ∀ (C₀ : ℝ), 0 ≤ C₀ →
      ∃ C' : ℝ, 0 < C' ∧
        ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
          ContDiffOn ℝ 2 (Function.uncurry u)
            ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ×ˢ Set.Icc (0 : ℝ) 1) →
          (∀ x t, R < ‖x‖ → t ∈ Set.Icc (0 : ℝ) 1 →
            |timeDeriv u x t + spatialLaplacian u x t| ≤
              C₀ * (|u x t| + ‖spatialGrad u x t‖)) →
          MeasureTheory.eLpNorm
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
              |u p.1 p.2| + ‖spatialGrad u p.1 p.2‖)
            2
            (MeasureTheory.volume.restrict (annulus n (2 * R) (3 * R) ×ˢ Set.Icc (0 : ℝ) (1 / 2)))
            ≤
          ENNReal.ofReal C' *
            MeasureTheory.eLpNorm
              (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
              ⊤
              (MeasureTheory.volume.restrict (annulus n R (4 * R) ×ˢ Set.Icc (0 : ℝ) 1)) := by
  sorry

end OMA.S_mo_148723
