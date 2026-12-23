import Mathlib

/-!
# Approximate a one-form with nowhere vanishing one-forms having bounded Laplacians

Source: https://mathoverflow.net/questions/347959
Credit: @bufoproover

Let D be the closed two-dimensional unit disk with a smooth Riemannian
metric g, and let σ be a smooth one-form on D. Does there always exist a
sequence of smooth one-forms σₙ converging to σ in L²(D, g), such that each
σₙ is nonzero at every point of D and both supₙ ‖δdσₙ‖_{Lᵖ(D, g)} and
supₙ ‖dδσₙ‖_{Lᵖ(D, g)} are finite for some single real p > 1? The theorem
states the negative answer to this universal approximation question.

The sequence is indexed by all natural numbers starting at zero. Nonvanishing
includes the boundary, and no boundary conditions are imposed. The optional
assumption that σ is closed and coclosed is not imposed.

The disk is the Euclidean closed unit ball centered at zero. The metric is
represented in the standard coordinates, indexed by 0 and 1, by a symmetric
positive-definite matrix at every point of the disk. Smoothness up to the
boundary is represented by smooth extensions to open neighborhoods of the
disk. The norms use the pointwise dual metric and the Riemannian volume
density √det(g) on the disk. Here d is the exterior derivative and δ is the
Hodge codifferential, with convention δ = −⋆d⋆ in dimension two.
-/

namespace OMA.S_mo_347959

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal Matrix.Norms.Elementwise

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev MetricField := Plane → Matrix (Fin 2) (Fin 2) ℝ

abbrev Form (k : ℕ) := Plane → ContinuousAlternatingMap ℝ Plane ℝ (Fin k)

noncomputable def disk : Set Plane := Metric.closedBall 0 1

def SmoothOnDisk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Plane → F) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ disk ⊆ U ∧ ContDiffOn ℝ ∞ f U

noncomputable def coordVector (i : Fin 2) : Plane :=
  EuclideanSpace.single i (1 : ℝ)

noncomputable def partialCoord (f : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  fderiv ℝ f x (coordVector i)

noncomputable def formCoords (w : Form 1) (x : Plane) (i : Fin 2) : ℝ :=
  w x (fun _ => coordVector i)

noncomputable def volumeDensity (g : MetricField) (x : Plane) : ℝ :=
  Real.sqrt (Matrix.det (g x))

noncomputable def raiseIndex (g : MetricField) (x : Plane) (a : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  Matrix.mulVec ((g x)⁻¹) a

noncomputable def covectorLp (g : MetricField) (p : ℝ)
    (a : Plane → Fin 2 → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => Real.sqrt (∑ i : Fin 2, a x i * raiseIndex g x (a x) i))
    (ENNReal.ofReal p)
    (((volume : Measure Plane).withDensity
      (fun x => ENNReal.ofReal (volumeDensity g x))).restrict disk)

noncomputable def deltaOne (g : MetricField) (w : Form 1) (x : Plane) : ℝ :=
  -(∑ i : Fin 2,
    partialCoord (fun y => volumeDensity g y * raiseIndex g y (formCoords w y) i) i x) /
    volumeDensity g x

noncomputable def deltaTwoCoords (g : MetricField) (β : Form 2) (x : Plane) :
    Fin 2 → ℝ :=
  let h : Plane → ℝ := fun y => β y coordVector / volumeDensity g y
  let u := raiseIndex g x (fun i => partialCoord h i x)
  fun i => if i = 0 then volumeDensity g x * u 1 else -(volumeDensity g x * u 0)

theorem main :
    ¬ (∀ g : MetricField, SmoothOnDisk g → (∀ x ∈ disk, (g x).PosDef) →
      ∀ σ : Form 1, SmoothOnDisk σ →
        ∃ s : ℕ → Form 1,
          (∀ n, SmoothOnDisk (s n)) ∧
          Tendsto (fun n => covectorLp g 2 (formCoords (fun x => s n x - σ x)))
            atTop (nhds 0) ∧
          (∀ n, ∀ x ∈ disk, s n x ≠ 0) ∧
          ∃ p : ℝ, 1 < p ∧
            (⨆ n : ℕ, covectorLp g p
              (deltaTwoCoords g (extDeriv (n := 1) (s n)))) < ⊤ ∧
            (⨆ n : ℕ, covectorLp g p
              (fun x i => partialCoord (deltaOne g (s n)) i x)) < ⊤) := by
  sorry

end OMA.S_mo_347959
