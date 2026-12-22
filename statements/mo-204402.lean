import Mathlib

/-!
# No nonzero point source on a closed Riemannian three-manifold

The single-Dirac obstruction asked in part (i) of
https://mathoverflow.net/questions/204402.
The Laplace–Beltrami operator is written in local divergence form.
A distribution acts on smooth test functions and vanishes on the zero test function.
Only this last property of distributions is needed.
-/

open scoped Manifold ContDiff BigOperators

namespace OMA.S_mo_204402

abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev model := 𝓘(ℝ, E)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold model ∞ M]

abbrev Metric (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold model ∞ M] :=
  Bundle.ContMDiffRiemannianMetric model ∞ E (TangentSpace model : M → Type)

abbrev Test (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :=
  C^∞⟮model, M; ℝ⟯

noncomputable def chartMetric (g : Metric M) (x : M) (y : E) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let chartInv := (extChartAt model x).symm
  let tangent i := mfderiv model model chartInv y (EuclideanSpace.basisFun (Fin 3) ℝ i)
  fun i j => g.inner (chartInv y) (tangent i) (tangent j)

noncomputable def laplace (g : Metric M) (f : M → ℝ) (x : M) : ℝ :=
  let chart := extChartAt model x
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let G := chartMetric g x
  let density y := Real.sqrt (G y).det
  let z := chart x
  (density z)⁻¹ * ∑ i, fderiv ℝ
    (fun y => density y * ∑ j, (G y)⁻¹ i j * fderiv ℝ (f ∘ chart.symm) y (e j))
    z (e i)

theorem main : ∀ {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold model ∞ M] [CompactSpace M]
    (g : Metric M) (p : M) (m : ℝ), m ≠ 0 →
    ¬ ∃ T : Test M → ℝ,
      T ⟨fun _ => 0, contMDiff_const⟩ = 0 ∧
      ∀ f df : Test M, (df : M → ℝ) = laplace g f →
        T df = 4 * Real.pi * m * f p := by
  sorry

end OMA.S_mo_204402
