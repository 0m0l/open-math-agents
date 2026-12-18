import Mathlib

/-!
# Upper bound for the first eigenvalue of the Laplacian on surfaces with boundary

Source: https://mathoverflow.net/questions/437862
Asker: Eduardo Longa
Credit: @evnsnclr

For every compact smooth surface with boundary, is the product of the first Dirichlet
eigenvalue and the area unbounded as the smooth Riemannian metric varies?

In the opening sentence, a compact smooth surface with boundary is understood as a
Hausdorff, second-countable, connected two-dimensional smooth manifold with nonempty
boundary. The cylinder example and the zero Dirichlet condition give the intended
boundary convention. Connectedness is the usual convention for the single surface
whose topological type the last sentence asks about. Otherwise a disjoint closed
component would contribute a zero mode to the bottom of the spectrum.

In the sentence defining the first eigenvalue, the Laplacian has the nonnegative
sign convention. Its lowest Dirichlet eigenvalue is expressed by the infimum of
the Rayleigh quotient over nonzero smooth functions vanishing on the entire
boundary. Riemannian area is integrated using the square root of the metric
determinant in the charts of a finite cover, with points assigned to the first
covering chart. The infinite supremum in the question is expressed by
unboundedness above in the real numbers.

Not stated here: The last sentence asks for the finite topological types
conditionally on a negative answer. The theorem states the preceding yes-or-no claim.

The thread has no answer to the general question. The affirmative claim follows
from Xiang He's Theorem 1.1 with one prescribed eigenvalue and area one,
https://arxiv.org/abs/2308.04190.

Control check for the product cylinders in the question: at heights 1, 1/2 and
1/4, radii were chosen to give area one. The axial first sine mode's discrete
Rayleigh quotient with 512 interior mesh points agreed with the separated
Dirichlet value pi squared divided by height squared within relative error
3.2 × 10⁻⁶ in all three cases.
-/

namespace OMA.S_mo_437862

open Set MeasureTheory
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

abbrev SmoothMetric (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡∂ 2) : M → Type _)

/-- Euclidean coordinate density of the Riemannian area. -/
noncomputable def areaDensity (g : SmoothMetric M) (p : M)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let c := extChartAt (𝓡∂ 2) p
  let D := mfderivWithin (𝓡 2) (𝓡∂ 2) c.symm c.target y
  let v := D (EuclideanSpace.single 0 1)
  let w := D (EuclideanSpace.single 1 1)
  let ip := g.inner (c.symm y)
  Real.sqrt (ip v v * ip w w - (ip v w) ^ 2)

noncomputable def chartIntegral (g : SmoothMetric M) (p : M) (f : M → ℝ)
    (s : Set M) : ℝ :=
  let c := extChartAt (𝓡∂ 2) p
  ∫ y in c.target ∩ c.symm ⁻¹' s, f (c.symm y) * areaDensity g p y

/-- Integrate over the successive disjoint pieces of a chart cover. -/
noncomputable def integrateOnCharts (g : SmoothMetric M) (f : M → ℝ) :
    List M → Set M → ℝ
  | [], _ => 0
  | p :: ps, s =>
      chartIntegral g p f s +
        integrateOnCharts g f ps (s \ (extChartAt (𝓡∂ 2) p).source)

noncomputable def chartCenters (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [CompactSpace M] : List M := by
  classical
  exact (isCompact_univ.elim_finite_subcover
    (fun p : M => (extChartAt (𝓡∂ 2) p).source)
    (fun p => isOpen_extChartAt_source (I := 𝓡∂ 2) p)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source (I := 𝓡∂ 2) x⟩)).choose.toList

noncomputable def riemannianIntegral [CompactSpace M] (g : SmoothMetric M)
    (f : M → ℝ) : ℝ :=
  integrateOnCharts g f (chartCenters M) univ

noncomputable def area [CompactSpace M] (g : SmoothMetric M) : ℝ :=
  riemannianIntegral g (fun _ => 1)

/-- The squared dual norm of the differential, via the quadratic maximization
formula for a positive definite inner product. -/
noncomputable def differentialNormSq (g : SmoothMetric M) (u : M → ℝ) (x : M) : ℝ :=
  sSup (range fun v : TangentSpace (𝓡∂ 2) x =>
    let du : ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u x v
    2 * du - g.inner x v v)

noncomputable def firstDirichletEigenvalue [CompactSpace M] (g : SmoothMetric M) : ℝ :=
  sInf {q : ℝ | ∃ u : M → ℝ,
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u ∧ u ≠ 0 ∧
      (∀ x ∈ (𝓡∂ 2).boundary M, u x = 0) ∧
      q = riemannianIntegral g (differentialNormSq g u) /
        riemannianIntegral g (fun x => (u x) ^ 2)}

theorem main : ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold (𝓡∂ 2) ∞ M], ((𝓡∂ 2).boundary M).Nonempty →
    ∀ bound : ℝ, ∃ g : SmoothMetric M, bound < firstDirichletEigenvalue g * area g := by
  sorry

end OMA.S_mo_437862
