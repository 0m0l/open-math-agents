import Mathlib

/-!
# Geometric evolution of convex surfaces to a round sphere

Source: https://mathoverflow.net/questions/428984

Given the solution of the classical Minkowski problem, evolving the Gauss-map
pushforward of the area of a compact convex surface in Euclidean three-space
by spherical heat flow yields the area measures of a family of convex
surfaces. We take the surfaces to be boundaries of full-dimensional convex
bodies. The family starts at the given body and each member is determined up
to translation. Area is constant and the anisotropic part of the second
moment decays by the factor `exp (-6 * t)`. Every directional moment
tends to its value for a round sphere of the same area. The convergence
statement concerns the Gauss-map area measures through their moments.

The question supplies the heat evolution and asks for an implication of the
solution of the Minkowski problem. Accordingly the theorem takes a
measure-valued heat solution and the classical Minkowski characterization
and uniqueness as inputs. The heat equation is tested against the powers
of linear functions on the sphere. These span the restrictions of
polynomials by polarization. For a unit vector `x` and any vector `v`,
the spherical Laplacian of `(v · x)^n` is
`n * (n - 1) * ‖v‖² * (v · x)^(n - 2) - n * (n + 1) * (v · x)^n`.
The first term is zero for degrees zero and one. This weak formulation
also permits singular initial area measures.

In the classical geometric interpretation, polarization and Stone–Weierstrass
extend moment convergence to weak convergence of the area measures.
The inverse Minkowski correspondence is continuous for the Hausdorff metric
on translation classes (Abrosimov et al., Theorem G,
https://page.mi.fu-berlin.de/rote/Papers/pdf/minVol-Galley.pdf#page=12).
Keeping the barycentre fixed gives a continuous representative that tends
to the ball of the given area. The theorem below formalizes the embeddings
and the convergence of the area-measure moments.
-/

namespace OMA.S_mo_428984

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : E) 1

/-- The area measure on the boundary, with the Euclidean normalization. -/
noncomputable def boundaryArea (K : ConvexBody E) : Measure E :=
  (ENNReal.ofReal (Real.pi / 4)) •
    (Measure.hausdorffMeasure 2).restrict (frontier (K : Set E))

/-- The Gauss-map pushforward. The outward normal is specified almost everywhere. -/
def Realizes (K : ConvexBody E) (μ : Measure Sphere) : Prop :=
  (interior (K : Set E)).Nonempty ∧
  ∃ N : E → Sphere, Measurable N ∧
    (∀ᵐ x ∂boundaryArea K, ∀ y ∈ (K : Set E), ⟪(N x : E), y - x⟫_ℝ ≤ 0) ∧
    Measure.map N (boundaryArea K) = μ

/-- The directional moment of the indicated degree. -/
noncomputable def moment (μ : Measure Sphere) (n : ℕ) (v : E) : ℝ :=
  ∫ x : Sphere, ⟪v, (x : E)⟫_ℝ ^ n ∂μ

/-- Directional moments of the uniform spherical measure of mass `m`.
The projection on a unit direction is uniform on `[-1, 1]`. -/
noncomputable def roundMoment (m : ℝ) (v : E) : ℕ → ℝ
  | 0 => m
  | 1 => 0
  | n + 2 => ((n : ℝ) + 1) * ‖v‖ ^ 2 / ((n : ℝ) + 3) * roundMoment m v n

/-- The two conditions in the classical solution of the Minkowski problem. -/
def MinkowskiConditions (μ : Measure Sphere) : Prop :=
  (∀ v : E, moment μ 1 v = 0) ∧
  (∀ v : E, v ≠ 0 → 0 < μ {x | ⟪v, (x : E)⟫_ℝ ≠ 0})

/-- The classical existence and uniqueness theorem invoked by the question. -/
structure MinkowskiSolution : Prop where
  characterization : ∀ μ : Measure Sphere, IsFiniteMeasure μ →
    ((∃ K : ConvexBody E, Realizes K μ) ↔ MinkowskiConditions μ)
  uniqueness : ∀ (μ : Measure Sphere) (K L : ConvexBody E), IsFiniteMeasure μ →
    Realizes K μ → Realizes L μ →
    ∃ a : E, (L : Set E) = (fun x => a + x) '' (K : Set E)

/-- The unit-sphere heat equation in weak form on polynomial tests. -/
structure HeatFlow (μ : ℝ → Measure Sphere) : Prop where
  finite : ∀ t ≥ 0, IsFiniteMeasure (μ t)
  continuous : ∀ f : Sphere → ℝ, Continuous f →
    ContinuousOn (fun t => ∫ x, f x ∂μ t) (Ici 0)
  equation : ∀ (n : ℕ) (v : E) (t : ℝ), 0 < t →
    HasDerivAt (fun s => moment (μ s) n v)
      ((n : ℝ) * ((n : ℝ) - 1) * ‖v‖ ^ 2 * moment (μ t) (n - 2) v -
        (n : ℝ) * ((n : ℝ) + 1) * moment (μ t) n v) t

theorem main :
    ∀ (minkowski : MinkowskiSolution) (μ : ℝ → Measure Sphere)
      (heat : HeatFlow μ) (K₀ : ConvexBody E) (initial : Realizes K₀ (μ 0)),
    ∃ K : ℝ → ConvexBody E, K 0 = K₀ ∧
      (∀ t ≥ 0, Realizes (K t) (μ t)) ∧
      (∀ t ≥ 0, ∃ e : Sphere → E, Topology.IsEmbedding e ∧
        range e = frontier (K t : Set E)) ∧
      (∀ t ≥ 0, ∀ L : ConvexBody E, Realizes L (μ t) →
        ∃ a : E, (L : Set E) = (fun x => a + x) '' (K t : Set E)) ∧
      (∀ (f : Sphere → ℝ), Continuous f →
        ∀ (N : ℝ → E → Sphere), (∀ t ≥ 0, Measurable (N t) ∧
          Measure.map (N t) (boundaryArea (K t)) = μ t) →
        ContinuousOn (fun t => ∫ x, f (N t x) ∂boundaryArea (K t)) (Ici 0)) ∧
      (∀ t ≥ 0, (μ t) univ = (μ 0) univ) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ v : E,
        moment (μ t) 2 v - ‖v‖ ^ 2 * (μ 0).real univ / 3 =
          Real.exp (-6 * t) * (moment (μ 0) 2 v - ‖v‖ ^ 2 * (μ 0).real univ / 3)) ∧
      ∀ (n : ℕ) (v : E), Tendsto (fun t => moment (μ t) n v) atTop
        (𝓝 (roundMoment ((μ 0).real univ) v n)) := by
  sorry

end OMA.S_mo_428984
