import Mathlib

namespace OMA.S_mo_331686

open Set MeasureTheory Manifold
open scoped ContDiff BigOperators

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Q (n : ℕ) := modelWithCornersEuclideanQuadrant n

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]

noncomputable abbrev coordinates (a : M) := extChartAt (Q n) a

noncomputable def depthOne : Set M :=
  {p | ∃! i : Fin n, coordinates p p i = 0}

/-- A boundary hypersurface is the closure of a connected component of the
depth-one stratum. Embeddedness means that its germ at each of its points
is a single coordinate face. -/
def EmbeddedBoundaryHypersurfaces : Prop :=
  ∀ q ∈ (depthOne (n := n) : Set M),
    let F := closure (connectedComponentIn (depthOne (n := n)) q)
    ∀ p ∈ F, ∃ (a : M) (U : Set M) (i : Fin n),
      IsOpen U ∧ p ∈ U ∧ U ⊆ (coordinates (n := n) a).source ∧
      F ∩ U = {x ∈ U | coordinates a x i = 0}

noncomputable def finiteChartCover [CompactSpace M] :
    {cs : Finset M // (univ : Set M) ⊆ ⋃ a ∈ cs, (coordinates (n := n) a).source} := by
  have h := isCompact_univ.elim_finite_subcover
    (fun a : M => (coordinates (n := n) a).source)
    (fun a => isOpen_extChartAt_source a)
    (fun p _ => mem_iUnion.mpr ⟨p, mem_extChartAt_source p⟩)
  exact ⟨h.choose, h.choose_spec⟩

/-- The image of the part of this chart left after removing earlier chart sources. -/
noncomputable def assignedTarget (cs : List M) (k : Fin cs.length) : Set (E n) :=
  {z ∈ (coordinates (cs.get k)).target |
    ∀ l : Fin cs.length, l < k →
      (coordinates (cs.get k)).symm z ∉ (coordinates (n := n) (cs.get l)).source}

variable [IsManifold (Q n) ∞ M]

abbrev MetricField :=
  Bundle.ContMDiffRiemannianMetric (Q n) ∞ (E n) (fun p : M => TangentSpace (Q n) p)

abbrev VectorField := (p : M) → TangentSpace (Q n) p

noncomputable def coordinateBasis (i : Fin n) : E n :=
  EuclideanSpace.basisFun (Fin n) ℝ i

noncomputable def metricMatrix (g : MetricField (n := n) (M := M)) (a : M) (z : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let c := coordinates a
  let D := mfderivWithin 𝓘(ℝ, E n) (Q n) c.symm (range (Q n)) z
  Matrix.of fun i j => g.inner (c.symm z) (D (coordinateBasis i)) (D (coordinateBasis j))

noncomputable def volumeDensity (g : MetricField (n := n) (M := M)) (a : M) (z : E n) : ℝ :=
  Real.sqrt (metricMatrix g a z).det

noncomputable def vectorInChart (X : VectorField (n := n) (M := M)) (a : M) (z : E n) :
    E n :=
  let c := coordinates a
  mfderiv (Q n) 𝓘(ℝ, E n) c (c.symm z) (X (c.symm z))

noncomputable def divergence (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M)) (p : M) : ℝ :=
  let c := coordinates p
  let z := c p
  let D := fderivWithin ℝ (fun y => volumeDensity g p y • vectorInChart X p y) c.target z
  (∑ i : Fin n, D (coordinateBasis i) i) / volumeDensity g p z

noncomputable def volumeIntegral [CompactSpace M] (g : MetricField (n := n) (M := M))
    (F : M → ℝ) : ℝ :=
  let cs := (finiteChartCover (n := n) (M := M)).val.toList
  ∑ k : Fin cs.length,
    let a := cs.get k
    ∫ z in assignedTarget cs k, F ((coordinates a).symm z) * volumeDensity g a z

abbrev FaceIndices (i : Fin n) := {j : Fin n // j ≠ i}

noncomputable def insertZero (i : Fin n) (u : EuclideanSpace ℝ (FaceIndices i)) : E n :=
  WithLp.toLp 2 fun j => if h : j ≠ i then u ⟨j, h⟩ else 0

noncomputable def normalPairing (g : MetricField (n := n) (M := M))
    (a : M) (z : E n) (i : Fin n) (v : E n) : ℝ :=
  -v i / Real.sqrt ((metricMatrix g a z)⁻¹ i i)

noncomputable def faceDensity (g : MetricField (n := n) (M := M))
    (a : M) (z : E n) (i : Fin n) : ℝ :=
  Real.sqrt ((metricMatrix g a z).submatrix
    (Subtype.val : FaceIndices i → Fin n) (Subtype.val : FaceIndices i → Fin n)).det

noncomputable def boundaryFlux [CompactSpace M] (g : MetricField (n := n) (M := M))
    (f : M → ℝ) (X : VectorField (n := n) (M := M)) : ℝ :=
  let cs := (finiteChartCover (n := n) (M := M)).val.toList
  ∑ k : Fin cs.length, ∑ i : Fin n,
    let a := cs.get k
    ∫ u in {u | insertZero i u ∈ assignedTarget cs k ∧ ∀ j : FaceIndices i, 0 < u j},
      let z := insertZero i u
      f ((coordinates a).symm z) * normalPairing g a z i (vectorInChart X a z) *
        faceDensity g a z i

end

/--
Source: https://mathoverflow.net/questions/331686, asked by Δημήτρης Ο.

On a compact smooth Riemannian manifold with corners whose boundary hypersurfaces
are embedded, the integral of the metric pairing of the gradient of a smooth
real function with a smooth tangent vector field equals the outward boundary
flux of the function times the vector field minus the integral of the function
times the divergence of the vector field.

The opening sentence supplies compactness and embeddedness. A manifold is
Hausdorff and modeled on relatively open subsets of the nonnegative quadrant
in any finite dimension, as in the answer. Boundary hypersurfaces are the
closures of the connected components of the depth-one locus. The displayed
formula supplies the smooth Riemannian metric, its volume density, its induced
face density and the outward unit normal. The normal pairing uses the normalized
negative coordinate covector. Only depth-one points contribute to the boundary
integral, in keeping with Chris Gerig's comment on the zero surface measure of
higher-codimension corners. The clause specifying f and X supplies their
smoothness, and the defining identity of the gradient expresses its pairing
with X as df applied to X. A finite chart cover is made disjoint in list order
to integrate the densities. The result uses densities on orientable and
nonorientable manifolds alike.

Not stated here: whether corners give Lipschitz domains, which the last sentence
raises as a possible route to the integration-by-parts identity.

Numerical controls compared the left integral with the flux minus the
divergence integral by Simpson quadrature. On the interval with metric
4 dx², f = x² and X = (1+x) ∂ₓ, the three terms were 10/3, 4 and 2/3.
On the flat unit circle with f = sin θ and X = cos θ ∂θ, they were π, 0
and −π. On the unit square with metric matrix exp(2x) times [[4,1],[1,2]],
f = x+y and X = (x+2y, 3x+y), they were 34.8732463407, 90.7905308062
and 55.9172844789, with residual about 1.3e-8.
-/
theorem main :
    ∀ {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (Q n) ∞ M],
      EmbeddedBoundaryHypersurfaces (n := n) (M := M) →
      ∀ (g : MetricField (n := n) (M := M)) (f : M → ℝ),
        ContMDiff (Q n) 𝓘(ℝ, ℝ) ∞ f →
        ∀ X : VectorField (n := n) (M := M),
          ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
            (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M)) →
          volumeIntegral g (fun p => mfderiv (Q n) 𝓘(ℝ, ℝ) f p (X p)) =
            boundaryFlux g f X - volumeIntegral g (fun p => f p * divergence g X p) := by
  sorry

end OMA.S_mo_331686
