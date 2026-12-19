import Mathlib

namespace OMA.S_mo_327448

open MeasureTheory
open scoped ContDiff InnerProductSpace

abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev SurfaceModel := EuclideanSpace ℝ (Fin 2)

def unitSphere : Set Ambient := Metric.sphere 0 1

/-- A regular parametrization onto a relatively open patch of the surface. -/
structure SurfacePatch (M : Set Ambient) where
  domain : Set SurfaceModel
  domain_open : IsOpen domain
  neighborhood : Set Ambient
  neighborhood_open : IsOpen neighborhood
  param : SurfaceModel → Ambient
  smooth : ContDiffOn ℝ ∞ param domain
  embedding : Topology.IsEmbedding (fun u : domain => param u)
  regular : ∀ u ∈ domain, Function.Injective (fderiv ℝ param u)
  image_eq : param '' domain = M ∩ neighborhood

def IsClosedEmbeddedSurface (M : Set Ambient) : Prop :=
  IsCompact M ∧ M.Nonempty ∧ M ⊆ unitSphere ∧
    ∀ p ∈ M, ∃ patch : SurfacePatch M, p ∈ patch.neighborhood

def IsUnitNormal {M : Set Ambient} (η : M → Ambient) : Prop :=
  Continuous η ∧
    (∀ p : M, ‖η p‖ = 1 ∧ ⟪η p, (p : Ambient)⟫_ℝ = 0) ∧
    ∀ (patch : SurfacePatch M) (u : SurfaceModel), u ∈ patch.domain →
      ∀ p : M, patch.param u = (p : Ambient) →
        ∀ v : SurfaceModel, ⟪η p, fderiv ℝ patch.param u v⟫_ℝ = 0

def IsOutwardComponent {M : Set Ambient} (η : M → Ambient) (Ω : Set Ambient) : Prop :=
  (∃ x ∈ unitSphere \ M, Ω = connectedComponentIn (unitSphere \ M) x) ∧
    ∀ p : M, ∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioo 0 ε,
      Real.cos t • (p : Ambient) - Real.sin t • η p ∈ Ω ∧
      Real.cos t • (p : Ambient) + Real.sin t • η p ∈ unitSphere \ (M ∪ Ω)

noncomputable def surfaceArea (M : Set Ambient) : Measure M :=
  Measure.euclideanHausdorffMeasure 2

noncomputable def c {M : Set Ambient} (η : M → Ambient) (p₀ : Ambient) (p : M) : ℝ :=
  ⟪η p, p₀⟫_ℝ / (1 + ⟪(p : Ambient), p₀⟫_ℝ)

/--
Eduardo Longa, *Can this integral be made nonpositive?*
<https://mathoverflow.net/questions/327448>

For a closed orientable embedded surface in the unit three-sphere, choose a point
`p₀` and a unit normal field `η` so that the surface integral of `c η p₀` is
nonpositive and the antipode of `p₀` lies off both the surface and the
complementary component from which `η` points outward.

The opening sentence, *Let M² ⊂ S³ be a closed and orientable embedded
(and minimal, if important) surface*, is read in the generality where minimality
is optional. Closed means compact without boundary. The open two-dimensional
parameter domains give smooth embedded patches without boundary. The third
bullet refers to the connected component from which the normal points outward
along all of the surface. The hypothesis that such a component exists
expresses the setup in the final sentence about applying the divergence theorem
on Ω with M as its boundary. The surface is nonempty and may be disconnected,
as with the two boundary spheres of a connected shell.

The sentence choosing a unit normal vector field identifies orientability
with existence of a continuous unit normal in the sphere. The field is
represented in Euclidean four-space with length one and orthogonality to
the position vector and the surface tangent plane. The third bullet is
encoded by requiring short geodesic arcs in the negative normal direction
to enter the component and those in the positive normal direction to leave
it. In the integral of the second bullet, dA is the normalized
two-dimensional Hausdorff measure on the surface for the inherited
Euclidean metric. This gives the area induced by the round metric.

Numerical controls used 2048 midpoint samples after reducing the latitude
spheres and the Clifford torus to one-dimensional integrals by symmetry.
For latitudes of heights 0 and ±0.6 with the north-cap orientation and
north pole as `p₀`, the results agreed within 10⁻¹⁰ with
`-4π (1-a²)^(3/2) / (1+a)` for height `a`. For the Clifford torus
with `Ω` given by `|z₁| < |z₂|` and `p₀ = (1,0)` in complex
coordinates, the result agreed within 10⁻¹⁰ with `2π² (1-√2)`.
The checks also verified the arc directions at sample points and the
antipode exclusions in these examples.
For the shell between latitudes −0.6 and 0.6 with the north pole as
`p₀`, 2048 midpoint samples per sphere, with weights normalized to the
sphere areas, agreed within 10⁻¹⁰ with the total flux `-3.84π`.
At those sample points the inward arcs at length 0.01 entered the shell
and the outward arcs left it. The south pole lies below both latitudes.
-/
theorem main :
    ∀ M : Set Ambient, IsClosedEmbeddedSurface M →
      (∃ (η : M → Ambient) (Ω : Set Ambient),
        IsUnitNormal η ∧ IsOutwardComponent η Ω) →
      ∃ (p₀ : Ambient) (η : M → Ambient) (Ω : Set Ambient),
        p₀ ∈ unitSphere ∧ IsUnitNormal η ∧ IsOutwardComponent η Ω ∧
        -p₀ ∉ M ∧ (∫ p, c η p₀ p ∂surfaceArea M) ≤ 0 ∧ -p₀ ∉ Ω := by
  sorry

end OMA.S_mo_327448
