import Mathlib

namespace OMA.S_mo_257499

open Bundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

abbrev AffineConnection (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] :=
  CovariantDerivative (𝓘(ℝ, E)) E (TangentSpace (𝓘(ℝ, E)) : M → Type _)

variable [IsManifold (𝓘(ℝ, E)) ∞ M]

/-- Flatness is the vanishing of the curvature on smooth local vector fields. -/
def IsFlat (cov : AffineConnection E M) : Prop :=
  ∀ (X Y Z : (x : M) → TangentSpace (𝓘(ℝ, E)) x) (x : M),
    CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Y) x → CMDiffAt ∞ (T% Z) x →
    cov (fun y ↦ cov Z y (Y y)) x (X x) - cov (fun y ↦ cov Z y (X y)) x (Y x) =
      cov Z x (VectorField.mlieBracket (𝓘(ℝ, E)) X Y x)

noncomputable def velocity (γ : ℝ → M) (t : ℝ) : TangentSpace (𝓘(ℝ, E)) (γ t) :=
  mfderiv (𝓘(ℝ)) (𝓘(ℝ, E)) γ t 1

/-- The parallel equation in the tangent trivialization centered at each point of the curve. -/
def ParallelOn (cov : AffineConnection E M) (γ : ℝ → M)
    (W : (t : ℝ) → TangentSpace (𝓘(ℝ, E)) (γ t)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    let e := trivializationAt E (TangentSpace (𝓘(ℝ, E))) (γ t)
    HasDerivAt (fun u ↦ e.continuousLinearMapAt ℝ (γ u) (W u))
      (-(e.continuousLinearMapAt ℝ (γ t)
        (cov (FiberBundle.extend E (W t)) (γ t) (velocity γ t)))) t

/-- The curve on the unit time interval extends as a geodesic across both endpoints. -/
def IsGeodesic (cov : AffineConnection E M) (γ : ℝ → M) : Prop :=
  ∃ a < (0 : ℝ), ∃ b > (1 : ℝ),
    ContMDiffOn (𝓘(ℝ)) (𝓘(ℝ, E)) ∞ γ (Ioo a b) ∧
      ParallelOn cov γ (velocity γ) (Ioo a b)

def GeodesicFrom (cov : AffineConnection E M) (p : M)
    (u : TangentSpace (𝓘(ℝ, E)) p) (γ : ℝ → M) : Prop :=
  IsGeodesic cov γ ∧ TotalSpace.mk' E (γ 0) (velocity γ 0) = TotalSpace.mk' E p u

/-- The graph of the partially defined exponential map. -/
def ExpAt (cov : AffineConnection E M) (p : M)
    (u : TangentSpace (𝓘(ℝ, E)) p) (q : M) : Prop :=
  ∃ γ : ℝ → M, GeodesicFrom cov p u γ ∧ γ 1 = q

def HasNormalNeighborhood (cov : AffineConnection E M) (p : M)
    (v w : TangentSpace (𝓘(ℝ, E)) p) : Prop :=
  ∃ e : PartialDiffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, E))
      E M ∞,
    StarConvex ℝ (0 : E) e.source ∧ 0 ∈ e.source ∧ v ∈ e.source ∧ w ∈ e.source ∧
      ∀ u ∈ e.source, ExpAt cov p u (e u)

/--
Raz Kupferman, Property of flat affine connection.
https://mathoverflow.net/questions/257499

On a smooth simply connected manifold with a flat symmetric connection, exponentiating
v + w at p gives the same point as exponentiating the parallel translate of w
at exp_p v.

The opening sentence uses the usual finite-dimensional, Hausdorff, second-countable
smooth manifold without boundary. The flat symmetric connection in the second
sentence is a smooth covariant derivative on the tangent bundle with zero
curvature and torsion. The normal neighborhood in the first paragraph is the image
of an open star-shaped neighborhood of zero on which the exponential is a smooth
diffeomorphism. Both v and w lie in that tangent neighborhood, represented in
the model vector space E using Mathlib's tangent-space type. The geodesic
triangle in that paragraph has its two radial sides given by γ and the geodesic
for v + w, and its third side is a geodesic joining their endpoints in M.

The displayed formula uses the time-one endpoint of a geodesic with specified
initial velocity. ExpAt expresses this endpoint relation using geodesics defined
on an open interval containing the unit time interval. The sentence identifying
parallel transport as path-independent permits computing it along the radial
side γ, by the parallel equation with initial vector w. The conclusion gives
the time-one endpoint for that transported vector.

Numerical controls compared both endpoints for all 625 pairs of vectors with
integer coordinates from -2 to 2 at p = (1, -2). They agreed for the ordinary
connection on the plane and for its pullback under (x, y) ↦ (x, y + x²), which
has nonzero Christoffel coefficients in the original coordinates.
-/
theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
      [SimplyConnectedSpace M] (cov : AffineConnection E M)
      [CovariantDerivative.ContMDiffCovariantDerivative cov ∞], IsFlat cov → cov.torsion = 0 →
    ∀ (p : M) (v w : TangentSpace (𝓘(ℝ, E)) p), HasNormalNeighborhood cov p v w →
    ∀ (γ : ℝ → M) (r : M), GeodesicFrom cov p v γ → ExpAt cov p (v + w) r →
    (∃ σ : ℝ → M, IsGeodesic cov σ ∧ σ 0 = γ 1 ∧ σ 1 = r) →
    ∃ W : (t : ℝ) → TangentSpace (𝓘(ℝ, E)) (γ t),
      ParallelOn cov γ W (Icc 0 1) ∧
        TotalSpace.mk' E (γ 0) (W 0) = TotalSpace.mk' E p w ∧
        ExpAt cov (γ 1) (W 1) r := by
  sorry

end OMA.S_mo_257499
