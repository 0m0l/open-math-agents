import Mathlib

/-!
# Distance metric on Riemannian quotient manifold

Source: https://mathoverflow.net/questions/244018 (Jarred Barber, 10 July 2016)
Credit: @sobrien032

> My ansatz is:
>
> $d_{M/G}([x],[y]) = \inf \{ d(x,y) ~|~ x \in [x], y \in [y]\}$
>
> Is there something that prevents this working generally, or am I just not looking in the right place for a reference?

`main` states that the displayed equation holds for every pair of orbits.

The spaces are finite-dimensional smooth real manifolds without boundary. A smooth Lie group
acts freely, properly, and by isometries on the Riemannian manifold `M`. The question takes the
quotient manifold and its inherited Riemannian metric as given. We present that manifold as `Q`,
with a topological quotient map `p : M → Q` whose fibers are exactly the orbits.

The inherited metric is specified by the Riemannian submersion condition. We use Mathlib's smooth
submersion and express the tangent-space metric condition by requiring a norm-nonincreasing
differential with a same-norm lift for each tangent vector of the quotient. In finite-dimensional
inner-product spaces this says that the differential restricts to an isometry from the orthogonal
complement of its kernel onto the quotient tangent space.

Mathlib uses extended Riemannian path distance. On each connected component this gives the usual
distance, and across components the empty infimum is infinity. The right-hand side takes the
infimum over both fibers. Completeness of either manifold and attainment of the infimum are
unnecessary. The phase-action calculation is the asker's example. The request for a reference is
bibliographic.
-/

namespace OMA.S_mo_244018

open Manifold Bundle
open scoped Manifold ContDiff Bundle ENNReal

/-- The distance infimum over all representatives of two fibers. -/
noncomputable def orbitDistance {M Q : Type*} [EMetricSpace M] (p : M → Q) (a b : Q) : ℝ≥0∞ :=
  ⨅ (x : {x // p x = a}) (y : {y // p y = b}), edist x.val y.val

/-- A smooth submersion with the quotient norm on every target tangent space. -/
def IsRiemannianSubmersion {E F M Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [ChartedSpace F Q]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, E) (M := M))]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, F) (M := Q))]
    (p : M → Q) : Prop :=
  Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p ∧
    (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x v‖ ≤ ‖v‖) ∧
    (∀ (x : M) (w : TangentSpace 𝓘(ℝ, F) (p x)),
      ∃ v : TangentSpace 𝓘(ℝ, E) x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x v = w ∧ ‖v‖ = ‖w‖)

/-- The Riemannian distance on the quotient is the infimum of distances between representatives. -/
theorem main : ∀
    (E F K : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (M Q G : Type*) [EMetricSpace M] [EMetricSpace Q] [Group G] [TopologicalSpace G]
    [T2Space G] [SecondCountableTopology G] [SecondCountableTopology M] [SecondCountableTopology Q]
    [ChartedSpace E M] [ChartedSpace F Q] [ChartedSpace K G]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ Q]
    [LieGroup 𝓘(ℝ, K) ∞ G] [MulAction G M] [ContMDiffSMul 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ G M]
    [IsCancelSMul G M] [ProperSMul G M] [IsIsometricSMul G M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, E) (M := M))]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, F) (M := Q))]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) (M := M))]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (TangentSpace 𝓘(ℝ, F) (M := Q))]
    [IsRiemannianManifold 𝓘(ℝ, E) M] [IsRiemannianManifold 𝓘(ℝ, F) Q]
    (p : M → Q), Topology.IsQuotientMap p →
    (∀ x y, p x = p y ↔ ∃ g : G, g • x = y) →
    IsRiemannianSubmersion (E := E) (F := F) p →
    ∀ a b : Q, edist a b = orbitDistance p a b := by
  sorry

end OMA.S_mo_244018
