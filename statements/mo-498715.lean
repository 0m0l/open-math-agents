import Mathlib

/-!
# Lower semi-continuity of cut-time(?)

Source: https://mathoverflow.net/questions/498715
Asked by Laurin.
Credit: @evnsnclr

Is the cut-time function on the full unit tangent bundle of a Riemannian
manifold lower semicontinuous when the manifold may be incomplete?

The opening sentence uses the usual smooth, finite-dimensional, Hausdorff,
second-countable Riemannian manifold without boundary. The extended distance
is the intrinsic length distance, so disconnected manifolds are also
covered, with infinite distance between components. The unit tangent bundle
has the subspace topology of the tangent bundle and uses the Riemannian norms.

The sentence defining c takes the supremum in [0,+∞] over finite times
t ≥ 0 for which the geodesic is defined at t and minimizes on [0,t].
We use the characterization of a unit-speed geodesic as a smooth curve that
locally preserves the Riemannian distance between pairs of parameter values.
The initial velocity is an element of the total space of the tangent bundle.
By existence and uniqueness of the maximal geodesic, a finite t ≥ 0
belongs to [0,b_v) exactly when a solution with initial velocity v exists
on an open interval (a,b) with a < 0 and t < b. Values of the Lean curve
outside its witness interval are immaterial. The minimizing condition
compares the length on [0,t] with the intrinsic distance of its endpoints.
The supremum and lower semicontinuity use ℝ≥0∞, following the explicit
supremum convention in the question. The introduction describes the values
as positive, as follows from local minimality of unit-speed geodesics.
For such a function the lower semicontinuity condition is the same in the
positive subspace and in ℝ≥0∞.

Numerical controls: in the question's punctured plane, tested times 0, 1/2, 1,
3/2 and 100 from the origin. For the direction (1,0) only the first two
admit an open time interval before the puncture. For two nearby rational
unit directions and one additional rational unit direction, all five times
admit such an interval. The squared endpoint
distance equals the squared geodesic length at each admitted time. On the unit
circle, compared geodesic length with the shorter arc length at 0, π/2, π,
π + 0.01 and 2π. Equality holds at the first three times, including π.

Not stated here: the characterization of the cut point, which is asked
separately. The fiberwise version and the exponential-map application
are consequences and the upper semicontinuity example is background.
-/

namespace OMA.S_mo_498715

open Bundle Manifold
open scoped Bundle ContDiff ENNReal Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- Unit vectors in the tangent bundle, with its induced topology. -/
abbrev UnitTangentBundle :=
  {v : TangentBundle 𝓘(ℝ, E) M // ‖v.2‖ = 1}

/-- A unit-speed geodesic is smooth and locally distance preserving. -/
def IsUnitSpeedGeodesicOn (γ : ℝ → M) (D : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ D ∧
    ∀ r ∈ D, ∃ U : Set ℝ, IsOpen U ∧ r ∈ U ∧ U ⊆ D ∧
      ∀ s ∈ U, ∀ t ∈ U, edist (γ s) (γ t) = edist s t

/-- The supremum over times in the forward maximal domain at which the
geodesic segment from time zero minimizes length. -/
noncomputable def cutTime (v : UnitTangentBundle (E := E) (M := M)) : ℝ≥0∞ :=
  sSup {r | ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t ∧
    ∃ (a b : ℝ) (γ : ℝ → M), a < 0 ∧ t < b ∧
      IsUnitSpeedGeodesicOn (E := E) γ (Set.Ioo a b) ∧
      (⟨γ 0, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1⟩ : TangentBundle 𝓘(ℝ, E) M) = v.1 ∧
      pathELength 𝓘(ℝ, E) γ 0 t = edist (γ 0) (γ t)}

theorem main :
    ∀ [FiniteDimensional ℝ E] [SecondCountableTopology M]
      [IsManifold 𝓘(ℝ, E) ∞ M]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
      [IsRiemannianManifold 𝓘(ℝ, E) M],
      LowerSemicontinuous (cutTime (E := E) (M := M)) := by
  sorry

end OMA.S_mo_498715
