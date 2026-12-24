import Mathlib

/-!
# Non-diffeomorphic surface bundles over homeomorphic 4-manifolds

Source: https://mathoverflow.net/questions/373340
Credit: @para1lel

The question of user164740 asks whether a smooth surface bundle over one of two
homeomorphic closed simply connected smooth 4-manifolds can have a total space
that is not diffeomorphic to the total space of any smooth surface bundle over
the other.

The source leaves the fiber unqualified. We allow nonempty smooth
2-manifolds, using both Euclidean and half-space models to allow boundary.
Compactness is imposed on the two bases. The local trivializations preserve
the projection and are smooth in both directions. The total-space
diffeomorphism can be arbitrary.
-/

namespace OMA.S_mo_373340

open scoped ContDiff Manifold

/-- The local chart space for a real manifold of dimension `n`, allowing boundary when
`withBoundary` is true. -/
def ChartModel (n : ℕ) [NeZero n] (withBoundary : Bool) : Type :=
  if withBoundary then EuclideanHalfSpace n else EuclideanSpace ℝ (Fin n)

instance (n : ℕ) [NeZero n] (withBoundary : Bool) : TopologicalSpace (ChartModel n withBoundary) := by
  cases withBoundary
  · exact inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin n)))
  · exact inferInstanceAs (TopologicalSpace (EuclideanHalfSpace n))

/-- The Euclidean or half-space smooth model for the chosen chart space. -/
noncomputable def smoothModel (n : ℕ) [NeZero n] (withBoundary : Bool) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (ChartModel n withBoundary) :=
  match withBoundary with
  | false => 𝓡 n
  | true => 𝓡∂ n

/-- A Hausdorff second-countable real smooth manifold of dimension `n`. -/
structure SmoothManifold (n : ℕ) [NeZero n] (withBoundary : Bool) where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (ChartModel n withBoundary) carrier]
  [isManifold : IsManifold (smoothModel n withBoundary) ∞ carrier]
  [t2Space : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]

instance {n : ℕ} [NeZero n] {b : Bool} (M : SmoothManifold n b) : TopologicalSpace M.carrier := M.topology
instance {n : ℕ} [NeZero n] {b : Bool} (M : SmoothManifold n b) : ChartedSpace (ChartModel n b) M.carrier := M.chartedSpace
instance {n : ℕ} [NeZero n] {b : Bool} (M : SmoothManifold n b) : IsManifold (smoothModel n b) ∞ M.carrier := M.isManifold
instance {n : ℕ} [NeZero n] {b : Bool} (M : SmoothManifold n b) : T2Space M.carrier := M.t2Space
instance {n : ℕ} [NeZero n] {b : Bool} (M : SmoothManifold n b) : SecondCountableTopology M.carrier := M.secondCountable

instance {n : ℕ} [NeZero n] {withBoundary : Bool} :
    CoeSort (SmoothManifold n withBoundary) Type where
  coe M := M.carrier

/-- A smooth surface bundle has a fixed typical surface and a smooth local trivialization
over a neighborhood of each base point. -/
def IsSmoothSurfaceBundle {withBoundary : Bool} (B : SmoothManifold 4 false)
    (E : SmoothManifold 6 withBoundary) (p : E → B) : Prop :=
  Function.Surjective p ∧
    ∃ F : SmoothManifold 2 withBoundary,
      ∀ b : B, ∃ e : Bundle.Trivialization F p,
        b ∈ e.baseSet ∧
        ContMDiffOn (smoothModel 6 withBoundary)
          ((smoothModel 4 false).prod (smoothModel 2 withBoundary))
          ∞ e e.source ∧
        ContMDiffOn ((smoothModel 4 false).prod (smoothModel 2 withBoundary))
          (smoothModel 6 withBoundary)
          ∞ e.toOpenPartialHomeomorph.symm e.target

theorem main :
    ∃ M₁ M₂ : SmoothManifold 4 false,
      CompactSpace M₁ ∧ CompactSpace M₂ ∧
      SimplyConnectedSpace M₁ ∧ SimplyConnectedSpace M₂ ∧ Nonempty (M₁ ≃ₜ M₂) ∧
      ∃ (withBoundary₁ : Bool) (E₁ : SmoothManifold 6 withBoundary₁) (p₁ : E₁ → M₁),
        IsSmoothSurfaceBundle M₁ E₁ p₁ ∧
        ∀ (withBoundary₂ : Bool) (E₂ : SmoothManifold 6 withBoundary₂) (p₂ : E₂ → M₂),
          IsSmoothSurfaceBundle M₂ E₂ p₂ →
            ¬ Nonempty (Diffeomorph (smoothModel 6 withBoundary₁) (smoothModel 6 withBoundary₂)
              E₁ E₂ ∞) := by
  sorry

end OMA.S_mo_373340

