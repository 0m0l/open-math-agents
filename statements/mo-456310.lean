import Mathlib
/-! # Aspherical space whose fundamental group is subgroup of the Euclidean isometry group
Source: MathOverflow question 456310
Let M be a compact smooth n-manifold without boundary whose universal cover is Euclidean n-space.
A surjective covering map from Euclidean n-space expresses the universal cover hypothesis.
If the fundamental group at a chosen basepoint embeds into the group of all isometries of
Euclidean k-space for k < n, then the n-dimensional torus admits a finite-sheeted covering map onto M. -/
namespace OMA.S_mo_456310

theorem main :
    ∀ (n k : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
        ((⊤ : ENat) : WithTop ENat) M] (x : M),
      k < n →
      (∃ p : EuclideanSpace ℝ (Fin n) → M, IsCoveringMap p ∧ Function.Surjective p) →
      (∃ h : FundamentalGroup M x →*
        (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)), Function.Injective h) →
      ∃ q : UnitAddTorus (Fin n) → M,
        IsCoveringMap q ∧ Function.Surjective q ∧ ∀ y : M, Finite {t // q t = y} := by
  sorry

end OMA.S_mo_456310