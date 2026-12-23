import Mathlib

open TopologicalSpace

namespace OMA.S_mo_270091

/-- The topology of pointwise convergence of the operators, restricted to the subgroup. -/
abbrev strongTopology {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℂ V]
    (A : Subgroup (V ≃L[ℂ] V)) : TopologicalSpace A :=
  TopologicalSpace.induced (fun T : A => fun v : V => (T : V ≃L[ℂ] V) v) inferInstance

/-- MathOverflow 270091. Does every infinite-dimensional separable
Hausdorff complex topological vector space admit a commutative group of
continuous linear operators, discrete in the strong operator topology,
with an orbit whose complex span is dense? -/
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [SeparableSpace V],
      ¬ FiniteDimensional ℂ V →
      ∃ A : Subgroup (V ≃L[ℂ] V),
        (∀ S T : A, S * T = T * S) ∧
        @DiscreteTopology A (strongTopology A) ∧
        ∃ v : V, Dense (Submodule.span ℂ (Set.range fun T : A => (T : V ≃L[ℂ] V) v) : Set V) := by
  sorry

end OMA.S_mo_270091
