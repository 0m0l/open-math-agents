import Mathlib.Topology.Homotopy.Equiv

/-!
# Stabilization by ℝ preserves homotopy type

Source: https://mathoverflow.net/questions/430184

We formalize the topological stabilization invariance underlying the comment on
`M × ℝ ≅ N × ℝ`: for any topological spaces `M` and `N`, if `M × ℝ` and `N × ℝ`
are homeomorphic, then `M` and `N` are homotopy equivalent.
-/

namespace OMA.S_mo_430184

theorem main :
    ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N],
      Nonempty (M × ℝ ≃ₜ N × ℝ) → Nonempty (ContinuousMap.HomotopyEquiv M N) := by
  sorry

end OMA.S_mo_430184
