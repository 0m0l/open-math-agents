import OMAReductions.R_mo_187583_R1

/-!
Split `mo-187583.R1.H2` into:
- `H1`: connected manifolds (`ConnectedSpace M`).
- `H2`: disconnected manifolds (`¬ ConnectedSpace M`).
-/

namespace OMA.R_mo_187583_R1_H2_R1

open Set OMA.S_mo_187583
open scoped ContDiff Manifold

/-- Connected manifolds with no shared positive transversal. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    ConnectedSpace M → PositiveCharts M →
    ∀ p : Conormals M, PlaneField p →
    (¬ ∃ (q : Conormals M) (V : M → E → E), PlaneField q ∧ Foliated q ∧
      (∀ a, ContDiffOn ℝ ∞ (V a) (chartAt E a).target) ∧
      (∀ a b x : M, x ∈ (chartAt E a).source → x ∈ (chartAt E b).source →
        fderiv ℝ (fun y => chartAt E b ((chartAt E a).symm y)) (chartAt E a x)
          (V a (chartAt E a x)) = V b (chartAt E b x)) ∧
      (∀ a y, y ∈ (chartAt E a).target → 0 < p a y (V a y) ∧ 0 < q a y (V a y))) →
    ∃ K : unitInterval → Conormals M, ContinuousFamily K ∧ K 0 = p ∧ Foliated (K 1)

/-- Disconnected manifolds with no shared positive transversal. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    ¬ ConnectedSpace M → PositiveCharts M →
    ∀ p : Conormals M, PlaneField p →
    (¬ ∃ (q : Conormals M) (V : M → E → E), PlaneField q ∧ Foliated q ∧
      (∀ a, ContDiffOn ℝ ∞ (V a) (chartAt E a).target) ∧
      (∀ a b x : M, x ∈ (chartAt E a).source → x ∈ (chartAt E b).source →
        fderiv ℝ (fun y => chartAt E b ((chartAt E a).symm y)) (chartAt E a x)
          (V a (chartAt E a x)) = V b (chartAt E b x)) ∧
      (∀ a y, y ∈ (chartAt E a).target → 0 < p a y (V a y) ∧ 0 < q a y (V a y))) →
    ∃ K : unitInterval → Conormals M, ContinuousFamily K ∧ K 0 = p ∧ Foliated (K 1)

theorem main : H1 → H2 → OMA.R_mo_187583_R1.H2 := by
  classical
  intro h1 h2 M _ _ _ _ _ hor p hp hnot
  by_cases hc : ConnectedSpace M
  · exact h1 M hc hor p hp hnot
  · exact h2 M hc hor p hp hnot

end OMA.R_mo_187583_R1_H2_R1
