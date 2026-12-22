import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
MO 407141: discreteness of the Hom term. For any compact source group X
and target complex torus Y (indeed any target with the indicated local
vector-space uniformization), every jointly continuous family of additive
maps is locally constant, and constant over a connected base. The map q
is the usual quotient by a lattice, open and injective on some small ball.
This applies to complex Jacobians and proves rigidity directly rather
than assuming continuity into a discrete Hom scheme. No generic vanishing
or assertion about the full Picard functor is made.
-/

namespace OMA.S_mo_407141

theorem main : ∀ (V X Y S : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [TopologicalSpace S] (q : V →+ Y) (r : ℝ), 0 < r → IsOpenMap q →
    Set.InjOn q (Metric.ball 0 (2*r)) →
    ∀ f : S → X →+ Y, Continuous (fun p : S × X => f p.1 p.2) →
      IsLocallyConstant f ∧ (PreconnectedSpace S → ∀ s t, f s = f t) := by
  sorry

end OMA.S_mo_407141
