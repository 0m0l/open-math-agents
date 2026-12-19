import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.CompactOpen

/-!
# Loop space generalization: mapping spaces from quotients and homotopy fixed points

Source: https://mathoverflow.net/questions/212249

We formalize the mapping-space homeomorphism `Map(BG, X) ≅ Map^G(EG, X)` from
the answer in the compact-open topology: for any locally compact topological
space `E` equipped with a continuous group action of `G` and any topological
space `X` (with trivial `G`-action), the space `C(E / G, X)` of continuous maps
from the orbit space `E / G` to `X` is homeomorphic to the subspace of
`G`-invariant continuous maps `{f : C(E, X) // ∀ (g : G) (e : E), f (g • e) = f e}`.
-/

namespace OMA.S_mo_212249

theorem main :
    ∀ (G E X : Type) [Group G] [TopologicalSpace E] [LocallyCompactSpace E]
      [MulAction G E] [ContinuousConstSMul G E] [TopologicalSpace X],
      Nonempty
        (C(MulAction.orbitRel.Quotient G E, X) ≃ₜ
          {f : C(E, X) // ∀ (g : G) (e : E), f (g • e) = f e}) := by
  sorry

end OMA.S_mo_212249
