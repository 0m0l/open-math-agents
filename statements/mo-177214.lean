import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Counterexample to the manifold assertion in the proposed argument.
Take the open manifold consisting of countably many copies of the real
line, the natural product bundle with discrete two-point fibre, and the
whole zeroth jet bundle as the open invariant relation. In fibre coordinates
both spaces of sections are exactly C(ℕ × ℝ, Bool) with compact-open
topology. The section is recovered by pairing the identity with the fibre
coordinate, and all such sections are locally constant in that coordinate.

Even at the constant false section there is no open chart into any
locally connected model space, in particular into a Fréchet space.
This addresses the question about the manifold argument, not whether
the inclusion can be proved a homotopy equivalence by other means.
-/

namespace OMA.S_mo_177214

theorem main :
    ∀ (U : Set C(ℕ × ℝ, Bool)), IsOpen U → ContinuousMap.const (ℕ × ℝ) false ∈ U →
      ∀ (E : Type) [TopologicalSpace E] [LocallyConnectedSpace E] (chart : U → E),
        ¬ Topology.IsOpenEmbedding chart := by
  sorry

end OMA.S_mo_177214
