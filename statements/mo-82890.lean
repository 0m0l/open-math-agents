import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Connected.Clopen

/-!
Source: https://mathoverflow.net/questions/82890
Credit: @Kay0k1

An orbit differential test for a given group G of global symplectomorphisms
of a connected manifold X. At each point x, seek a parameterized family of
elements of G whose evaluation at x, in local coordinates, has surjective
strict derivative at zero and starts at x. Only evaluation at x needs to
be regular. This weak regularity makes the test necessary as well as
sufficient, even for groups without a Lie group structure. In particular
one can try compositions of explicit symplectic flows for sufficiency.

G is supplied as an action: the result works for every action, so no
symplectic hypotheses on its elements enter the proof. Local charts are
given pointwise. The test concerns global maps, not local Darboux maps;
it does not assert the existence of a finite dimensional Lie subgroup.
-/

namespace OMA.S_mo_82890

open Filter Topology

theorem main :
    ∀ (X G E : Type) [TopologicalSpace X] [PreconnectedSpace X] [Group G] [MulAction G X]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (c : X → OpenPartialHomeomorph X E), (∀ x, x ∈ (c x).source) →
      ((∀ x y : X, ∃ g : G, g • x = y) ↔
        ∀ x : X, ∃ (g : E → G) (D : E →L[ℝ] E),
          g 0 • x = x ∧ (∀ᶠ t in 𝓝 0, g t • x ∈ (c x).source) ∧
          HasStrictFDerivAt (fun t => c x (g t • x)) D 0 ∧ D.range = ⊤) := by
  sorry

end OMA.S_mo_82890
