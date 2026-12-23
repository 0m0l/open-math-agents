import Mathlib

/-!
# Manifold charts on the Grassmannian of closed subspaces

Source: https://mathoverflow.net/questions/421732

The question asks for a manifold structure on the full Grassmannian of a
real or complex Banach space. We use the gap topology, realized by the
Hausdorff distance between the closed unit balls of subspaces. The
subtype includes every norm-closed linear subspace, without a complementation
hypothesis.

We ask for a topological Banach manifold structure, expressed by an open
connected component with a Mathlib charted-space structure at every point.
The model Banach space may depend on the component. This convention includes
the isolated zero and whole subspaces, whose models can be zero-dimensional.
-/

namespace OMA.S_mo_421732

universe u

abbrev ClosedSubspace (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :=
  {S : Submodule 𝕜 X // IsClosed (S : Set X)}

def subspaceUnitBall {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (S : ClosedSubspace 𝕜 X) : TopologicalSpace.Closeds X :=
  ⟨(S.1 : Set X) ∩ Metric.closedBall 0 1, S.2.inter Metric.isClosed_closedBall⟩

noncomputable abbrev gapTopology (𝕜 : Type) [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : TopologicalSpace (ClosedSubspace 𝕜 X) :=
  TopologicalSpace.induced subspaceUnitBall inferInstance

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X],
      letI := gapTopology 𝕜 X
      ∀ S : ClosedSubspace 𝕜 X,
        IsOpen (connectedComponent S) ∧
        ∃ (E : Type u) (norm : NormedAddCommGroup E),
          letI := norm
          ∃ _ : NormedSpace 𝕜 E,
            CompleteSpace E ∧ Nonempty (ChartedSpace E (connectedComponent S)) := by
  sorry

end OMA.S_mo_421732
