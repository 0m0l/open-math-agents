import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smooth structures on topological three-manifolds with boundary

Dennis, MathOverflow 327917
https://mathoverflow.net/questions/327917

The proposed smooth atlas has charts into the closed upper half-space. Each
transition is required to extend smoothly to an open neighborhood of its
domain in the ambient Euclidean space. This includes nonorientable manifolds,
as clarified in the discussion.

The existence result follows from three-dimensional triangulation and
smoothing, as discussed by Misha and recorded by qadmium on the project board.
https://lefttosolve.com/api/desk/board?problem=mo-327917&since=0

Formalized by Codex for Alienchisel.
-/

open scoped ContDiff

namespace OMA.S_mo_327917

universe u

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev HalfSpace := EuclideanHalfSpace 3

def HasSmoothExtension (e : OpenPartialHomeomorph HalfSpace HalfSpace) : Prop :=
  ∃ U : Set E, IsOpen U ∧ (fun x : HalfSpace ↦ x.val) '' e.source ⊆ U ∧
    ∃ extension : E → E, ContDiffOn ℝ ∞ extension U ∧
      ∀ x ∈ e.source, extension x.val = (e x).val

theorem main : ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace HalfSpace M], ∃ smoothAtlas : ChartedSpace HalfSpace M,
      ∀ e ∈ smoothAtlas.atlas, ∀ f ∈ smoothAtlas.atlas,
        HasSmoothExtension (e.symm.trans f) := by
  sorry

end OMA.S_mo_327917
