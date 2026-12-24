import Mathlib

/-!
# Proving that the boundary of domain does not contain line segments

Jaikrishnan asks whether the unique codimension-one piece of a finite disjoint
decomposition of the boundary of a bounded domain into connected real-analytic
submanifolds must be free of nondegenerate line segments.

The answer is negative. Willie Wong pointed out that the claim is false, and
fedja gave the disk-fiber example in the ensuing comments.
https://mathoverflow.net/questions/90966#comment233899_90966

The ambient space is `ℂ × ℝ`, identified with real three-space. The range of the
displayed parametrization is a connected real-analytic embedded surface:
`Manifold.IsSmoothEmbedding` at order `ω` uses a source model of real dimension
two, the product of the one-dimensional circle model and the real height model.
The two distinct poles give connected zero-dimensional analytic submanifolds
since each singleton can be translated to the origin in the ambient chart.
The surface and the two poles partition the frontier and the surface contains
the indicated segment with distinct endpoints.
-/

namespace OMA.S_mo_90966

open Set
open scoped ContDiff Manifold

/-- Heights at which the boundary circles have positive radius. -/
def heights : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-1) 1, isOpen_Ioo⟩

/-- The boundary circles, parametrized by a unit complex number and height. -/
noncomputable def surface (p : Circle × heights) : ℂ × ℝ :=
  ((1 - (p.2 : ℝ) ^ 2) • (1 + (p.1 : ℂ)), (p.2 : ℝ))

theorem main :
    ∃ D : Set (ℂ × ℝ),
      IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
      Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ω surface ∧
      IsConnected (range surface) ∧
      Disjoint (range surface) ({(0, -1), (0, 1)} : Set (ℂ × ℝ)) ∧
      frontier D = range surface ∪ ({(0, -1), (0, 1)} : Set (ℂ × ℝ)) ∧
      ((0, -(1 / 2)) : ℂ × ℝ) ≠ ((0, 1 / 2) : ℂ × ℝ) ∧
      segment ℝ ((0, -(1 / 2)) : ℂ × ℝ) ((0, 1 / 2) : ℂ × ℝ) ⊆ range surface := by
  sorry

end OMA.S_mo_90966
