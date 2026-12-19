import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Which jumps can the cohomology of a differential graded bundle encode?

Source: https://mathoverflow.net/questions/512332
Credit: @samuelkahessay

The question requests other geometric situations in which passing from
a vector bundle to a differential graded vector bundle solves a problem.
Here is one such problem with a classification: encode a prescribed
nested family of closed jump loci by the dimensions of a family of
vector spaces on a smooth real manifold.

Take a complex of trivial bundles in degrees 0 and 1, with differential
D and all remaining terms zero. Smoothness is smoothness of the map
into the vector space of linear maps. Degree-zero cohomology at x is
exactly the kernel of D(x). We classify every dimension function one
can realize this way at fixed rank n: the upper semicontinuous functions
bounded by n. In particular, an arbitrary closed non-open subset can be
the locus where a line survives in degree zero. We also show why this is
genuinely beyond ordinary bundles: the resulting spaces are not even
locally isomorphic as vector spaces, a necessary condition for local
triviality. The statement concerns fibre cohomology, not the cohomology
of a complex of global sections.
-/

namespace OMA.S_mo_512332

open Module Set Filter Topology
open scoped Manifold ContDiff

abbrev EndSpace (n : ℕ) := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)

abbrev Hzero {n : ℕ} (D : EndSpace n) := LinearMap.ker D.toLinearMap

theorem main : ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M],
    (∀ (n : ℕ) (k : M → ℕ),
      (∃ D : M → EndSpace n, ContMDiff I 𝓘(ℝ, EndSpace n) ∞ D ∧
        ∀ x, finrank ℝ (Hzero (D x)) = k x) ↔
      (∀ x, k x ≤ n) ∧ UpperSemicontinuous k) ∧
    (∀ C : Set M, IsClosed C → ¬ IsOpen C →
      ∃ D : M → EndSpace 1, ContMDiff I 𝓘(ℝ, EndSpace 1) ∞ D ∧
        (∀ x ∈ C, finrank ℝ (Hzero (D x)) = 1) ∧
        (∀ x ∉ C, finrank ℝ (Hzero (D x)) = 0) ∧
        ¬ (∀ x, ∀ᶠ y in 𝓝 x, Nonempty (Hzero (D y) ≃ₗ[ℝ] Hzero (D x)))) := by
  sorry

end OMA.S_mo_512332
