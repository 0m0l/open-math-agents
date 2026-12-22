import Mathlib

/-!
# Homotopy equivalent cartesian product of closed manifold

Source: https://mathoverflow.net/questions/400742 (Paris, 31 July 2021)
Credit: @sobrien032

Question (MathOverflow 400742, Paris, 31 July 2021):
"I have four connected closed orientable manifolds $M,N,S,S'$ such that $S$ and $S'$ are homotopy
equivalent and $M\times S$ is homotopy equivalent to $N\times S'$.
Under these conditions, it seems to me that $M$ has to be homotopy equivalent to $N$. Am I wrong ?"

`main` states the affirmative answer to the claimed implication (that `M` must be homotopy
equivalent to `N`). A disproof of `main` settles the question negatively.

Conventions and definitions:
* Manifolds are formalized in the standard smooth ($C^\infty$) category: a connected closed
  $n$-dimensional manifold is a topological space `M : Type` that is Hausdorff (`T2Space M`),
  second-countable (`SecondCountableTopology M`), compact (`CompactSpace M`), connected
  (`ConnectedSpace M`, which also entails nonemptiness in Mathlib), and a smooth ($C^\infty$)
  manifold without boundary modelled on `EuclideanSpace ℝ (Fin n)` (`ChartedSpace` and
  `IsManifold (𝓡 n) ∞ M`).
* Orientability (`IsOrientableSmoothManifold n M`): a smooth $n$-manifold without boundary `M` is
  orientable if there exists a covering subatlas `A` of its maximal $C^\infty$ atlas
  `(contDiffGroupoid ∞ (𝓡 n)).maximalAtlas M` such that every transition map `e.symm ≫ₕ e'`
  between charts `e, e' ∈ A` has strictly positive Jacobian determinant at every point of its
  open domain `(e.symm ≫ₕ e').source`.
* Homotopy equivalence is Mathlib's `Nonempty (X ≃ₕ Y)` (`ContinuousMap.HomotopyEquiv`).
* The dimensions `nM, nN, nS, nS' : ℕ` of the four manifolds are quantified independently, matching
  the question without assuming equal dimensions in advance.
* Quantifying `M, N, S, S'` over `Type` (`Type 0`) loses no generality because every
  second-countable manifold has cardinality at most the continuum.
* Nothing mathematical from the question was dropped; the introductory remark and the post-answer
  edit thanking skupers are omitted.
-/

namespace OMA.S_mo_400742

open scoped Manifold ContDiff ContinuousMap

/-- A smooth `n`-dimensional manifold without boundary is orientable if it admits a covering
subatlas of its maximal `C^∞` atlas whose transition maps all have strictly positive Jacobian
determinant at every point of their domain. -/
def IsOrientableSmoothManifold (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] : Prop :=
  ∃ A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
    A ⊆ (contDiffGroupoid ∞ (𝓡 n)).maximalAtlas M ∧
    (∀ x : M, ∃ e ∈ A, x ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ (e.symm ≫ₕ e').source,
      0 < LinearMap.det (fderiv ℝ (e.symm ≫ₕ e') x).toLinearMap

/-- If `M, N, S, S'` are connected closed orientable smooth manifolds such that `S` is homotopy
equivalent to `S'` and `M × S` is homotopy equivalent to `N × S'`, then `M` is homotopy equivalent
to `N`. -/
theorem main :
    ∀ (nM nN nS nS' : ℕ) (M N S S' : Type)
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin nM)) M] [IsManifold (𝓡 nM) ∞ M]
      [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
      [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin nN)) N] [IsManifold (𝓡 nN) ∞ N]
      [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
      [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin nS)) S] [IsManifold (𝓡 nS) ∞ S]
      [TopologicalSpace S'] [T2Space S'] [SecondCountableTopology S'] [CompactSpace S']
      [ConnectedSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin nS')) S'] [IsManifold (𝓡 nS') ∞ S'],
      IsOrientableSmoothManifold nM M →
      IsOrientableSmoothManifold nN N →
      IsOrientableSmoothManifold nS S →
      IsOrientableSmoothManifold nS' S' →
      Nonempty (S ≃ₕ S') →
      Nonempty ((M × S) ≃ₕ (N × S')) →
      Nonempty (M ≃ₕ N) := by
  sorry

end OMA.S_mo_400742
