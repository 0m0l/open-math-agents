import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic

/-!
# Euclidean neighborhoods of embedded sphere products

MathOverflow question 397410
https://mathoverflow.net/questions/397410/embedding-with-vanishing-images-of-homotopy-groups
Credit: @deepqntm
-/

namespace OMA.S_mo_397410

private abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sphere := Metric.sphere (0 : Euclidean 3) 1
private abbrev SphereProduct := Sphere × Euclidean 2

/-- Is the image of every locally flat embedding of $S^2\times\mathbb R^2$
into itself that kills all higher homotopy groups contained in an open subset
homeomorphic to $\mathbb R^4$?

In this codimension-zero setting the embeddings are open by invariance of
domain. The vanishing condition is equivalent to null-homotopy, since the
inclusion of $S^2\times\{0\}$ is a homotopy equivalence. -/
theorem main :
    ∀ f : C(SphereProduct, SphereProduct), Topology.IsOpenEmbedding f →
      (∃ p : SphereProduct, f.Homotopic (ContinuousMap.const SphereProduct p)) →
      ∃ U : Set SphereProduct, IsOpen U ∧ Set.range f ⊆ U ∧ Nonempty (U ≃ₜ Euclidean 4) := by
  sorry

end OMA.S_mo_397410
