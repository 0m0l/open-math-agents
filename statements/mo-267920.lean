import Mathlib

/-!
# The Kuratowski embedding is an isometry

Source: https://mathoverflow.net/questions/267920
Credit: @vince-gonzalez

The post takes a manifold embedded in the dual of a Banach space and asks whether, near each point,
finitely many of the functionals already give a homeomorphism onto their image.

Formalized here is the archetype of the embedding the post starts from: every separable metric
space embeds isometrically into the space of bounded sequences, by evaluating a countable family of
functions. That is how a space is placed inside an infinite-dimensional space to begin with, and the
post's question is whether finitely many coordinates of such an embedding suffice locally.

NOT captured: manifolds and their smooth or complex structure, duals of Banach spaces, weak
continuity and holomorphy, the reduction to `n` functionals near a point, and the post's two
questions.
-/

namespace OMA.S_mo_267920

theorem main : ∀ (α : Type) [MetricSpace α] [TopologicalSpace.SeparableSpace α],
    Isometry (kuratowskiEmbedding α) := by
  sorry

end OMA.S_mo_267920
