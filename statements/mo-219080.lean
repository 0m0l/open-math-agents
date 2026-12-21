import Mathlib

open scoped ContDiff

/-!
# Geometric argument for "easy" part of Jordan-Brouwer separation theorem without local flatness

Source: https://mathoverflow.net/questions/219080
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source states the Jordan-Brouwer separation
  theorem: for an `n`-dimensional compact connected
  topological submanifold `M^n` of `ℝ^{n+1}`, the
  complement `ℝ^{n+1} \ M^n` has two connected
  components (immediate from Alexander duality), and
  then asks for a geometric proof of the "at most two
  components" step without assuming local flatness
  (Questions 1-2 concern flattening neighbourhoods).
  The main statement below is the separation conclusion
  itself, exactly as stated in the source's first
  paragraph; the geometric-argument questions are not
  asserted as universal claims.
* Encoding: every hypothesis is genuine Mathlib data
  with no intended-reading fields: `M` is a topological
  `n`-manifold (`IsManifold` of class `0`), compact and
  connected, `e : M → EuclideanSpace ℝ (Fin (n + 1))`
  is a genuine topological embedding, and the conclusion
  counts connected components of the complement
  subtype via `ConnectedComponents` and `Nat.card`.
  Mathlib has manifolds, embeddings and connected
  components, but no Alexander duality and no
  Jordan-Brouwer separation theorem for embedded
  topological manifolds in general dimension
  (scratch-verified names below), so no proof is
  available here.
-/

namespace OMA.S_mo_219080

/-- Jordan data: a topological `n`-manifold `M` embedded
in `ℝ^{n+1}`. -/
structure JordanData (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) 0 M] where
  /-- The embedding of `M` into `ℝ^{n+1}`. -/
  e : M → EuclideanSpace ℝ (Fin (n + 1))
  /-- `e` is a topological embedding. -/
  isEmbeddingE : Topology.IsEmbedding e

/-- Jordan-Brouwer separation: the complement of a
compact connected topological `n`-submanifold of
`ℝ^{n+1}` has exactly two connected components. -/
theorem main :
    ∀ (n : ℕ) {M : Type} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) 0 M]
      [CompactSpace M] [ConnectedSpace M] (D : JordanData n M),
      Nat.card (ConnectedComponents (↥(Set.univ \ Set.range D.e))) = 2 := by
  sorry

end OMA.S_mo_219080
