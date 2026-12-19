import Mathlib

/-!
# Existence of particular embeddings in euclidean spaces for non compact manifolds

Source: https://mathoverflow.net/questions/131802
Credit: @para1lel

The radius is uniform over the whole embedded manifold.
-/

namespace OMA.S_mo_131802

open CategoryTheory AlgebraicTopology
open scoped ContDiff Manifold

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Integral singular cohomology, obtained by applying Hom(−, ℤ) to singular chains. -/
noncomputable def integralCohomology (M : Type) [TopologicalSpace M] (k : ℕ) : AddCommGrpCat :=
  let Z := AddCommGrpCat.of ℤ
  let chains := ((singularChainComplexFunctor AddCommGrpCat).obj Z).obj (TopCat.of M)
  let dual := (preadditiveYoneda.obj Z).mapHomologicalComplex (ComplexShape.down ℕ).symm
  (dual.obj chains.op).homology k

theorem main : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Eucl n) M] [IsManifold 𝓘(ℝ, Eucl n) ∞ M] [NoncompactSpace M],
    (∀ k : ℕ, AddGroup.FG (integralCohomology M k)) →
    ∃ (N : ℕ) (ε : ℝ) (i : M → Eucl N), 0 < ε ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl N) ∞ i ∧ IsClosed (Set.range i) ∧
      ∀ x ∈ Set.range i, ∀ δ : ℝ, 0 < δ → δ < ε →
        IsConnected (Metric.ball x δ ∩ Set.range i) := by
  sorry

end OMA.S_mo_131802

