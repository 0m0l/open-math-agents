import Mathlib

/-!
# Homotopic submanifolds and immersed cobordism

Source: https://mathoverflow.net/questions/278101

We formalize the proposed unrestricted implication for immersed cobordism, with embedded
endpoints. Let two diffeomorphic submanifolds of a real manifold have inclusion maps joined
by a C¹ homotopy, with the second inclusion composed with the diffeomorphism. Must there
be an immersed manifold with boundary in the same ambient manifold, whose boundary image
is exactly the union of the two submanifolds?

We use their common parametrizing manifold as the source of both embeddings; the second
parametrization incorporates the diffeomorphism. An immersion is a C¹ map with injective
differential at every point. The cobordism has one more dimension than either endpoint.
There is no compactness or positive codimension assumption in the proposed implication.
Failure even for immersed cobordisms also rules out a general embedded implication.
-/

open scoped Manifold
open Set Topology

namespace OMA.S_mo_278101

/-- The model with boundary of dimension one greater than the dimension of E. -/
noncomputable abbrev cobordismModel (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (𝓘(ℝ, E)).prod (𝓡∂ 1)

/-- An immersed manifold with the specified boundary image in M. -/
def BoundsImmersed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] (s : Set M) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : SecondCountableTopology W)
    (_ : ChartedSpace (ModelProd E (EuclideanHalfSpace 1)) W)
    (_ : IsManifold (cobordismModel E) 1 W) (g : W → M),
    ContMDiff (cobordismModel E) (𝓘(ℝ, F)) 1 g ∧
    (∀ w, Function.Injective (mfderiv (cobordismModel E) (𝓘(ℝ, F)) g w)) ∧
    g '' (cobordismModel E).boundary W = s

/-- A C¹ embedding is an immersion which is a topological embedding. -/
def IsC1Embedding {E F A M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace A] [ChartedSpace E A] [TopologicalSpace M] [ChartedSpace F M]
    (f : A → M) : Prop :=
  IsEmbedding f ∧ ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) 1 f ∧
    ∀ a, Function.Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f a)

theorem main :
    ∀ {E F A M : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
      [ChartedSpace E A] [IsManifold (𝓘(ℝ, E)) 1 A]
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) 1 M]
      (e₀ e₁ : A → M),
      IsC1Embedding (E := E) (F := F) e₀ → IsC1Embedding (E := E) (F := F) e₁ →
      (∃ H : A × unitInterval → M,
        ContMDiff ((𝓘(ℝ, E)).prod (𝓡∂ 1)) (𝓘(ℝ, F)) 1 H ∧
        (∀ a, H (a, 0) = e₀ a) ∧ (∀ a, H (a, 1) = e₁ a)) →
      BoundsImmersed E (F := F) (range e₀ ∪ range e₁) := by
  sorry

end OMA.S_mo_278101
