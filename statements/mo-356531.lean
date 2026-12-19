import Mathlib

/-!
# Closed subgroup (Cartan) theorem without transversality nor Lipschitz condition within Banach algebras

Source: https://mathoverflow.net/questions/356531
-/

namespace OMA.S_mo_356531

/-- The tangent space `L(G)` of a subgroup `G` of `Bˣ` at the identity `1`,
consisting of derivatives `γ'(0)` of curves `γ : ℝ → B` passing through `γ 0 = 1`
that remain in `G` on an open neighborhood `(-ε, ε)` of `0`. -/
def tangentSpace (B : Type) [NormedRing B] [NormedAlgebra ℝ B] (G : Subgroup Bˣ) : Set B :=
  {x : B | ∃ γ : ℝ → B, HasDerivAt γ x 0 ∧ γ 0 = 1 ∧
    ∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioo (-ε) ε, ∃ g ∈ G, (g : B) = γ t}

theorem main :
    ∀ (B : Type) [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
      (G : Subgroup Bˣ), IsClosed (G : Set Bˣ) →
      ∀ (I : Set ℝ), IsOpen I → (0 : ℝ) ∈ I → (∀ a ∈ I, ∀ b ∈ I, Set.Icc a b ⊆ I) →
      ∀ (m : ℝ → B), ContinuousOn m I → (∀ t ∈ I, m t ∈ tangentSpace B G) →
      ∃ s : ℝ → B,
        ((∀ t ∈ I, HasDerivAt s (m t * s t) t) ∧ s 0 = 1) ∧
        (∀ s' : ℝ → B, ((∀ t ∈ I, HasDerivAt s' (m t * s' t) t) ∧ s' 0 = 1) →
          ∀ t ∈ I, s' t = s t) ∧
        (∀ t ∈ I, ∃ g ∈ G, (g : B) = s t) := by
  sorry

end OMA.S_mo_356531