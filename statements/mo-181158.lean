import Mathlib

/-!
# The Klee trick for subsets of three-dimensional Euclidean space

Source: https://mathoverflow.net/questions/181158/the-klee-trick-for-subsets-of-mathbbr3
Question by Neil Hoffman. Lean translation by @ordinarybob.

The question asks whether some metric space embeddable in ℝ³ has Klee dimension 5
when its initial ambient dimension is 3. Any such space is homeomorphic to its
image, so we represent it by a subset K of ℝ³ with the subspace topology. The two
embeddings of K and the two subsequent embeddings of ℝ³ are independently
quantified. The ambient homeomorphism must carry one image set onto the other.

The minimum is taken over ambient dimensions m ≥ 3, the dimensions admitting an
embedding of ℝ³. The author's example for the circle and clarification for the
unit interval use this convention.
-/

namespace OMA.S_mo_181158

/-- Euclidean coordinates with the finite product topology. -/
abbrev Coord (n : ℕ) := Fin n → ℝ

/-- Ambient equivalence in dimension m for all pairs of composed embeddings. -/
def ambientEquivalence (K : Set (Coord 3)) (m : ℕ) : Prop :=
  ∀ (f₁ f₂ : K → Coord 3), Topology.IsEmbedding f₁ → Topology.IsEmbedding f₂ →
  ∀ (g₁ g₂ : Coord 3 → Coord m), Topology.IsEmbedding g₁ → Topology.IsEmbedding g₂ →
    ∃ h : Coord m ≃ₜ Coord m,
      h '' Set.range (g₁ ∘ f₁) = Set.range (g₂ ∘ f₂)

/-- Does a space embeddable in ℝ³ have least such ambient dimension exactly five? -/
theorem main :
    ∃ K : Set (Coord 3), IsLeast {m : ℕ | 3 ≤ m ∧ ambientEquivalence K m} 5 := by
  sorry

end OMA.S_mo_181158
