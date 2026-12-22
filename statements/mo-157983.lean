import Mathlib

/-!
Source: https://mathoverflow.net/questions/157983
Credit: @kent234535

Scope: the first two questions and the smoothness implication in Question 3.
The compact product of two-element groups acts by coordinate sign changes
on the real Banach space ℓ¹. Finitely supported vectors give the dense
smooth semisimple subrepresentation. Its coordinate lines form an
algebraic direct sum, as expressed by the last four clauses. The open
subgroup fixed spaces of even the completed representation are finite
dimensional, since their supports lie in one common finite coordinate set.
Algebraic semisimplicity means the invariant-complement property, as in
the lecture notes cited in the original post.
-/

open scoped lp

namespace OMA.S_mo_157983

abbrev Sign := Multiplicative (ZMod 2)

instance : TopologicalSpace Sign := ⊥
instance : DiscreteTopology Sign := ⟨rfl⟩
instance : IsTopologicalGroup Sign where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

abbrev G := ℕ → Sign
abbrev V := ℓ¹(ℕ, ℝ)

theorem main :
    CompactSpace G ∧ IsTopologicalGroup G ∧ CompleteSpace V ∧
    ∃ (ρ : Representation ℝ G V) (D : Subrepresentation ρ),
      (∀ g, Isometry (ρ g)) ∧
      Dense (D : Set V) ∧
      (∀ v ∈ D, IsOpen {g : G | ρ g v = v}) ∧
      (∀ H : Subgroup G, IsOpen (H : Set G) →
        ∃ s : Finset ℕ, ∀ v : V, (∀ g ∈ H, ρ g v = v) → ∀ n ∉ s, v n = 0) ∧
      (¬ Representation.IsSemisimpleRepresentation ρ) ∧
      (∃ v : V, ¬ IsOpen {g : G | ρ g v = v}) ∧
      (∀ v ∈ D, ∃ s : Finset ℕ, v = ∑ i ∈ s, lp.single 1 i (v i)) ∧
      (∀ (i : ℕ) (a : ℝ), lp.single 1 i a ∈ D) ∧
      (∀ (g : G) (i : ℕ), ∃ a : ℝ,
        ∀ b : ℝ, ρ g (lp.single 1 i b) = lp.single 1 i (a * b)) ∧
      (∀ (s : Finset ℕ) (a : ℕ → ℝ), (∑ i ∈ s, lp.single 1 i (a i) : V) = 0 →
        ∀ i ∈ s, a i = 0) := by
  sorry

end OMA.S_mo_157983
