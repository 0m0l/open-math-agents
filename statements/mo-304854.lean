import Mathlib

/-!
# Cofinality invariance and non-existence of linear pre-gaps in `𝒫(ω)/Fin`

Source: https://mathoverflow.net/questions/304854

The question asks about the separability of `(κ, 𝔠)`-gaps in `𝒫(ω)/Fin` for `ω₁ < κ < 𝔠` in
Kunen's model. As explained in the top comment, in Kunen's model there are no linear pre-gaps of
type `(ω₁, 𝔠)`, which implies there are no linear pre-gaps of type `(λ, 𝔠)` for any `λ ≥ ω₁`
(and vacuously all gaps of type `(λ, 𝔠)` are separated); moreover, separability of a linear
pre-gap is invariant under passing to cofinal subsequences on both sides.
-/

namespace OMA.S_mo_304854

/-- Almost inclusion `A ⊆* B` on subsets of `ℕ`: `A \ B` is finite. -/
def AlmostSubset (A B : Set ℕ) : Prop :=
  (A \ B).Finite

/-- Strict almost inclusion `A ⊂* B` on subsets of `ℕ`: `A ⊆* B` and `B \ A` is infinite. -/
def StrictAlmostSubset (A B : Set ℕ) : Prop :=
  AlmostSubset A B ∧ (B \ A).Infinite

/-- A linear `(I, J)`-pre-gap in `𝒫(ω)/Fin`: a strictly `⊂*`-increasing `I`-sequence `A` and
a strictly `⊂*`-decreasing `J`-sequence `B` with `A i ⊆* B j` for all `i, j`. -/
def IsPreGap {I J : Type} [LinearOrder I] [LinearOrder J]
    (A : I → Set ℕ) (B : J → Set ℕ) : Prop :=
  (∀ i₁ i₂ : I, i₁ < i₂ → StrictAlmostSubset (A i₁) (A i₂)) ∧
    (∀ j₁ j₂ : J, j₁ < j₂ → StrictAlmostSubset (B j₂) (B j₁)) ∧
    (∀ (i : I) (j : J), AlmostSubset (A i) (B j))

/-- A linear `(I, J)`-pre-gap `(A, B)` is separated if there exists `C ⊆ ℕ` with `A i ⊆* C ⊆* B j`
for all `i, j`. -/
def IsSeparated {I J : Type} (A : I → Set ℕ) (B : J → Set ℕ) : Prop :=
  ∃ C : Set ℕ, (∀ i : I, AlmostSubset (A i) C) ∧ (∀ j : J, AlmostSubset C (B j))

/-- Cofinality invariance of separability of linear pre-gaps in `𝒫(ω)/Fin`, together with
monotonicity of non-existence of linear pre-gaps along order embeddings. -/
theorem main :
    (∀ {I' I J' J : Type} [LinearOrder I'] [LinearOrder I] [LinearOrder J'] [LinearOrder J]
      (A : I → Set ℕ) (B : J → Set ℕ) (f : I' ↪o I) (g : J' ↪o J),
      (∀ i : I, ∃ i' : I', i ≤ f i') →
      (∀ j : J, ∃ j' : J', j ≤ g j') →
      IsPreGap A B →
        IsPreGap (A ∘ f) (B ∘ g) ∧ (IsSeparated A B ↔ IsSeparated (A ∘ f) (B ∘ g))) ∧
    (∀ {I₀ I J : Type} [LinearOrder I₀] [LinearOrder I] [LinearOrder J],
      Nonempty (I₀ ↪o I) →
      (¬ ∃ (A : I₀ → Set ℕ) (B : J → Set ℕ), IsPreGap A B) →
        (¬ ∃ (A : I → Set ℕ) (B : J → Set ℕ), IsPreGap A B) ∧
          ∀ (A : I → Set ℕ) (B : J → Set ℕ), IsPreGap A B → IsSeparated A B) := by
  sorry

end OMA.S_mo_304854
