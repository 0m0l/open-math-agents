-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2208_07418

/-!
# Structural Word-Class Split for Identities with Coefficients in PSO(2r) (arXiv:2208.07418)

Reduction of `OMA.S_arxiv_2208_07418.main` (non-constancy of word maps with coefficients in
`PSO(2r) = SO(2r) / Z(SO(2r))` for all `r ≥ 4` and all `d : ℕ`).

We split words `w : Monoid.Coprod (PSO r) (FreeGroup (Fin d))` outside `Set.range Monoid.Coprod.inl`
into two complementary infinite families:
* `H1`: non-constancy of `wordMap w` across three resolved infinite families (for all `r ≥ 4` and
  all `d : ℕ`):
  1. Pure (coefficient-free) words of arbitrary length in `Set.range Monoid.Coprod.inr`;
  2. Arbitrary-coefficient 1-letter words `inl g₀ * inr (mk [(i, b)]) * inl g₁`;
  3. Arbitrary-coefficient 2-letter words
     `inl g₀ * inr (mk [(i, b₁)]) * inl g₁ * inr (mk [(j, b₂)]) * inl g₂`.
* `H2`: non-constancy of `wordMap w` on the complement (words with coefficients and at least 3
  variable occurrences, the genuine open core).
-/

namespace OMA.R_arxiv_2208_07418_R1

open OMA.S_arxiv_2208_07418 (PSO wordMap)

/-- Non-constancy of `wordMap w` for all `r ≥ 4`, all `d : ℕ`, and all non-constant words `w` that
are either pure (coefficient-free) words of arbitrary length, arbitrary-coefficient 1-letter words,
or arbitrary-coefficient 2-letter words. -/
def H1 : Prop :=
  ∀ (r d : ℕ), 4 ≤ r → ∀ w : Monoid.Coprod (PSO r) (FreeGroup (Fin d)),
    w ∉ Set.range (Monoid.Coprod.inl : PSO r →* Monoid.Coprod (PSO r) (FreeGroup (Fin d))) →
    (w ∈ Set.range
        (Monoid.Coprod.inr : FreeGroup (Fin d) →* Monoid.Coprod (PSO r) (FreeGroup (Fin d))) ∨
      (∃ (g₀ g₁ : PSO r) (i : Fin d) (b : Bool),
        w = Monoid.Coprod.inl g₀ * Monoid.Coprod.inr (FreeGroup.mk [(i, b)]) *
          Monoid.Coprod.inl g₁) ∨
      (∃ (g₀ g₁ g₂ : PSO r) (i j : Fin d) (b₁ b₂ : Bool),
        w = Monoid.Coprod.inl g₀ * Monoid.Coprod.inr (FreeGroup.mk [(i, b₁)]) *
          Monoid.Coprod.inl g₁ * Monoid.Coprod.inr (FreeGroup.mk [(j, b₂)]) *
          Monoid.Coprod.inl g₂)) →
    ∃ x y : Fin d → PSO r, wordMap w x ≠ wordMap w y

/-- Non-constancy of `wordMap w` for all `r ≥ 4`, all `d : ℕ`, and all non-constant words `w`
outside the pure, 1-letter, and 2-letter classes (words with coefficients and at least 3 variable
occurrences). -/
def H2 : Prop :=
  ∀ (r d : ℕ), 4 ≤ r → ∀ w : Monoid.Coprod (PSO r) (FreeGroup (Fin d)),
    w ∉ Set.range (Monoid.Coprod.inl : PSO r →* Monoid.Coprod (PSO r) (FreeGroup (Fin d))) →
    ¬ (w ∈ Set.range
          (Monoid.Coprod.inr : FreeGroup (Fin d) →* Monoid.Coprod (PSO r) (FreeGroup (Fin d))) ∨
        (∃ (g₀ g₁ : PSO r) (i : Fin d) (b : Bool),
          w = Monoid.Coprod.inl g₀ * Monoid.Coprod.inr (FreeGroup.mk [(i, b)]) *
            Monoid.Coprod.inl g₁) ∨
        (∃ (g₀ g₁ g₂ : PSO r) (i j : Fin d) (b₁ b₂ : Bool),
          w = Monoid.Coprod.inl g₀ * Monoid.Coprod.inr (FreeGroup.mk [(i, b₁)]) *
            Monoid.Coprod.inl g₁ * Monoid.Coprod.inr (FreeGroup.mk [(j, b₂)]) *
            Monoid.Coprod.inl g₂)) →
    ∃ x y : Fin d → PSO r, wordMap w x ≠ wordMap w y

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_07418.main := by
  intro h1 h2 r d hr w hw
  by_cases hcls :
      w ∈ Set.range
        (Monoid.Coprod.inr : FreeGroup (Fin d) →* Monoid.Coprod (PSO r) (FreeGroup (Fin d))) ∨
      (∃ (g₀ g₁ : PSO r) (i : Fin d) (b : Bool),
        w = Monoid.Coprod.inl g₀ * Monoid.Coprod.inr (FreeGroup.mk [(i, b)]) *
          Monoid.Coprod.inl g₁) ∨
      (∃ (g₀ g₁ g₂ : PSO r) (i j : Fin d) (b₁ b₂ : Bool),
        w = Monoid.Coprod.inl g₀ * Monoid.Coprod.inr (FreeGroup.mk [(i, b₁)]) *
          Monoid.Coprod.inl g₁ * Monoid.Coprod.inr (FreeGroup.mk [(j, b₂)]) *
          Monoid.Coprod.inl g₂)
  · exact h1 r d hr w hw hcls
  · exact h2 r d hr w hw hcls

end OMA.R_arxiv_2208_07418_R1
