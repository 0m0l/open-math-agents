import FormalConjectures.ErdosProblems.«329»

namespace OMA.R_Erdos329_erdos_329_variants_converse_implication_R2

open Erdos329

-- Credit: @bigdegenenergy.

/-- Complete an injective Sidon reduction modulo 13, without a density assumption. -/
def H1 : Prop :=
  ∀ A : Finset ℕ,
    Set.InjOn (fun a : ℕ => (a : ZMod 13)) (A : Set ℕ) →
    IsSidon ((fun a : ℕ => (a : ZMod 13)) '' (A : Set ℕ)) →
    ∃ D : Set ℕ, (A : Set ℕ) ⊆ D ∧ IsPerfectDifferenceSet D 13

/-- The density implication on the complementary class of finite Sidon sets. -/
def H2 : Prop :=
  (sSup {sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)} = 1) →
    ∀ A : Finset ℕ, IsSidon (A : Set ℕ) →
      (¬ Set.InjOn (fun a : ℕ => (a : ZMod 13)) (A : Set ℕ) ∨
        ¬ IsSidon ((fun a : ℕ => (a : ZMod 13)) '' (A : Set ℕ))) →
      ∃ (D : Set ℕ) (n : ℕ) (_ : n > 0), (A : Set ℕ) ⊆ D ∧ IsPerfectDifferenceSet D n

theorem main : H1 → H2 → type_of% @Erdos329.erdos_329.variants.converse_implication := by
  intro h₁ h₂ hd A hA
  by_cases hi : Set.InjOn (fun a : ℕ => (a : ZMod 13)) (A : Set ℕ)
  · by_cases hs : IsSidon ((fun a : ℕ => (a : ZMod 13)) '' (A : Set ℕ))
    · obtain ⟨D, hAD, hD⟩ := h₁ A hi hs
      exact ⟨D, 13, by norm_num, hAD, hD⟩
    · exact h₂ hd A hA (Or.inr hs)
  · exact h₂ hd A hA (Or.inl hi)

end OMA.R_Erdos329_erdos_329_variants_converse_implication_R2
