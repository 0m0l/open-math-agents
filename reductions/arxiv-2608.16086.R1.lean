-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2608_16086

open OMA.S_arxiv_2608_16086

namespace OMA.R_arxiv_2608_16086_R1

def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → a ≤ 2 → a < b → Nat.Coprime a b →
    ∀ r : ℕ, r ≤ (a - 1) * (b - 1) / 2 →
      ∃ j : ℕ → ℕ,
        (∀ v < a, 0 < j v) ∧
        (∑ v ∈ Finset.range a, j v) = a + b ∧
        (∀ i, 0 ≤ characterExponent a b j i) ∧
        ∀ k, sumCoeff a b r k = productCoeff a b j k

def H2 : Prop :=
  ∀ a b : ℕ, 3 ≤ a → a < b → Nat.Coprime a b →
    ∀ r : ℕ, r ≤ (a - 1) * (b - 1) / 2 →
      ∃ j : ℕ → ℕ,
        (∀ v < a, 0 < j v) ∧
        (∑ v ∈ Finset.range a, j v) = a + b ∧
        (∀ i, 0 ≤ characterExponent a b j i) ∧
        ∀ k, sumCoeff a b r k = productCoeff a b j k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_16086.main := by
  intro h1 h2 a b ha hab hcop r hr
  by_cases ha2 : a ≤ 2
  · exact h1 a b ha ha2 hab hcop r hr
  · exact h2 a b (by omega) hab hcop r hr

end OMA.R_arxiv_2608_16086_R1
