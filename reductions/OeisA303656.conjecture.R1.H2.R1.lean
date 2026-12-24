import OMAReductions.R_OeisA303656_conjecture_R1
import Mathlib.NumberTheory.SumTwoSquares

/-!
Arithmetic reduction through Fermat's two-square criterion.
The remaining searches concern the two odd residue classes and the even inputs.
-/

-- Reduction OeisA303656.conjecture.R1.H2.R1
-- Credit: @John-A-McMahon

namespace OMA.R_OeisA303656_conjecture_R1_H2_R1

-- Fermat's two-square criterion, including the zero residual.
def H1 : Prop :=
  ∀ m : ℕ,
    (∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)) →
    ∃ a b : ℕ, m = a ^ 2 + b ^ 2

-- For n congruent to 1 modulo 4, the exponent of 3 is necessarily odd.
def H2 : Prop :=
  ∀ n : ℕ, 500 < n → n % 4 = 1 →
    ∃ c d : ℕ, 3 * 9 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 * 9 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 * 9 ^ c + 5 ^ d)))

-- For n congruent to 3 modulo 4, the exponent of 3 is necessarily even.
def H3 : Prop :=
  ∀ n : ℕ, 500 < n → n % 4 = 3 →
    ∃ c d : ℕ, 9 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (9 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (9 ^ c + 5 ^ d)))

-- For even n, either parity of the exponent of 3 is available.
def H4 : Prop :=
  ∀ n : ℕ, 500 < n → n % 2 = 0 →
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA303656_conjecture_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  by_cases hn1 : n % 4 = 1
  · obtain ⟨c, d, hle, hgood⟩ := h2 n hn hn1
    obtain ⟨a, b, hab⟩ := h1 _ hgood
    refine ⟨a, b, 2 * c + 1, d, ?_⟩
    have hp : (3 : ℕ) ^ (2 * c + 1) = 3 * 9 ^ c := by
      rw [pow_add, pow_mul]
      norm_num
      omega
    rw [hp]
    omega
  · by_cases hn3 : n % 4 = 3
    · obtain ⟨c, d, hle, hgood⟩ := h3 n hn hn3
      obtain ⟨a, b, hab⟩ := h1 _ hgood
      refine ⟨a, b, 2 * c, d, ?_⟩
      have hp : (3 : ℕ) ^ (2 * c) = 9 ^ c := by
        rw [pow_mul]
        norm_num
      rw [hp]
      omega
    · have hn2 : n % 2 = 0 := by omega
      obtain ⟨c, d, hle, hgood⟩ := h4 n hn hn2
      obtain ⟨a, b, hab⟩ := h1 _ hgood
      exact ⟨a, b, c, d, by omega⟩

end OMA.R_OeisA303656_conjecture_R1_H2_R1
