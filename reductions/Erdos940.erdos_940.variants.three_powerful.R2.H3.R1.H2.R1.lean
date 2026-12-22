import OMAReductions.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1

-- Reduction Erdos940.erdos_940.variants.three_powerful.R2.H3.R1.H2.R1 of step Erdos940.erdos_940.variants.three_powerful.R2.H3.R1.H2
-- Credit: @Oceanswave

/-!
# Pure Diophantine `a^2 b^3`-Sum Tower Reduction of Erdős Problem 940 (`R2.H3.R1.H2.R1`)

Reduces `OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.H2` completely out of
`Multiset ℕ`, `S.card ≤ 3`, and `Nat.Full 2`: since every `a ^ 2 * b ^ 3` is `2`-full
(including `0 = 0 ^ 2 * 0 ^ 3`), every representation
`a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 + a₃ ^ 2 * b₃ ^ 3 = x` yields a `≤ 3`-element `Multiset` of
`2`-full summands, transferring both the hypothesis `¬ R (s * p ^ 2)` and the conclusion
`∃ e, R (s * (p ^ e) ^ 2)`.
-/

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1

def H1 : Prop :=
  (∀ s p : ℕ, Squarefree s → p.Prime → s % 8 = 7 → p % 8 = 1 →
    (∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ,
      a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 + a₃ ^ 2 * b₃ ^ 3 ≠ s * p ^ 2) →
    ∃ e a₁ b₁ a₂ b₂ a₃ b₃ : ℕ,
      a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 + a₃ ^ 2 * b₃ ^ 3 = s * (p ^ e) ^ 2) →
  (
    let R (x : ℕ) := ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ x = S.sum
    ∀ s p : ℕ, Squarefree s → p.Prime → s % 8 = 7 → p % 8 = 1 → ¬ R (s*p^2) →
      ∃ e : ℕ, R (s*(p^e)^2)
  )

def H2 : Prop :=
  ∀ s p : ℕ, Squarefree s → p.Prime → s % 8 = 7 → p % 8 = 1 →
    (∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ,
      a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 + a₃ ^ 2 * b₃ ^ 3 ≠ s * p ^ 2) →
    ∃ e a₁ b₁ a₂ b₂ a₃ b₃ : ℕ,
      a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 + a₃ ^ 2 * b₃ ^ 3 = s * (p ^ e) ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1
