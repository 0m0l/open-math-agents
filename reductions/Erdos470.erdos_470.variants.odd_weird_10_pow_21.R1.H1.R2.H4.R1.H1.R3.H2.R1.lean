import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3

/-! Separate the branch with exactly one factor of three and no other prime below thirteen. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n →
    (¬ 5 ∣ n ∧ ¬ 7 ∣ n ∧ ¬ 11 ∣ n) → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n →
    (5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3.H2 := by
  intro h₁ h₂ h₃ n hn ho ha hp h3 hc hhigh
  by_cases h9 : 9 ∣ n
  · exact h₃ n hn ho ha hp h3 hc h9 hhigh
  · by_cases hsmall : 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n
    · exact h₂ n hn ho ha hp h3 hc h9 hsmall
    · exact h₁ n hn ho ha hp h3 hc h9
        ⟨fun h => hsmall (Or.inl h), fun h => hsmall (Or.inr (Or.inl h)),
          fun h => hsmall (Or.inr (Or.inr h))⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1
