import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1

/-! Split on the first present small prime after three. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → ¬ 5 ∣ n → 7 ∣ n → (11 ∣ n ∨ 13 ∣ n ∨ 17 ∣ n) → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → ¬ 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → ¬ 17 ∣ n → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → ¬ 5 ∣ n → ¬ 7 ∣ n → 11 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n hn ho ha hp h3 hc h9 hsmall
  by_cases h5 : 5 ∣ n
  · exact h₁ n hn ho ha hp h3 hc h9 h5
  · by_cases h7 : 7 ∣ n
    · by_cases h : 11 ∣ n ∨ 13 ∣ n ∨ 17 ∣ n
      · exact h₂ n hn ho ha hp h3 hc h9 h5 h7 h
      · exact h₃ n hn ho ha hp h3 hc h9 h5 h7
          (fun x => h (Or.inl x)) (fun x => h (Or.inr (Or.inl x)))
          (fun x => h (Or.inr (Or.inr x)))
    · have h11 := (hsmall.resolve_left h5).resolve_left h7
      exact h₄ n hn ho ha hp h3 hc h9 h5 h7 h11

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1
