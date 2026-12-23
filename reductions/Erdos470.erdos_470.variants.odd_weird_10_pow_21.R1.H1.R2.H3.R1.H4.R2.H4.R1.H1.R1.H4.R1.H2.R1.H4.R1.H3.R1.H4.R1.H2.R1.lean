import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → ¬ 7 ∣ n → n.factorization 3 = 6 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → ¬ 7 ∣ n → n.factorization 3 = 5 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → ¬ 7 ∣ n → n.factorization 3 = 4 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro h6 h5' h4 n hn ho ha hp h3 hc h5 hlo hhi hmod hn7
  by_cases he6 : n.factorization 3 = 6
  · exact h6 n hn ho ha hp h3 hc h5 hn7 he6
  by_cases he5 : n.factorization 3 = 5
  · exact h5' n hn ho ha hp h3 hc h5 hn7 he5
  have hne7 : n.factorization 3 ≠ 7 := fun he => hmod (by simp [he])
  exact h4 n hn ho ha hp h3 hc h5 hn7 (by omega)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
