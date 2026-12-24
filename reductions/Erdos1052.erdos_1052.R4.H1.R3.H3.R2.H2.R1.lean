import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2

-- Reduction Erdos1052.erdos_1052.R4.H1.R3.H3.R2.H2.R1 of step Erdos1052.erdos_1052.R4.H1.R3.H3.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1

-- Count the distinct odd cofactors supplied by the eligible simple primes.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
    (S.image (fun p : ℕ => (1 + p) / 2 ^ (1 + p).factorization 2)).card ≤ A

-- Bound the multiplicity of primes of the form 2 ^ a * d - 1 for fixed odd d.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
    ∀ d : ℕ, (S.filter (fun p => (1 + p) / 2 ^ (1 + p).factorization 2 = d)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, fun n hn _ => ?_⟩
  let S := n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
  let oddPart := fun p : ℕ => (1 + p) / 2 ^ (1 + p).factorization 2
  calc
    S.card ≤ B * (S.image oddPart).card :=
      Finset.card_le_mul_card_image S B (fun d _ => hB n hn d)
    _ ≤ B * A := Nat.mul_le_mul_left B (hA n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1
