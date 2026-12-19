import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R4.H2.R3 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R4.H2
-- Credit: @Dolcruz

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R3

def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
    (S.card + u.factorization 2 ≤ a + 1) ∧
    (∀ p ∈ S, p ∣ u ∨ ∃ q ∈ S, q ≠ p ∧ p ∣ ordCompl[2] (1 + q))

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * L + u.factorization 2 ≤ a + 1 →
      S.card + u.factorization 2 ≤ a + 1 →
      (∀ p ∈ S, p ∣ u ∨ ∃ q ∈ S, q ≠ p ∧ p ∣ ordCompl[2] (1 + q)) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4.H2 := by
  intro h1 h2 c hc hc2
  rcases h2 c hc hc2 with ⟨L, hL⟩
  refine ⟨L, fun a S ha hScard hSsub hp heq f hf1 hf2 hval hbound => ?_⟩
  have ⟨hcard, hcov⟩ := h1 c a S hc ha hp heq hval
  exact hL a S ha hScard hSsub hp heq f hf1 hf2 hval hbound hcard hcov

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R3
