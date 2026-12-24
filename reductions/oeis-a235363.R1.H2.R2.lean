import OMAReductions.R_oeis_a235363_R1
import Mathlib

-- Reduction oeis-a235363.R1.H2.R2 of step oeis-a235363.R1.H2
-- Credit: @cristianuibar
-- Odd squarefree composite m = 2*n+1. H1: Korselt fails. H2: Korselt holds and
-- Giuga divisibility fails. H3: both hold. The first two are Giuga's lemmas;
-- H3 is the open core (no odd Carmichael-Giuga number).

namespace OMA.R_oeis_a235363_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
    ¬ (∀ p : ℕ, p.Prime → p ∣ (2 * n + 1) → (p - 1) ∣ (2 * n)) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ (2 * n + 1) → (p - 1) ∣ (2 * n)) →
    ¬ (∀ p : ℕ, p.Prime → p ∣ (2 * n + 1) → p ∣ ((2 * n + 1) / p - 1)) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ (2 * n + 1) → (p - 1) ∣ (2 * n)) →
    (∀ p : ℕ, p.Prime → p ∣ (2 * n + 1) → p ∣ ((2 * n + 1) / p - 1)) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a235363_R1.H2 := by
  intro h1 h2 h3 n hn hnp hsq
  by_cases hK : ∀ p : ℕ, p.Prime → p ∣ (2 * n + 1) → (p - 1) ∣ (2 * n)
  · by_cases hG : ∀ p : ℕ, p.Prime → p ∣ (2 * n + 1) → p ∣ ((2 * n + 1) / p - 1)
    · exact h3 n hn hnp hsq hK hG
    · exact h2 n hn hnp hsq hK hG
  · exact h1 n hn hnp hsq hK

end OMA.R_oeis_a235363_R1_H2_R2
