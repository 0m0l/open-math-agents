import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    1 ≤ n.factorization 2 ∧ S ⊆ n.primeFactors.erase 2 ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1) ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1

def H2 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    p ∈ S → (∀ r ∈ S, p ≤ r) →
    p ≤ 526 * S.card * (S.card + 3) ∧
    ((n.primeFactors.erase 2).filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ n.factorization p ∧
    (∀ q ∈ (n.primeFactors \ S).erase 2, n.factorization q = 1)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) ∧
    (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3)

def H4 : Prop :=
  ∀ K p E : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    1 ≤ n.factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun r => r % 4 = 3 ∧ Odd (n.factorization r))).card ≤
      n.factorization 2 + 1 →
    p ≤ 526 * S.card * (S.card + 3) →
    ((n.primeFactors.erase 2).filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ n.factorization p →
    (∀ q ∈ (n.primeFactors \ S).erase 2, n.factorization q = 1) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) →
    (((n.primeFactors.erase 2).filter (fun r => r % 3 = 2 ∧ Odd (n.factorization r))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3) →
    ((n.primeFactors \ S).filter (fun q => ¬ p ∣ 1 + q ^ n.factorization q)).card ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H3 := by
  intro h1 h2 h3 h4 K p E hp
  obtain ⟨A, hA⟩ := h4 K p E hp
  refine ⟨A, ?_⟩
  intro n hn S hS hS2 hbad hK hpS hmin hpE
  obtain ⟨ha1, _, _, hcard4⟩ := h1 n hn S hS hS2
  obtain ⟨hpbd, hpsrc, hsimp⟩ := h2 n p hn S hS hS2 hbad hpS hmin
  obtain ⟨hferm, hmod3⟩ := h3 n hn ha1
  exact hA n hn S hS hS2 hbad hK hpS hmin hpE ha1 hcard4 hpbd hpsrc hsimp hferm hmod3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4
