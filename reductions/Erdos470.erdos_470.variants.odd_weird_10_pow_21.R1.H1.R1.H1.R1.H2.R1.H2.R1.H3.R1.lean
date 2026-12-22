import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3
-- Credit: @minimumnz

/-! Split the case v₃(b) ≤ 1, 5 ∤ b, 7 ∣ b by divisibility of b by 11 and 13,
mirroring the sibling reduction H4.R1. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Finset ArithmeticFunction

/-- Neither 11 nor 13 divides b. -/
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → ¬ 5 ∣ b → 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b * q
    n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3 ^ u * 5 ^ v * 17 ^ w * 233 ^ x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2 * (n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2 * b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2 * g + 1) * (2 * L + 8 * g + 8) ≤ P →
    2 ≤ (b : ℤ) - P →
      (∀ y : ℤ, L ≤ y → y ≤ P - L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k - g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- 13 divides b and 11 does not. -/
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → ¬ 5 ∣ b → 7 ∣ b → ¬ 11 ∣ b → 13 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b * q
    n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3 ^ u * 5 ^ v * 17 ^ w * 233 ^ x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2 * (n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2 * b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2 * g + 1) * (2 * L + 8 * g + 8) ≤ P →
    2 ≤ (b : ℤ) - P →
      (∀ y : ℤ, L ≤ y → y ≤ P - L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k - g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- 11 divides b and 13 does not. -/
def H3 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → ¬ 5 ∣ b → 7 ∣ b → 11 ∣ b → ¬ 13 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b * q
    n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3 ^ u * 5 ^ v * 17 ^ w * 233 ^ x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2 * (n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2 * b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2 * g + 1) * (2 * L + 8 * g + 8) ≤ P →
    2 ≤ (b : ℤ) - P →
      (∀ y : ℤ, L ≤ y → y ≤ P - L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k - g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- Both 11 and 13 divide b. -/
def H4 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → ¬ 5 ∣ b → 7 ∣ b → 11 ∣ b → 13 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b * q
    n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3 ^ u * 5 ^ v * 17 ^ w * 233 ^ x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2 * (n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2 * b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2 * g + 1) * (2 * L + 8 * g + 8) ≤ P →
    2 ≤ (b : ℤ) - P →
      (∀ y : ℤ, L ≤ y → y ≤ P - L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k - g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 b q hv3 h5 h7
  by_cases h11 : 11 ∣ b
  · by_cases h13 : 13 ∣ b
    · exact h4 b q hv3 h5 h7 h11 h13
    · exact h3 b q hv3 h5 h7 h11 h13
  · by_cases h13 : 13 ∣ b
    · exact h2 b q hv3 h5 h7 h11 h13
    · exact h1 b q hv3 h5 h7 h11 h13

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
