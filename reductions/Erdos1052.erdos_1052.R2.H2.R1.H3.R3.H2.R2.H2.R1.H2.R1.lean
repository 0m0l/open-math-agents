import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1
import Mathlib

/-! 4-way structural decomposition of Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2.H2.R1.H2 via unitary excess, maximal simple prime divisibility, and 2-adic valuation accounting. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 3 ∣ c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c → σ.factorization 3 < c.factorization 3 →
  ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
  let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → 3 ∉ S → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
  (2 * b ≤ u) →
  (if a % 2 = 1 then 1 + a.factorization 3 else 0) + σ.factorization 3 +
        (∑ q ∈ S, (1 + q).factorization 3) = c.factorization 3 →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ σ →
        (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 3 ∣ c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c → σ.factorization 3 < c.factorization 3 →
  ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
  let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → 3 ∉ S → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
  (∃ p ∈ S, (∀ q ∈ S, q ≤ p) ∧ ¬ p ∣ u) →
  (if a % 2 = 1 then 1 + a.factorization 3 else 0) + σ.factorization 3 +
        (∑ q ∈ S, (1 + q).factorization 3) = c.factorization 3 →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ σ →
        (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 3 ∣ c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c → σ.factorization 3 < c.factorization 3 →
  ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
  let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → 3 ∉ S → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
  (a + 1 < S.card + (S.filter (fun p => p % 4 = 3)).card + c.primeFactors.card) →
  (if a % 2 = 1 then 1 + a.factorization 3 else 0) + σ.factorization 3 +
        (∑ q ∈ S, (1 + q).factorization 3) = c.factorization 3 →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ σ →
        (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 3 ∣ c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c → σ.factorization 3 < c.factorization 3 →
  ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
  let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → 3 ∉ S → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
  (u < 2 * b) → (∀ p ∈ S, (∀ q ∈ S, q ≤ p) → p ∣ u) → (S.card + (S.filter (fun p => p % 4 = 3)).card + c.primeFactors.card ≤ a + 1) →
  (if a % 2 = 1 then 1 + a.factorization 3 else 0) + σ.factorization 3 +
        (∑ q ∈ S, (1 + q).factorization 3) = c.factorization 3 →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ σ →
        (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1.H2
  dsimp only at h1 h2 h3 h4 ⊢
  intro c hc
  specialize h1 c hc; specialize h2 c hc; specialize h3 c hc; specialize h4 c hc
  repeat (intro y; specialize h1 y; specialize h2 y; specialize h3 y; specialize h4 y)
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  obtain ⟨B3, hB3⟩ := h3
  obtain ⟨B4, hB4⟩ := h4
  refine ⟨max (max B1 B2) (max B3 B4), ?_⟩
  intro a S ha5 hS4 hm2 hm3 hSp heq
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  by_cases hc1 : (2 * b ≤ u)
  · have h := hB1 a S ha5 hS4 hm2 hm3 hSp heq hc1
    repeat (intro x; specialize h x)
    exact le_trans h (le_trans (le_max_left _ _) (le_max_left _ _))
  · by_cases hc2 : (∃ p ∈ S, (∀ q ∈ S, q ≤ p) ∧ ¬ p ∣ u)
    · have h := hB2 a S ha5 hS4 hm2 hm3 hSp heq hc2
      repeat (intro x; specialize h x)
      exact le_trans h (le_trans (le_max_right _ _) (le_max_left _ _))
    · by_cases hc3 : (a + 1 < S.card + (S.filter (fun p => p % 4 = 3)).card + c.primeFactors.card)
      · have h := hB3 a S ha5 hS4 hm2 hm3 hSp heq hc3
        repeat (intro x; specialize h x)
        exact le_trans h (le_trans (le_max_left _ _) (le_max_right _ _))
      · have h := hB4 a S ha5 hS4 hm2 hm3 hSp heq (Nat.lt_of_not_ge hc1) (fun p hp hmax => not_not.mp fun hnd => hc2 ⟨p, hp, hmax, hnd⟩) (Nat.not_lt.mp hc3)
        repeat (intro x; specialize h x)
        exact le_trans h (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H2_R1
