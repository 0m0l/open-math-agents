import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1

/-! The Fermat-7 exponent bound splits according to whether 16381 is a simple prime divisor.
The two branches use independent bounds and share the Fermat-layer exclusions for 7 and Q2. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1

/-- Exponent bound when 16381 occurs to exponent one. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → 128 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2626 ≤ z) →
    padicValNat 2 n % 256 = 128 →
    16 ∣ n.factorization 59649589127497217 → 59649589127497217 ^ 16 ∣ n →
    n.factorization 59649589127497217 % 128 ≠ 64 → n.factorization 59649589127497217 % 256 ≠ 128 →
    8 ∣ n.factorization 5704689200685129054721 → 5704689200685129054721 ^ 8 ∣ n →
    n.factorization 5704689200685129054721 % 128 ≠ 64 → n.factorization 5704689200685129054721 % 256 ≠ 128 →
    3 ≤ S.card → S.card ≤ 11 → 8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    (¬ (16381 ∣ n ∧ ¬ 16381 ^ 2 ∣ n) → S.card ≤ 7) →
    (16381 ∣ n ∧ ¬ 16381 ^ 2 ∣ n) →
    ¬ 7 ∣ (padicValNat 2 n / 128) →
    n.factorization 5704689200685129054721 % 1024 ≠ 512 →
    padicValNat 2 n ≤ A

/-- Exponent bound when 16381 is absent or repeated. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → 128 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2626 ≤ z) →
    padicValNat 2 n % 256 = 128 →
    16 ∣ n.factorization 59649589127497217 → 59649589127497217 ^ 16 ∣ n →
    n.factorization 59649589127497217 % 128 ≠ 64 → n.factorization 59649589127497217 % 256 ≠ 128 →
    8 ∣ n.factorization 5704689200685129054721 → 5704689200685129054721 ^ 8 ∣ n →
    n.factorization 5704689200685129054721 % 128 ≠ 64 → n.factorization 5704689200685129054721 % 256 ≠ 128 →
    3 ≤ S.card → S.card ≤ 11 → 8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    (¬ (16381 ∣ n ∧ ¬ 16381 ^ 2 ∣ n) → S.card ≤ 7) →
    ¬ (16381 ∣ n ∧ ¬ 16381 ^ 2 ∣ n) →
    ¬ 7 ∣ (padicValNat 2 n / 128) →
    n.factorization 5704689200685129054721 % 1024 ≠ 512 →
    padicValNat 2 n ≤ A

/-- The two unconditional Fermat-layer exclusions. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ≤ S.card → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    ¬ 3967 ∣ n →
    128 ∣ padicValNat 2 n → padicValNat 2 n % 256 = 128 →
    59649589127497217 ^ 16 ∣ n → 5704689200685129054721 ^ 8 ∣ n →
    (¬ 7 ∣ padicValNat 2 n / 128) ∧ n.factorization 5704689200685129054721 % 1024 ≠ 512

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1.H2 := by
  intro hsimple hother hresidue
  obtain ⟨A1, hA1⟩ := hsimple
  obtain ⟨A2, hA2⟩ := hother
  refine ⟨max A1 A2, ?_⟩
  intro n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hU h16 h64 h31 hw h607 h223
    h3967 h48 hthick hS2 hS44 h128 hfloor hmod hq1a hq1b hq1c hq1d
    hq2a hq2b hq2c hq2d hS3 hS11 hd8191 hs8191 hS7 _hex
  obtain ⟨h7t, hq2l⟩ := hresidue n hn S hS hadm hcap hS3
    h3 h5 h7 h19 h31 h223 h607 hw h3967 h128 hmod hq1b hq2b
  by_cases hcase : (16381 ∣ n ∧ ¬ 16381 ^ 2 ∣ n)
  · exact (hA1 n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hU h16 h64 h31 hw h607 h223
      h3967 h48 hthick hS2 hS44 h128 hfloor hmod hq1a hq1b hq1c hq1d
      hq2a hq2b hq2c hq2d hS3 hS11 hd8191 hs8191 hS7 hcase h7t hq2l).trans (le_max_left _ _)
  · exact (hA2 n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hU h16 h64 h31 hw h607 h223
      h3967 h48 hthick hS2 hS44 h128 hfloor hmod hq1a hq1b hq1c hq1d
      hq2a hq2b hq2c hq2d hS3 hS11 hd8191 hs8191 hS7 hcase h7t hq2l).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1
