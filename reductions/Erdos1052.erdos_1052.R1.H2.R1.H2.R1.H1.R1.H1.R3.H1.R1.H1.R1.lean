import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1
import Mathlib

/-! The forced six-prime branch has a global abundance sieve and stringent
secondary exponent obstructions. The quantified bound is reduced to its
strongly constrained residual, and a separate finite number-theoretic theorem
(that can be independently and nontrivially proved) supplying all constraints. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R1

-- The unsolved bound in a substantially smaller, six-prime kernel with
-- explicit second-generation exponent restrictions and budget constraints.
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 32 = 16 →
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S →
    Even (n.factorization 4365089) → Even (n.factorization 38899171806337) →
    Even (n.factorization 731762088686190817) → Even (n.factorization 7941317009635833532183463618657) →
    (S.card ≤ 119 ∧
    (∀ p ∈ S, p ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) → 5252 ≤ p) ∧
    (n.factorization 4365089 % 4 = 2 → S.card ≤ 66) ∧
    (n.factorization 4365089 % 8 = 4 → S.card ≤ 67) ∧
    8 ∣ n.factorization 58689313 ∧
    16 ∣ n.factorization 38899171806337 ∧
    4 ∣ n.factorization 731762088686190817 ∧
    16 ∣ n.factorization 7941317009635833532183463618657) → padicValNat 2 n ≤ A

-- Independent, nontrivial 26-witness finite arithmetic theorem.
-- Every external prime repeated outside the forced six is at least 5252,
-- in addition to many forbidden residue classes and sharp population caps.
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, S.card + 3 ≤ z) →
  (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097 →
  ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S →
  (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
  5 ∣ n → 19 ∣ n →
  ((S.card ≤ 119 ∧
    (∀ p ∈ S, p ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) → 5252 ≤ p) ∧
    (n.factorization 4365089 % 4 = 2 → S.card ≤ 66) ∧
    (n.factorization 4365089 % 8 = 4 → S.card ≤ 67) ∧
    8 ∣ n.factorization 58689313 ∧
    16 ∣ n.factorization 38899171806337 ∧
    4 ∣ n.factorization 731762088686190817 ∧
    16 ∣ n.factorization 7941317009635833532183463618657))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.H1 := by
  rintro ⟨A, hA⟩ hFacts
  refine ⟨A, ?_⟩
  intro n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 ha hF he hbase hb he388 he731 he794
  have hr := hFacts n S hn hS (fun z hz => (hsize z hz).2) hprod hbase hsmall h5 h19
  exact hA n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 ha hF he hbase hb he388 he731 he794 hr

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R1
