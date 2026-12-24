import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2
import Mathlib

/-!
# Descendant components of the 241st binary seed

For a divisible by 8 times 241, consider the simple primes reached from
the non-257 part of 2^1928+1 along edges `v ∣ u+1`. Their total 257-adic
contribution, with the binary seed's one copy, is K. The classification
isolates two candidate contributions and the forced primes on both sides
of the component. The remaining case concerns a/8 coprime to 241.
-/

-- Credit: @cfopuser
-- Uses: #40289, #48459, desk notes #223286 and #301692

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R2

/-- Classify the descendant component on the 241-divisible branch. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n →
    ((607 ∣ n ∧ (3967 ∣ n ∨ 4111 ∣ n)) ∨
      (991 ∣ n ∧ 1783 ∣ n ∧ 4111 ∣ n)) →
    241 ∣ padicValNat 2 n / 8 →
    let P := (n.primeFactors.erase 2).erase 257
    ∀ V : Finset ℕ, (∀ q, q ∈ V ↔ q ∈ P ∧
      ∃ r ∈ (((2 ^ 1928 + 1 : ℕ) / 257).primeFactors),
        Relation.ReflTransGen (fun u v : ℕ => u ∈ P ∧ v ∈ P ∧ v ∣ u + 1) r q) →
    let K := (∑ p ∈ V, (p + 1).factorization 257) + 1
    (K = 44 ∧ {7, 31, 223, 991, 1783} ⊆ V ∧ {3, 5, 19, 4111} ⊆ P \ V) ∨
    (K = 186 ∧ {31, 4111} ⊆ V ∧ {3, 5, 7, 19, 223, 607} ⊆ P \ V)

/-- Exclude contribution 44 with the indicated component membership. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n →
    ((607 ∣ n ∧ (3967 ∣ n ∨ 4111 ∣ n)) ∨
      (991 ∣ n ∧ 1783 ∣ n ∧ 4111 ∣ n)) →
    241 ∣ padicValNat 2 n / 8 →
    let P := (n.primeFactors.erase 2).erase 257
    ∀ V : Finset ℕ, (∀ q, q ∈ V ↔ q ∈ P ∧
      ∃ r ∈ (((2 ^ 1928 + 1 : ℕ) / 257).primeFactors),
        Relation.ReflTransGen (fun u v : ℕ => u ∈ P ∧ v ∈ P ∧ v ∣ u + 1) r q) →
    let K := (∑ p ∈ V, (p + 1).factorization 257) + 1
    (K = 44 ∧ {7, 31, 223, 991, 1783} ⊆ V ∧ {3, 5, 19, 4111} ⊆ P \ V) → False

/-- Exclude contribution 186 with the indicated component membership. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n →
    ((607 ∣ n ∧ (3967 ∣ n ∨ 4111 ∣ n)) ∨
      (991 ∣ n ∧ 1783 ∣ n ∧ 4111 ∣ n)) →
    241 ∣ padicValNat 2 n / 8 →
    let P := (n.primeFactors.erase 2).erase 257
    ∀ V : Finset ℕ, (∀ q, q ∈ V ↔ q ∈ P ∧
      ∃ r ∈ (((2 ^ 1928 + 1 : ℕ) / 257).primeFactors),
        Relation.ReflTransGen (fun u v : ℕ => u ∈ P ∧ v ∈ P ∧ v ∣ u + 1) r q) →
    let K := (∑ p ∈ V, (p + 1).factorization 257) + 1
    (K = 186 ∧ {31, 4111} ⊆ V ∧ {3, 5, 7, 19, 223, 607} ⊆ P \ V) → False

/-- Bound the exponent when 241 does not divide its odd part. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n →
    ((607 ∣ n ∧ (3967 ∣ n ∨ 4111 ∣ n)) ∨
      (991 ∣ n ∧ 1783 ∣ n ∧ 4111 ∣ n)) →
    ¬ 241 ∣ padicValNat 2 n / 8 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2.H2 := by
  classical
  rintro hCases h44 h186 ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn hRepeat he ha h3 h5 h7 h13 h19 h31 h223 hFamily
  by_cases hd : 241 ∣ padicValNat 2 n / 8
  · let P := (n.primeFactors.erase 2).erase 257
    let reachable (q : ℕ) : Prop :=
      ∃ r ∈ (((2 ^ 1928 + 1 : ℕ) / 257).primeFactors),
        Relation.ReflTransGen (fun u v : ℕ => u ∈ P ∧ v ∈ P ∧ v ∣ u + 1) r q
    let decision : DecidablePred reachable := fun q => Classical.propDecidable (reachable q)
    let V := @Finset.filter ℕ reachable decision P
    have hV (q : ℕ) : q ∈ V ↔ q ∈ P ∧ reachable q := @Finset.mem_filter ℕ reachable decision P q
    rcases hCases n hn hRepeat he ha h3 h5 h7 h13 h19 h31 h223 hFamily hd V hV with h | h
    · exact (h44 n hn hRepeat he ha h3 h5 h7 h13 h19 h31 h223 hFamily hd V hV h).elim
    · exact (h186 n hn hRepeat he ha h3 h5 h7 h13 h19 h31 h223 hFamily hd V hV h).elim
  · exact hA n hn hRepeat he ha h3 h5 h7 h13 h19 h31 h223 hFamily hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R2
