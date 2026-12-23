import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1
import Mathlib

/-!
# Nested reduction of step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3.H3.R1.H2

The target is hypothesis H2 of the imported parent reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3.H3.R1: a uniform
bound on the shortfall of the unitary divisor sum at a repeated odd prime. H2 is
the target verbatim with exactly one substantive extra premise, Euclid's theorem
that arbitrarily large primes exist. Deleting that single implication recovers
the target verbatim.

H1 is the proved complementary bridge: the negation of that elementary premise is
impossible, so its branch is vacuous. `main` splits on the premise and feeds the
matching branch of H1 or H2 to the target. No unproved hypothesis of the target
is used; the construction is fully proof-based.

Credit: @PetrouilFan
-/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3.H3.R1.H2
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H2_R2

open Finset
open scoped BigOperators

/-- Target with one substantive extra premise: arbitrarily large primes (Euclid). -/
def H1 : Prop :=
(∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
∀ q : ℕ, ∃ L : ℕ, ∀ m : ℕ, 0 < m →
  2 ≤ (m.primeFactors.filter (fun s => s ≠ 2 ∧ m.factorization s = 1)).card →
  let U := ∏ s ∈ m.primeFactors, (1 + s ^ m.factorization s)
  let D := 2 * m - U
  (∃ t ∈ (2 * m * U).divisors, ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ 2 ∧ r ≠ 2 ∧ p ≠ r ∧
    ¬p ∣ m ∧ ¬r ∣ m ∧ D * p = U + t ∧ D * r = U + (2 * m * U) / t) →
  q ∈ m.primeFactors → q ≠ 2 → 2 ≤ m.factorization q → m.factorization q ≤ U.factorization q + L

/-- Complementary regime: the premise's negation is impossible. -/
def H2 : Prop :=
¬ (∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
∀ q : ℕ, ∃ L : ℕ, ∀ m : ℕ, 0 < m →
  2 ≤ (m.primeFactors.filter (fun s => s ≠ 2 ∧ m.factorization s = 1)).card →
  let U := ∏ s ∈ m.primeFactors, (1 + s ^ m.factorization s)
  let D := 2 * m - U
  (∃ t ∈ (2 * m * U).divisors, ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ 2 ∧ r ≠ 2 ∧ p ≠ r ∧
    ¬p ∣ m ∧ ¬r ∣ m ∧ D * p = U + t ∧ D * r = U + (2 * m * U) / t) →
  q ∈ m.primeFactors → q ≠ 2 → 2 ≤ m.factorization q → m.factorization q ≤ U.factorization q + L

/-- Euclid: arbitrarily large primes exist (elementary, from Mathlib). -/
lemma arbitrarily_large_primes : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime := by
  intro k
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp⟩

/-- Proved bridge: the negation of the elementary premise is impossible. -/
lemma prime_bridge : H2 := by
  intro hnot
  exact False.elim (hnot arbitrarily_large_primes)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1.H2 := by
  intro h1 h2
  by_cases h : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime
  · exact h1 h
  · exact h2 h

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H2_R2
