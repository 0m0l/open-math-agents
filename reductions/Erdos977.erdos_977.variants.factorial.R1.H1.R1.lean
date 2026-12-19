import OMAReductions.R_Erdos977_erdos_977_variants_factorial_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Ring

-- Reduction Erdos977.erdos_977.variants.factorial.R1.H1.R1 of step Erdos977.erdos_977.variants.factorial.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos977_erdos_977_variants_factorial_R1_H1_R1

open Finset Nat

private def simplePrimeProduct (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors with c.factorization p = 1, p

private def doublePrimeProduct (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors with c.factorization p = 2, p

private def higherMultiplicityExcess (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors with 3 ≤ c.factorization p, p ^ (2 * c.factorization p - 3)

/-- Uniform bound on the product of primes occurring exactly twice. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, doublePrimeProduct (n.factorial + 1) ≤ A * primorial n

/-- Uniform bound on the excess from primes occurring at least three times. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    let c := n.factorial + 1
    higherMultiplicityExcess c ≤ B * (primorial n) ^ 2 * simplePrimeProduct c

private theorem multiplicity_identity (c : ℕ) (hc : c ≠ 0) :
    c ^ 2 * simplePrimeProduct c =
      (∏ p ∈ c.primeFactors, p) ^ 3 * (doublePrimeProduct c * higherMultiplicityExcess c) := by
  calc
    c ^ 2 * simplePrimeProduct c =
        (∏ p ∈ c.primeFactors, p ^ c.factorization p) ^ 2 * simplePrimeProduct c :=
      congrArg (fun m : ℕ => m ^ 2 * simplePrimeProduct c)
        (Nat.prod_primeFactors_pow_factorization hc)
    _ = _ := by
      simp only [simplePrimeProduct, doublePrimeProduct, higherMultiplicityExcess,
        Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro p hp
      have hv := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hc
        (Nat.dvd_of_mem_primeFactors hp)
      by_cases h₁ : c.factorization p = 1
      · simp [h₁, pow_succ]
      by_cases h₂ : c.factorization p = 2
      · simp [h₂]
        ring
      have h₃ : 3 ≤ c.factorization p := by omega
      simp only [h₁, h₂, h₃, if_false, if_true, mul_one, one_mul]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega

theorem main : H1 → H2 → OMA.R_Erdos977_erdos_977_variants_factorial_R1.H1 := by
  intro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n => ?_⟩
  let c := n.factorial + 1
  let r := ∏ p ∈ c.primeFactors, p
  change c ^ 2 ≤ (A * B) * (primorial n * r) ^ 3
  have hs : 0 < simplePrimeProduct c := by
    unfold simplePrimeProduct
    exact Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  apply Nat.le_of_mul_le_mul_right ?_ hs
  calc
    c ^ 2 * simplePrimeProduct c =
        r ^ 3 * (doublePrimeProduct c * higherMultiplicityExcess c) :=
      multiplicity_identity c (Nat.succ_ne_zero _)
    _ ≤ r ^ 3 * ((A * primorial n) * (B * (primorial n) ^ 2 * simplePrimeProduct c)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (hA n) (hB n))
    _ = ((A * B) * (primorial n * r) ^ 3) * simplePrimeProduct c := by ring

end OMA.R_Erdos977_erdos_977_variants_factorial_R1_H1_R1
