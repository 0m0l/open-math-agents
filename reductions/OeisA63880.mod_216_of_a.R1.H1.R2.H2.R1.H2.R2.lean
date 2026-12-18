import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1

/-! Reducción mediante la valuación en 2 y las partes impares de las sumas. -/

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1_H2_R2

open scoped ArithmeticFunction.sigma BigOperators

/-- Identidad de valuaciones en 2 para las dos sumas de divisores de un impar. -/
def H1 : Prop := ∀ d : ℕ, Odd d →
  padicValNat 2 (σ 1 d) + d.primeFactors.card =
    padicValNat 2 (OeisA63880.usigma d) +
      ∑ p ∈ d.primeFactors, padicValNat 2 (d.factorization p + 1)

/-- En el caso de exponentes al menos dos que pasan la criba de valuación,
las partes impares de las dos sumas de divisores son distintas. -/
def H2 : Prop := ∀ d : ℕ, Odd d →
  (∀ q : ℕ, q.Prime → q ∣ d → 2 ≤ d.factorization q) →
  (∑ p ∈ d.primeFactors, padicValNat 2 (d.factorization p + 1)) =
    d.primeFactors.card + 1 →
  (σ 1 d) / 2 ^ padicValNat 2 (σ 1 d) ≠
    OeisA63880.usigma d / 2 ^ padicValNat 2 (OeisA63880.usigma d)

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1.H2 := by
  intro hbalance hexclude d hd hpower hA
  have hunitary : 0 < OeisA63880.usigma d := by
    have hone : 1 ∈ OeisA63880.unitaryDivisors d := by
      simp [OeisA63880.unitaryDivisors, Nat.mem_divisors, hA.1.ne']
    exact lt_of_lt_of_le Nat.zero_lt_one (Finset.single_le_sum
      (f := fun x : ℕ => x) (fun x _ => Nat.zero_le x) hone)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hvaluation : padicValNat 2 (σ 1 d) =
      1 + padicValNat 2 (OeisA63880.usigma d) := by
    rw [hA.2, padicValNat.mul (by decide) hunitary.ne', padicValNat_self]
  have hsum := hbalance d hd
  rw [hvaluation] at hsum
  have htest : (∑ p ∈ d.primeFactors, padicValNat 2 (d.factorization p + 1)) =
      d.primeFactors.card + 1 := by omega
  apply hexclude d hd hpower htest
  rw [hvaluation, hA.2, add_comm 1, pow_succ',
    Nat.mul_div_mul_left _ _ (by decide : 0 < (2 : ℕ))]

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1_H2_R2
