import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R2
import Mathlib

-- Reused from the merged proof proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R3.H2.R3.H3.lean; the step statement is identical.

/-!
# Odd-part consequences of the unitary divisor product

The divisibility follows @weed1231's coprimality argument for `2 ^ a + 1` in
`Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R3.H2.R2.H1`.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R2.H3 := by
  intro n hn hEven hProduct
  have hTwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hEven, hn.ne'⟩
  let twoPart : ℕ := 2 ^ n.factorization 2
  let oddPart := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
  let oddProduct := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
  have hFactorization : oddPart * twoPart = n :=
    (Finset.prod_erase_mul n.primeFactors (fun p => p ^ n.factorization p) hTwo).trans
      (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hBalance : (twoPart + 1) * oddProduct = (2 * twoPart) * oddPart := by
    calc
      (twoPart + 1) * oddProduct = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
        rw [add_comm twoPart 1]
        exact Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hTwo
      _ = 2 * n := hProduct
      _ = (2 * twoPart) * oddPart := by rw [mul_assoc, mul_comm twoPart oddPart, hFactorization]
  change (twoPart + 1 ∣ n / twoPart) ∧ oddProduct < 2 * oddPart
  constructor
  · have hExp : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn.ne' hEven
    have hOdd : Odd (twoPart + 1) := (Nat.even_pow.mpr ⟨even_two, hExp.ne'⟩).add_one
    have hCoprime : (twoPart + 1).Coprime (2 * twoPart) := by
      simpa only [pow_succ'] using (Nat.coprime_two_right.mpr hOdd).pow_right (n.factorization 2 + 1)
    have hTwoPartPos : 0 < twoPart := pow_pos Nat.two_pos _
    rw [Nat.div_eq_of_eq_mul_left hTwoPartPos hFactorization.symm]
    exact hCoprime.dvd_of_dvd_mul_left ⟨oddProduct, hBalance.symm⟩
  · have hPos : 0 < oddProduct := Finset.prod_pos fun _ _ => by positivity
    apply Nat.lt_of_mul_lt_mul_left
    calc
      twoPart * oddProduct < (twoPart + 1) * oddProduct :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self twoPart) hPos
      _ = (2 * twoPart) * oddPart := hBalance
      _ = twoPart * (2 * oddPart) := by ac_rfl
