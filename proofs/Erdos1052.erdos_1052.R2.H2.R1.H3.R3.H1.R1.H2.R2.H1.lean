import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2
import Mathlib

/-!
For odd `c`, the unitary divisor sum of `b = 2 ^ a * c` is `(1 + 2 ^ a) * P` with `P` the sum for `c`.
With `2 c ≤ P` and `∏ p ≤ ∏ (1 + p)`, the left side is at least `(1 + 2 ^ a) * 2 c * ∏ p`, which is
larger than `2 b ∏ p = 2 ^ a * 2 c * ∏ p`.
-/

namespace OMA.AbundantCore
theorem udiv_two_pow_mul (a c : ℕ) (ha : 1 ≤ a) (hc : Odd c) :
    ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2a : (2 : ℕ) ^ a ≠ 0 := by positivity
  have h2c : 2 ∉ c.primeFactors := by
    intro h
    exact (Nat.not_even_iff_odd.2 hc) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a hc0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    rfl
  have hfac : ∀ q, (2 ^ a * c).factorization q = (if q = 2 then a else 0) + c.factorization q := by
    intro q
    rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two]
    simp [Finsupp.single_apply, eq_comm]
  rw [hpf, Finset.prod_insert h2c, hfac]
  congr 1
  · simp [Nat.factorization_eq_zero_of_not_dvd (fun h => h2c (Nat.mem_primeFactors.2 ⟨Nat.prime_two, h, hc0⟩))]
  · apply Finset.prod_congr rfl
    intro q hq
    have : q ≠ 2 := fun h => h2c (h ▸ hq)
    rw [hfac]; simp [this]

end OMA.AbundantCore

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2.H1 := by
  intro c hc _ _ _ hab a S b u ha _ _ hS heq _
  have hu : u = (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    OMA.AbundantCore.udiv_two_pow_mul a c (by omega) hc
  have hP : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have hPle : ∏ p ∈ S, p ≤ ∏ p ∈ S, (1 + p) := Finset.prod_le_prod' fun p _ => by omega
  rw [hu] at heq
  have h1 : (1 + 2 ^ a) * (2 * c) * ∏ p ∈ S, p ≤
      (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) hPle
  have hc1 : 0 < c := by omega
  have h2 : 2 * b * ∏ p ∈ S, p < (1 + 2 ^ a) * (2 * c) * ∏ p ∈ S, p := by
    have : 2 * b = 2 ^ a * (2 * c) := by simp only [b]; ring
    rw [this]
    apply Nat.mul_lt_mul_of_pos_right _ hP
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega
