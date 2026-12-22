import OMAReductions.R_oeis_a348058_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a348058_R1.H2 := by
  intro n k hk h2 hd
  have hk0 : k ≠ 0 := by omega
  have hpf : (2 * k).primeFactors = k.primeFactors := by
    rw [Nat.primeFactors_mul two_ne_zero hk0, Nat.Prime.primeFactors Nat.prime_two]
    apply Finset.union_eq_right.mpr
    rw [Finset.singleton_subset_iff]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hk0⟩
  have hs : ∑ p ∈ k.primeFactors, (2 * k) / p = 2 * ∑ p ∈ k.primeFactors, k / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact Nat.mul_div_assoc 2 (Nat.dvd_of_mem_primeFactors hp)
  rw [hpf, hs, ← mul_add]
  exact mul_dvd_mul_left 2 hd
