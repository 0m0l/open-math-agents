import OMAReductions.R_oeis_a379505_R1_H1_R1
import Mathlib

open OMA.R_oeis_a379505_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a379505_R1_H1_R1.H1 := by
  rintro n hn ⟨p, k, hp, rfl⟩ ha
  by_cases he : p = 2
  · exact ⟨k + 1, by rw [he]⟩
  have h3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  have hgeom (j : ℕ) :
      (∑ i ∈ Finset.range (j + 2), p ^ i) + 1 < 2 * p ^ (j + 1) := by
    induction j with
    | zero =>
      simp [Finset.sum_range_succ]
      omega
    | succ j ih =>
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, Finset.sum_range_succ,
        pow_succ p (j + 1)]
      have hmul := Nat.mul_le_mul_left (p ^ (j + 1)) (show 2 ≤ p by omega)
      omega
  obtain ⟨c, hc⟩ := partition_sum hn ha
  rw [Nat.sum_divisors_prime_pow hp] at hc
  change (∑ i ∈ Finset.range (k + 2), p ^ i) + 1 = 2 * (p ^ (k + 1) + c) at hc
  have hg := hgeom k
  rw [hc] at hg
  omega
