import OMAReductions.R_oeis_a099742_R1_H2_R1
import Mathlib

open OMA.S_oeis_a099742

theorem OMA.solution : OMA.R_oeis_a099742_R1_H2_R1.H1 := by
  intro M hcond
  rcases hcond with hsmall | ⟨hgt30, hmod, hsieve⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
    rcases hsmall with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num⟩
  · have hcases : M % 30 = 11 ∨ M % 30 = 17 ∨ M % 30 = 29 := by simpa using hmod
    constructor
    · by_contra hnp
      set q := M.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ M := Nat.minFac_dvd M
      have hqsq : q ^ 2 ≤ M + 2 := le_trans (Nat.minFac_sq_le_self (by omega) hnp) (by omega)
      by_cases hq7 : 7 ≤ q
      · exact (hsieve q hq hq7 hqsq).1 hqd
      · have hq2 := hq.two_le
        rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) with h | h | h | h | h
        · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
        · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
        · rw [h] at hq; exact absurd hq (by decide)
        · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
        · rw [h] at hq; exact absurd hq (by decide)
    · by_contra hnp2
      set q := (M + 2).minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ M + 2 := Nat.minFac_dvd (M + 2)
      have hqsq : q ^ 2 ≤ M + 2 := Nat.minFac_sq_le_self (by omega) hnp2
      by_cases hq7 : 7 ≤ q
      · exact (hsieve q hq hq7 hqsq).2 hqd
      · have hq2 := hq.two_le
        rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) with h | h | h | h | h
        · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
        · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
        · rw [h] at hq; exact absurd hq (by decide)
        · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
        · rw [h] at hq; exact absurd hq (by decide)
