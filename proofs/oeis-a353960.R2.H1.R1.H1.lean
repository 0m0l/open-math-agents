import OMAReductions.R_oeis_a353960_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a353960_R2_H1_R1.H1 := by
  intro p hp hq
  have h2 : p.divisors.card = 2 := by
    rw [Nat.Prime.divisors hp]
    rw [Finset.card_insert_of_notMem (by simp [hp.one_lt.ne])]
    simp
  have hp22 : 22 ≤ p := by rw [h2] at hq; omega
  have hcop : Nat.Coprime 8 p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  refine ⟨8 * p, by omega, ?_⟩
  rw [Nat.Coprime.card_divisors_mul hcop, h2]
  have h8 : (8:ℕ).divisors.card = 4 := by decide
  rw [h8]
  omega
