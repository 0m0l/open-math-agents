import OMAReductions.R_Erdos396_erdos_396_R10_H2_R3
import Mathlib

/-! A floor-quotient jump gives a carry in Kummer's formula for a central binomial coefficient. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R3.H2 := by
  rintro n p hp ⟨j, hj, h⟩
  let b := max j (Nat.log p (n + n)) + 1
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mpr
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (n + n) < b by dsimp [b]; omega)]
  apply Finset.card_pos.mpr
  refine ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by dsimp [b]; omega⟩, ?_⟩⟩
  rw [two_mul n, Nat.add_div (pow_pos hp.pos j)] at h
  split at h <;> omega
