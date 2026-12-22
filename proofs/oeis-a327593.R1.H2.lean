import OMAReductions.R_oeis_a327593_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a327593_R1.H2 := by
  intro k hk hm
  rw [even_iff_two_dvd]
  by_contra h
  have hodd : 2 ∣ k + 1 := by omega
  have hd : 2 ∣ (k + 1)^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left hodd _
  have he := Nat.ModEq.of_dvd hd hm
  unfold Nat.ModEq at he
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ] at he
    omega
