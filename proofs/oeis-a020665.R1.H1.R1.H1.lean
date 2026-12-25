import OMAReductions.R_oeis_a020665_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
-- https://oeis.org/A020665, statement by @bear20252026.
-- Reuse digit_succ from the parent reduction by @Value-DD (#126231).

theorem OMA.solution : OMA.R_oeis_a020665_R1_H1_R1.H1 := by
  have digit (x j : ℕ) (hx : 10^j ≤ x) : x / 10^j % 10 ∈ Nat.digits 10 x := by
    have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
    induction j generalizing x with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.digits_def' (by decide : 1 < 10) hp]
      exact List.mem_cons_self
    | succ j ih =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      apply OMA.R_oeis_a020665_R1.digit_succ x _ hp
      have hq := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
        (show 10^j * 10 ≤ x by simpa [pow_succ] using hx)
      exact ih (x / 10) hq (lt_of_lt_of_le (by positivity) hq)
  intro x j hx h
  rw [pow_succ] at h
  have z := Nat.div_eq_of_lt h
  rw [Nat.mod_mul_right_div_self] at z
  rw [← z]
  exact digit x j hx
