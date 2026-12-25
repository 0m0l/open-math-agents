import OMAReductions.R_oeis_a085068_R3_H1_R1
import Mathlib

-- Credit: @pankajarm. Strict growth and an exponential upper bound.

theorem OMA.solution : OMA.R_oeis_a085068_R3_H1_R1.H3 := by
  intro u b hu hb h
  constructor
  · have pos (n : ℕ) : 0 < u n := by
      induction n with
      | zero => exact hu
      | succ n ih =>
        have := h n
        omega
    apply strictMono_nat_of_lt_succ
    intro n
    have := pos n
    have step := h n
    omega
  · intro j
    induction j with
    | zero => simp
    | succ j ih =>
      -- Shifting by one absorbs the largest possible error digit.
      have step : 3 * (u (j+1) + 1) ≤ 4 * (u j + 1) := by
        have hj := h j
        have bj := hb j
        omega
      calc
        3^(j+1) * (u (j+1) + 1) = 3^j * (3 * (u (j+1) + 1)) := by
          rw [pow_succ, mul_assoc]
        _ ≤ 3^j * (4 * (u j + 1)) := Nat.mul_le_mul_left _ step
        _ = 4 * (3^j * (u j + 1)) := mul_left_comm _ _ _
        _ ≤ 4 * (4^j * (u 0 + 1)) := Nat.mul_le_mul_left _ ih
        _ = 4^(j+1) * (u 0 + 1) := by rw [pow_succ', mul_assoc]
