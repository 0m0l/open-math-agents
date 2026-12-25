import OMAReductions.R_oeis_a257882_R2_H3_R1
import Mathlib

-- Credit: @pankajarm. Short rises cannot undo a large fall.

theorem OMA.solution : OMA.R_oeis_a257882_R2_H3_R1.H2 := by
  intro f K M hm hk i j hij hlen steps
  -- A single drop of size K cannot be recovered by the remaining rises.
  have hK : 0 < K := lt_trans (by positivity) hk
  have inv (t : ℕ) (hit : i ≤ t) (htj : t ≤ j) :
      f t ≤ f i + ((t : ℤ) - i) * M ∧
      (f i ≤ f t ∨ f t ≤ f i - K + ((t : ℤ) - i) * M) := by
    induction t, hit using Nat.le_induction with
    | base => simp
    | succ t hit ih =>
      have prev := ih (by omega)
      have diff : (((t+1 : ℕ) : ℤ) - i) * M = ((t : ℤ) - i) * M + M := by
        push_cast
        ring
      rw [diff]
      rcases steps t hit htj with down | up <;> omega
  have last := (inv j hij le_rfl).2
  have margin : ((j : ℤ) - i) * M + M < K := calc
    _ ≤ (M + 1) * M + M := add_le_add_left (mul_le_mul_of_nonneg_right hlen hm.le) _
    _ = M * (M + 2) := by ring
    _ < K := hk
  omega
