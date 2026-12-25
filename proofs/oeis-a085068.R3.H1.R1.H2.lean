import OMAReductions.R_oeis_a085068_R3_H1_R1
import Mathlib

-- Credit: @pankajarm. Matching digit blocks force a power of three.

theorem OMA.solution : OMA.R_oeis_a085068_R3_H1_R1.H2 := by
  intro u b h i j k same
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    have tail : 3^k ∣ u (j+1) - u (i+1) := by
      apply ih
      intro r hr
      simpa only [Nat.add_assoc, Nat.add_comm 1 r] using same (r+1) (by omega)
    have head : b i = b j := same 0 (Nat.succ_pos k)
    have diff : 4 * (u j - u i) = 3 * (u (j+1) - u (i+1)) := by
      have hi := h i
      have hj := h j
      omega
    have cop : Nat.Coprime (3^(k+1)) 4 := (show Nat.Coprime 3 4 by decide).pow_left _
    apply cop.dvd_of_dvd_mul_left
    rw [diff, pow_succ']
    exact mul_dvd_mul_left 3 tail
