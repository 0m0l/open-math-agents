import OMAReductions.R_oeis_a319506_R1
import Mathlib

namespace OMA.A319506H3Proof

lemma T_even (k : ℕ) : OMA.S_oeis_a319506.T (2*k) = k*(2*k+1) := by
  unfold OMA.S_oeis_a319506.T
  rw [show (2*k)*(2*k+1) = 2*(k*(2*k+1)) by ring]
  exact Nat.mul_div_cancel_left (k*(2*k+1)) (by norm_num)

lemma T_even2 (k : ℕ) : OMA.S_oeis_a319506.T (2*k+2) = (k+1)*(2*k+3) := by
  unfold OMA.S_oeis_a319506.T
  rw [show (2*k+2)*(2*k+2+1) = 2*((k+1)*(2*k+3)) by ring]
  exact Nat.mul_div_cancel_left ((k+1)*(2*k+3)) (by norm_num)

end OMA.A319506H3Proof

theorem OMA.solution : OMA.R_oeis_a319506_R1.H3 := by
  unfold OMA.R_oeis_a319506_R1.H3
  intro k p q hk h1 h2 hpq
  subst hpq
  rw [OMA.A319506H3Proof.T_even] at h1
  rw [OMA.A319506H3Proof.T_even2] at h2
  nlinarith
