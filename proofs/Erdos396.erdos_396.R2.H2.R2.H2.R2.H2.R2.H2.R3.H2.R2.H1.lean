import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R2.H1 := by
  intro p n hp h
  rcases h with h | ⟨j, hj, h⟩
  · exact ⟨1, le_refl _, by simpa using h⟩
  · refine ⟨j + 1, by omega, ?_⟩
    have e : n % (p * p ^ j) = n % p + p * (n / p % p ^ j) := Nat.mod_mul
    rw [pow_succ, mul_comm (p ^ j) p, e]
    nlinarith [Nat.zero_le (n % p)]
