import OMAReductions.R_oeis_a214922_R1_H1_R2_H2_R2
import Mathlib

-- Original accepted proof: @Briggs599 (PR #347981).
-- As in the existing Fermat proof, the odd cube is 1 modulo 4.
-- Reducing the base before taking its cube avoids polynomial expansion.

theorem OMA.solution : OMA.R_oeis_a214922_R1_H1_R2_H2_R2.H1 := by
  intro m t hm ht hp
  have hc : (4 * t + 1)^3 % 4 = 1 := by
    rw [Nat.pow_mod, show (4 * t + 1) % 4 = 1 by omega]
  obtain ⟨a, b, h⟩ := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)
  exact ⟨a, b, 4*t+1, by omega⟩
