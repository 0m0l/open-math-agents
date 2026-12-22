import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H3.R1.H1
-- Credit: @soumynona-dev
--
-- If x^e = -1 with 4 | e, then y = x^(e/4) has y^4 = -1, so (y - y^3)^2 = 2 mod p.
-- But 2 is a square mod p only if p is 1 or 7 mod 8.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1.H1 := by
  intro p x e hp hmod ⟨k, hk⟩ hdiv
  have : Fact p.Prime := ⟨hp⟩
  have h : 1 + (x : ZMod p) ^ e = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).2 hdiv
  have h4 : ((x : ZMod p) ^ k) ^ 4 = -1 := by
    rw [← pow_mul, mul_comm, ← hk]; linear_combination h
  have := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).1
    ⟨(x : ZMod p) ^ k - ((x : ZMod p) ^ k) ^ 3, by linear_combination (2 - ((x : ZMod p) ^ k) ^ 2) * h4⟩
  omega
