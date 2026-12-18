import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2

-- Shorter proof (the first solve keeps its credit).
-- 2^(2u) = 2^(2v) = 1 mod q, so 2^gcd(2u,2v) = 2^2 = 1, i.e. q | 3, contradicting q % 3 = 2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro u v q c hq h3 a b
  have a := (ZMod.natCast_eq_zero_iff _ q).2 a
  have b := (ZMod.natCast_eq_zero_iff _ q).2 b
  push_cast at a b
  have := (pow_gcd_eq_one (a := (2 : ZMod q)) (m := 2 * u) (n := 2 * v)).2 ⟨by rw [pow_mul']; linear_combination (2 ^ u - 1) * a, by rw [pow_mul']; linear_combination (2 ^ v - 1) * b⟩
  rw [Nat.gcd_mul_left, c.gcd_eq_one] at this
  have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff _ q).1 (by push_cast; linear_combination this))
  omega
