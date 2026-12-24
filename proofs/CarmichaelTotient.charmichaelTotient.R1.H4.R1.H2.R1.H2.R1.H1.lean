import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, the single case k = 1. Here
-- 56973301988652 = 108 * R with R = 7^2 * 19^2 * 43^2 * 127^2 = 527530573969, and
-- gcd(108, R) = gcd(37, R) = 1. Take m = 37 * R, which differs from 108 * R. Since
-- phi 37 = 36 = phi 108, multiplicativity gives phi m = 36 * phi R = phi (108 * R).

theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1.H1
  intro k _ hk
  subst hk
  refine ⟨37 * 527530573969, by norm_num, ?_⟩
  have hN : (56973301988652 : ℕ) * 1 = 108 * 527530573969 := by norm_num
  have c1 : Nat.Coprime 37 527530573969 := by
    first
      | decide
      | norm_num
  have c2 : Nat.Coprime 108 527530573969 := by
    first
      | decide
      | norm_num
  have h37 : Nat.totient 37 = 36 := by
    first
      | exact Nat.totient_prime (by norm_num)
      | decide
  have h108 : Nat.totient 108 = 36 := by
    first
      | decide
      | (rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num, Nat.totient_mul (by norm_num),
          Nat.totient_prime_pow (by norm_num) (by norm_num),
          Nat.totient_prime_pow (by norm_num) (by norm_num)])
  rw [hN, Nat.totient_mul c1, Nat.totient_mul c2, h37, h108]
