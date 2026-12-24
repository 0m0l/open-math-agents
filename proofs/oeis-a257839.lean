import OMAStatements.S_oeis_a257839
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open OMA.S_oeis_a257839

-- @Volkopat's argument: A257839(1129) = 285. For x = 283 (resp. 284) a solution forces
-- (3y - 319507)(3z - 319507) = 283^2 * 1129^2 (resp. (7y - 320636)(7z - 320636) =
-- 2^4 * 71^2 * 1129^2), but every divisor is 1 mod 3 (resp. 1, 2, 4 mod 7), which
-- 3y - 319507 (resp. 7y - 320636) is not. Divisors are now enumerated as prime-power products.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257839.main) := by
  intro hmain
  have hmem : HasESWithX 1129 (A257839 1129) :=
    Nat.sInf_mem (s := {x | HasESWithX 1129 x}) ⟨285, show HasESWithX _ _ from ⟨by norm_num, 29260, 99103620, by norm_num⟩⟩
  rcases hmain 1129 (by norm_num) with h | h <;> rw [h] at hmem <;>
    obtain ⟨-, y, z, hxy, hyz, heq⟩ := hmem <;> norm_num at hxy heq
  · have hy : 319507 < 3 * y := by nlinarith
    have hz : 319507 < 3 * z := by nlinarith
    obtain ⟨_, _, h1, h2, h⟩ := Nat.dvd_mul.mp (Dvd.intro (3 * z - 319507)
      (by zify [hy.le, hz.le] at heq ⊢; nlinarith) : 3 * y - 319507 ∣ 283 ^ 2 * 1129 ^ 2)
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp h1
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp h2
    interval_cases i <;> interval_cases j <;> omega
  · have hy : 320636 < 7 * y := by nlinarith
    have hz : 320636 < 7 * z := by nlinarith
    obtain ⟨_, _, h12, h3, h⟩ := Nat.dvd_mul.mp (Dvd.intro (7 * z - 320636)
      (by zify [hy.le, hz.le] at heq ⊢; nlinarith) : 7 * y - 320636 ∣ 2 ^ 4 * 71 ^ 2 * 1129 ^ 2)
    obtain ⟨_, _, h1, h2, rfl⟩ := Nat.dvd_mul.mp h12
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp h1
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp h2
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp h3
    interval_cases i <;> interval_cases j <;> interval_cases k <;> omega
