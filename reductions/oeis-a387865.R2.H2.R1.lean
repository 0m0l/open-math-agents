import OMAReductions.R_oeis_a387865_R2
import Mathlib

/-
  Every n with 5 ≤ n ≤ 164 satisfies the leftover claim H2 of oeis-a387865.R2, by explicit witnesses.
  The leftover is every n > 164.
-/

namespace OMA.R_oeis_a387865_R2_H2_R1

open OMA.S_oeis_a387865

private theorem exists_5 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 5 :=
  ⟨3, 5, 1, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_6 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 6 :=
  ⟨3, 5, 2, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_7 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 7 :=
  ⟨3, 5, 1, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_8 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 8 :=
  ⟨3, 5, 3, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_9 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 9 :=
  ⟨5, 7, 1, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_10 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 10 :=
  ⟨3, 5, 2, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_11 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 11 :=
  ⟨7, 11, 2, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_12 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 12 :=
  ⟨3, 5, 4, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_13 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 13 :=
  ⟨7, 11, 3, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_14 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 14 :=
  ⟨3, 5, 2, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_15 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 15 :=
  ⟨7, 11, 2, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_16 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 16 :=
  ⟨3, 5, 3, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_17 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 17 :=
  ⟨7, 11, 4, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_18 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 18 :=
  ⟨3, 5, 2, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_19 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 19 :=
  ⟨7, 11, 2, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_20 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 20 :=
  ⟨3, 5, 5, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_21 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 21 :=
  ⟨7, 11, 3, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_22 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 22 :=
  ⟨5, 7, 5, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_23 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 23 :=
  ⟨7, 11, 2, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_24 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 24 :=
  ⟨3, 5, 3, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_25 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 25 :=
  ⟨7, 11, 5, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_26 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 26 :=
  ⟨5, 7, 3, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_27 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 27 :=
  ⟨13, 17, 3, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_28 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 28 :=
  ⟨3, 5, 4, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_29 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 29 :=
  ⟨7, 11, 3, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_30 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 30 :=
  ⟨5, 7, 4, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_31 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 31 :=
  ⟨13, 17, 5, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_32 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 32 :=
  ⟨3, 5, 3, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_33 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 33 :=
  ⟨7, 11, 4, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_34 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 34 :=
  ⟨5, 7, 3, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_35 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 35 :=
  ⟨13, 17, 3, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_36 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 36 :=
  ⟨3, 5, 6, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_37 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 37 :=
  ⟨7, 11, 3, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_38 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 38 :=
  ⟨5, 7, 6, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_39 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 39 :=
  ⟨13, 17, 4, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_40 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 40 :=
  ⟨3, 5, 3, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_41 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 41 :=
  ⟨7, 11, 6, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_42 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 42 :=
  ⟨5, 7, 3, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_43 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 43 :=
  ⟨13, 17, 3, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_44 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 44 :=
  ⟨3, 5, 4, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_45 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 45 :=
  ⟨7, 11, 3, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_46 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 46 :=
  ⟨5, 7, 4, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_47 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 47 :=
  ⟨13, 17, 6, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_48 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 48 :=
  ⟨3, 5, 3, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_49 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 49 :=
  ⟨7, 11, 4, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_50 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 50 :=
  ⟨5, 7, 3, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_51 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 51 :=
  ⟨13, 17, 3, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_52 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 52 :=
  ⟨3, 5, 5, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_53 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 53 :=
  ⟨7, 11, 3, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_54 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 54 :=
  ⟨5, 7, 5, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_55 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 55 :=
  ⟨13, 17, 4, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_56 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 56 :=
  ⟨3, 5, 3, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_57 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 57 :=
  ⟨7, 11, 5, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_58 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 58 :=
  ⟨5, 7, 3, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_59 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 59 :=
  ⟨13, 17, 3, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_60 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 60 :=
  ⟨3, 5, 4, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_61 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 61 :=
  ⟨7, 11, 3, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_62 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 62 :=
  ⟨5, 7, 4, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_63 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 63 :=
  ⟨13, 17, 5, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_64 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 64 :=
  ⟨3, 5, 3, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_65 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 65 :=
  ⟨7, 11, 4, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_66 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 66 :=
  ⟨5, 7, 3, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_67 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 67 :=
  ⟨13, 17, 3, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_68 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 68 :=
  ⟨3, 5, 7, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_69 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 69 :=
  ⟨7, 11, 3, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_70 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 70 :=
  ⟨5, 7, 7, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_71 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 71 :=
  ⟨13, 17, 4, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_72 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 72 :=
  ⟨11, 13, 3, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_73 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 73 :=
  ⟨7, 11, 7, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_74 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 74 :=
  ⟨17, 19, 4, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_75 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 75 :=
  ⟨13, 17, 3, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_76 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 76 :=
  ⟨3, 5, 4, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_77 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 77 :=
  ⟨19, 23, 4, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_78 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 78 :=
  ⟨5, 7, 4, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_79 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 79 :=
  ⟨13, 17, 7, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_80 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 80 :=
  ⟨53, 59, 4, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_81 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 81 :=
  ⟨7, 11, 4, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_82 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 82 :=
  ⟨17, 19, 7, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_83 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 83 :=
  ⟨37, 41, 3, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_84 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 84 :=
  ⟨3, 5, 5, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_85 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 85 :=
  ⟨19, 23, 7, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_86 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 86 :=
  ⟨5, 7, 5, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_87 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 87 :=
  ⟨13, 17, 4, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_88 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 88 :=
  ⟨53, 59, 6, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_89 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 89 :=
  ⟨7, 11, 5, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_90 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 90 :=
  ⟨17, 19, 4, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_91 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 91 :=
  ⟨37, 41, 3, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_92 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 92 :=
  ⟨3, 5, 4, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_93 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 93 :=
  ⟨19, 23, 4, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_94 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 94 :=
  ⟨5, 7, 4, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_95 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 95 :=
  ⟨13, 17, 5, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_96 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 96 :=
  ⟨53, 59, 4, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_97 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 97 :=
  ⟨7, 11, 4, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_98 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 98 :=
  ⟨17, 19, 5, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_99 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 99 :=
  ⟨37, 41, 3, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_100 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 100 :=
  ⟨3, 5, 6, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_101 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 101 :=
  ⟨19, 23, 5, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_102 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 102 :=
  ⟨5, 7, 6, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_103 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 103 :=
  ⟨13, 17, 4, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_104 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 104 :=
  ⟨53, 59, 5, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_105 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 105 :=
  ⟨7, 11, 6, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_106 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 106 :=
  ⟨17, 19, 4, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_107 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 107 :=
  ⟨89, 97, 2, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_108 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 108 :=
  ⟨3, 5, 4, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_109 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 109 :=
  ⟨19, 23, 4, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_110 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 110 :=
  ⟨5, 7, 4, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_111 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 111 :=
  ⟨13, 17, 6, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_112 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 112 :=
  ⟨53, 59, 4, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_113 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 113 :=
  ⟨7, 11, 4, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_114 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 114 :=
  ⟨17, 19, 6, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_115 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 115 :=
  ⟨97, 101, 5, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_116 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 116 :=
  ⟨3, 5, 5, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_117 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 117 :=
  ⟨19, 23, 6, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_118 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 118 :=
  ⟨5, 7, 5, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_119 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 119 :=
  ⟨13, 17, 4, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_120 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 120 :=
  ⟨53, 59, 7, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_121 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 121 :=
  ⟨7, 11, 5, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_122 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 122 :=
  ⟨17, 19, 4, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_123 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 123 :=
  ⟨97, 101, 4, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_124 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 124 :=
  ⟨3, 5, 4, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_125 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 125 :=
  ⟨19, 23, 4, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_126 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 126 :=
  ⟨5, 7, 4, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_127 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 127 :=
  ⟨13, 17, 5, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_128 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 128 :=
  ⟨53, 59, 4, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_129 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 129 :=
  ⟨7, 11, 4, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_130 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 130 :=
  ⟨17, 19, 5, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_131 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 131 :=
  ⟨97, 101, 6, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_132 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 132 :=
  ⟨3, 5, 8, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_133 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 133 :=
  ⟨19, 23, 5, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_134 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 134 :=
  ⟨5, 7, 8, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_135 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 135 :=
  ⟨13, 17, 4, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_136 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 136 :=
  ⟨53, 59, 5, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_137 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 137 :=
  ⟨7, 11, 8, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_138 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 138 :=
  ⟨17, 19, 4, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_139 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 139 :=
  ⟨97, 101, 4, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_140 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 140 :=
  ⟨3, 5, 4, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_141 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 141 :=
  ⟨19, 23, 4, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_142 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 142 :=
  ⟨5, 7, 4, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_143 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 143 :=
  ⟨13, 17, 8, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_144 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 144 :=
  ⟨53, 59, 4, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_145 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 145 :=
  ⟨7, 11, 4, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_146 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 146 :=
  ⟨17, 19, 8, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_147 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 147 :=
  ⟨97, 101, 5, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_148 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 148 :=
  ⟨3, 5, 5, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_149 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 149 :=
  ⟨19, 23, 8, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_150 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 150 :=
  ⟨5, 7, 5, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_151 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 151 :=
  ⟨13, 17, 4, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_152 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 152 :=
  ⟨53, 59, 6, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_153 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 153 :=
  ⟨7, 11, 5, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_154 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 154 :=
  ⟨17, 19, 4, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_155 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 155 :=
  ⟨97, 101, 4, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_156 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 156 :=
  ⟨3, 5, 4, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_157 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 157 :=
  ⟨19, 23, 4, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_158 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 158 :=
  ⟨5, 7, 4, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_159 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 159 :=
  ⟨13, 17, 5, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_160 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 160 :=
  ⟨53, 59, 4, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_161 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 161 :=
  ⟨7, 11, 4, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_162 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 162 :=
  ⟨17, 19, 5, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_163 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 163 :=
  ⟨97, 101, 7, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_164 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 164 :=
  ⟨3, 5, 6, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> decide⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_block_5_24 (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 24) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
private theorem exists_block_25_44 (n : ℕ) (hlo : 25 ≤ n) (hhi : n ≤ 44) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
private theorem exists_block_45_64 (n : ℕ) (hlo : 45 ≤ n) (hhi : n ≤ 64) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
private theorem exists_block_65_84 (n : ℕ) (hlo : 65 ≤ n) (hhi : n ≤ 84) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
private theorem exists_block_85_104 (n : ℕ) (hlo : 85 ≤ n) (hhi : n ≤ 104) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
private theorem exists_block_105_124 (n : ℕ) (hlo : 105 ≤ n) (hhi : n ≤ 124) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
private theorem exists_block_125_144 (n : ℕ) (hlo : 125 ≤ n) (hhi : n ≤ 144) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
private theorem exists_block_145_164 (n : ℕ) (hlo : 145 ≤ n) (hhi : n ≤ 164) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164

private theorem exists_of_range (n : ℕ) (hn : 5 ≤ n) (hN : n ≤ 164) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  rcases Nat.lt_or_ge n 25 with h25 | h25
  · exact exists_block_5_24 n hn (Nat.lt_succ_iff.mp h25)
  rcases Nat.lt_or_ge n 45 with h45 | h45
  · exact exists_block_25_44 n h25 (Nat.lt_succ_iff.mp h45)
  rcases Nat.lt_or_ge n 65 with h65 | h65
  · exact exists_block_45_64 n h45 (Nat.lt_succ_iff.mp h65)
  rcases Nat.lt_or_ge n 85 with h85 | h85
  · exact exists_block_65_84 n h65 (Nat.lt_succ_iff.mp h85)
  rcases Nat.lt_or_ge n 105 with h105 | h105
  · exact exists_block_85_104 n h85 (Nat.lt_succ_iff.mp h105)
  rcases Nat.lt_or_ge n 125 with h125 | h125
  · exact exists_block_105_124 n h105 (Nat.lt_succ_iff.mp h125)
  rcases Nat.lt_or_ge n 145 with h145 | h145
  · exact exists_block_125_144 n h125 (Nat.lt_succ_iff.mp h145)
  exact exists_block_145_164 n h145 hN

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 164 → 4 < n →
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 164 < n → 4 < n →
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN hl
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a387865_R2.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 164 n with h | h
  · exact h2 n h hl
  · exact h1 n (by omega) h hl

end OMA.R_oeis_a387865_R2_H2_R1
