import OMAReductions.R_oeis_a350021_R2
import Mathlib

/-
  Every n with 1 ≤ n ≤ 300 that is divisible by 4 but not by 16 is w^4 + z^2 + 2 (t^2 + (2^j)^2) with 2^j ≤ t, by explicit witnesses.
  The leftover is every n > 300.
-/

namespace OMA.R_oeis_a350021_R2_H2_R1

private theorem exists_1 (h4 : 4 ∣ 1) (h16 : ¬ 16 ∣ 1) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 1 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_2 (h4 : 4 ∣ 2) (h16 : ¬ 16 ∣ 2) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 2 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_3 (h4 : 4 ∣ 3) (h16 : ¬ 16 ∣ 3) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 3 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_4 (h4 : 4 ∣ 4) (h16 : ¬ 16 ∣ 4) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 4 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 0, 1, 0, by decide, by decide⟩
private theorem exists_5 (h4 : 4 ∣ 5) (h16 : ¬ 16 ∣ 5) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 5 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_6 (h4 : 4 ∣ 6) (h16 : ¬ 16 ∣ 6) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 6 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_7 (h4 : 4 ∣ 7) (h16 : ¬ 16 ∣ 7) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 7 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_8 (h4 : 4 ∣ 8) (h16 : ¬ 16 ∣ 8) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 8 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 2, 1, 0, by decide, by decide⟩
private theorem exists_9 (h4 : 4 ∣ 9) (h16 : ¬ 16 ∣ 9) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 9 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_10 (h4 : 4 ∣ 10) (h16 : ¬ 16 ∣ 10) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 10 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_11 (h4 : 4 ∣ 11) (h16 : ¬ 16 ∣ 11) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 11 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_12 (h4 : 4 ∣ 12) (h16 : ¬ 16 ∣ 12) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 12 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 1, 2, 0, by decide, by decide⟩
private theorem exists_13 (h4 : 4 ∣ 13) (h16 : ¬ 16 ∣ 13) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 13 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_14 (h4 : 4 ∣ 14) (h16 : ¬ 16 ∣ 14) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 14 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_15 (h4 : 4 ∣ 15) (h16 : ¬ 16 ∣ 15) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 15 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_16 (h4 : 4 ∣ 16) (h16 : ¬ 16 ∣ 16) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 16 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_17 (h4 : 4 ∣ 17) (h16 : ¬ 16 ∣ 17) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 17 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_18 (h4 : 4 ∣ 18) (h16 : ¬ 16 ∣ 18) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 18 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_19 (h4 : 4 ∣ 19) (h16 : ¬ 16 ∣ 19) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 19 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_20 (h4 : 4 ∣ 20) (h16 : ¬ 16 ∣ 20) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 20 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 4, 1, 0, by decide, by decide⟩
private theorem exists_21 (h4 : 4 ∣ 21) (h16 : ¬ 16 ∣ 21) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 21 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_22 (h4 : 4 ∣ 22) (h16 : ¬ 16 ∣ 22) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 22 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_23 (h4 : 4 ∣ 23) (h16 : ¬ 16 ∣ 23) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 23 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_24 (h4 : 4 ∣ 24) (h16 : ¬ 16 ∣ 24) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 24 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 2, 3, 0, by decide, by decide⟩
private theorem exists_25 (h4 : 4 ∣ 25) (h16 : ¬ 16 ∣ 25) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 25 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_26 (h4 : 4 ∣ 26) (h16 : ¬ 16 ∣ 26) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 26 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_27 (h4 : 4 ∣ 27) (h16 : ¬ 16 ∣ 27) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 27 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_28 (h4 : 4 ∣ 28) (h16 : ¬ 16 ∣ 28) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 28 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 1, 3, 1, by decide, by decide⟩
private theorem exists_29 (h4 : 4 ∣ 29) (h16 : ¬ 16 ∣ 29) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 29 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_30 (h4 : 4 ∣ 30) (h16 : ¬ 16 ∣ 30) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 30 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_31 (h4 : 4 ∣ 31) (h16 : ¬ 16 ∣ 31) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 31 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_32 (h4 : 4 ∣ 32) (h16 : ¬ 16 ∣ 32) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 32 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_33 (h4 : 4 ∣ 33) (h16 : ¬ 16 ∣ 33) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 33 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_34 (h4 : 4 ∣ 34) (h16 : ¬ 16 ∣ 34) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 34 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_35 (h4 : 4 ∣ 35) (h16 : ¬ 16 ∣ 35) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 35 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_36 (h4 : 4 ∣ 36) (h16 : ¬ 16 ∣ 36) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 36 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 4, 3, 0, by decide, by decide⟩
private theorem exists_37 (h4 : 4 ∣ 37) (h16 : ¬ 16 ∣ 37) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 37 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_38 (h4 : 4 ∣ 38) (h16 : ¬ 16 ∣ 38) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 38 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_39 (h4 : 4 ∣ 39) (h16 : ¬ 16 ∣ 39) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 39 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_40 (h4 : 4 ∣ 40) (h16 : ¬ 16 ∣ 40) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 40 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 6, 1, 0, by decide, by decide⟩
private theorem exists_41 (h4 : 4 ∣ 41) (h16 : ¬ 16 ∣ 41) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 41 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_42 (h4 : 4 ∣ 42) (h16 : ¬ 16 ∣ 42) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 42 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_43 (h4 : 4 ∣ 43) (h16 : ¬ 16 ∣ 43) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 43 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_44 (h4 : 4 ∣ 44) (h16 : ¬ 16 ∣ 44) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 44 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 2, 4, 1, by decide, by decide⟩
private theorem exists_45 (h4 : 4 ∣ 45) (h16 : ¬ 16 ∣ 45) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 45 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_46 (h4 : 4 ∣ 46) (h16 : ¬ 16 ∣ 46) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 46 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_47 (h4 : 4 ∣ 47) (h16 : ¬ 16 ∣ 47) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 47 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_48 (h4 : 4 ∣ 48) (h16 : ¬ 16 ∣ 48) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 48 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_49 (h4 : 4 ∣ 49) (h16 : ¬ 16 ∣ 49) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 49 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_50 (h4 : 4 ∣ 50) (h16 : ¬ 16 ∣ 50) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 50 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_51 (h4 : 4 ∣ 51) (h16 : ¬ 16 ∣ 51) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 51 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_52 (h4 : 4 ∣ 52) (h16 : ¬ 16 ∣ 52) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 52 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 0, 5, 0, by decide, by decide⟩
private theorem exists_53 (h4 : 4 ∣ 53) (h16 : ¬ 16 ∣ 53) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 53 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_54 (h4 : 4 ∣ 54) (h16 : ¬ 16 ∣ 54) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 54 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_55 (h4 : 4 ∣ 55) (h16 : ¬ 16 ∣ 55) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 55 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_56 (h4 : 4 ∣ 56) (h16 : ¬ 16 ∣ 56) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 56 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 6, 3, 0, by decide, by decide⟩
private theorem exists_57 (h4 : 4 ∣ 57) (h16 : ¬ 16 ∣ 57) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 57 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_58 (h4 : 4 ∣ 58) (h16 : ¬ 16 ∣ 58) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 58 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_59 (h4 : 4 ∣ 59) (h16 : ¬ 16 ∣ 59) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 59 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_60 (h4 : 4 ∣ 60) (h16 : ¬ 16 ∣ 60) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 60 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 7, 2, 0, by decide, by decide⟩
private theorem exists_61 (h4 : 4 ∣ 61) (h16 : ¬ 16 ∣ 61) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 61 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_62 (h4 : 4 ∣ 62) (h16 : ¬ 16 ∣ 62) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 62 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_63 (h4 : 4 ∣ 63) (h16 : ¬ 16 ∣ 63) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 63 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_64 (h4 : 4 ∣ 64) (h16 : ¬ 16 ∣ 64) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 64 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_65 (h4 : 4 ∣ 65) (h16 : ¬ 16 ∣ 65) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 65 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_66 (h4 : 4 ∣ 66) (h16 : ¬ 16 ∣ 66) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 66 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_67 (h4 : 4 ∣ 67) (h16 : ¬ 16 ∣ 67) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 67 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_68 (h4 : 4 ∣ 68) (h16 : ¬ 16 ∣ 68) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 68 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 8, 1, 0, by decide, by decide⟩
private theorem exists_69 (h4 : 4 ∣ 69) (h16 : ¬ 16 ∣ 69) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 69 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_70 (h4 : 4 ∣ 70) (h16 : ¬ 16 ∣ 70) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 70 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_71 (h4 : 4 ∣ 71) (h16 : ¬ 16 ∣ 71) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 71 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_72 (h4 : 4 ∣ 72) (h16 : ¬ 16 ∣ 72) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 72 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨2, 6, 3, 0, by decide, by decide⟩
private theorem exists_73 (h4 : 4 ∣ 73) (h16 : ¬ 16 ∣ 73) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 73 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_74 (h4 : 4 ∣ 74) (h16 : ¬ 16 ∣ 74) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 74 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_75 (h4 : 4 ∣ 75) (h16 : ¬ 16 ∣ 75) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 75 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_76 (h4 : 4 ∣ 76) (h16 : ¬ 16 ∣ 76) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 76 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 6, 4, 1, by decide, by decide⟩
private theorem exists_77 (h4 : 4 ∣ 77) (h16 : ¬ 16 ∣ 77) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 77 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_78 (h4 : 4 ∣ 78) (h16 : ¬ 16 ∣ 78) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 78 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_79 (h4 : 4 ∣ 79) (h16 : ¬ 16 ∣ 79) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 79 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_80 (h4 : 4 ∣ 80) (h16 : ¬ 16 ∣ 80) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 80 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_81 (h4 : 4 ∣ 81) (h16 : ¬ 16 ∣ 81) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 81 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_82 (h4 : 4 ∣ 82) (h16 : ¬ 16 ∣ 82) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 82 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_83 (h4 : 4 ∣ 83) (h16 : ¬ 16 ∣ 83) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 83 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_84 (h4 : 4 ∣ 84) (h16 : ¬ 16 ∣ 84) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 84 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 8, 3, 0, by decide, by decide⟩
private theorem exists_85 (h4 : 4 ∣ 85) (h16 : ¬ 16 ∣ 85) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 85 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_86 (h4 : 4 ∣ 86) (h16 : ¬ 16 ∣ 86) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 86 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_87 (h4 : 4 ∣ 87) (h16 : ¬ 16 ∣ 87) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 87 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_88 (h4 : 4 ∣ 88) (h16 : ¬ 16 ∣ 88) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 88 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 6, 5, 0, by decide, by decide⟩
private theorem exists_89 (h4 : 4 ∣ 89) (h16 : ¬ 16 ∣ 89) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 89 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_90 (h4 : 4 ∣ 90) (h16 : ¬ 16 ∣ 90) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 90 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_91 (h4 : 4 ∣ 91) (h16 : ¬ 16 ∣ 91) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 91 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_92 (h4 : 4 ∣ 92) (h16 : ¬ 16 ∣ 92) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 92 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 9, 2, 0, by decide, by decide⟩
private theorem exists_93 (h4 : 4 ∣ 93) (h16 : ¬ 16 ∣ 93) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 93 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_94 (h4 : 4 ∣ 94) (h16 : ¬ 16 ∣ 94) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 94 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_95 (h4 : 4 ∣ 95) (h16 : ¬ 16 ∣ 95) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 95 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_96 (h4 : 4 ∣ 96) (h16 : ¬ 16 ∣ 96) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 96 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_97 (h4 : 4 ∣ 97) (h16 : ¬ 16 ∣ 97) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 97 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_98 (h4 : 4 ∣ 98) (h16 : ¬ 16 ∣ 98) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 98 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_99 (h4 : 4 ∣ 99) (h16 : ¬ 16 ∣ 99) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 99 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_100 (h4 : 4 ∣ 100) (h16 : ¬ 16 ∣ 100) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 100 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 0, 7, 0, by decide, by decide⟩
private theorem exists_101 (h4 : 4 ∣ 101) (h16 : ¬ 16 ∣ 101) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 101 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_102 (h4 : 4 ∣ 102) (h16 : ¬ 16 ∣ 102) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 102 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_103 (h4 : 4 ∣ 103) (h16 : ¬ 16 ∣ 103) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 103 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_104 (h4 : 4 ∣ 104) (h16 : ¬ 16 ∣ 104) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 104 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 10, 1, 0, by decide, by decide⟩
private theorem exists_105 (h4 : 4 ∣ 105) (h16 : ¬ 16 ∣ 105) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 105 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_106 (h4 : 4 ∣ 106) (h16 : ¬ 16 ∣ 106) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 106 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_107 (h4 : 4 ∣ 107) (h16 : ¬ 16 ∣ 107) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 107 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_108 (h4 : 4 ∣ 108) (h16 : ¬ 16 ∣ 108) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 108 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 2, 6, 2, by decide, by decide⟩
private theorem exists_109 (h4 : 4 ∣ 109) (h16 : ¬ 16 ∣ 109) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 109 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_110 (h4 : 4 ∣ 110) (h16 : ¬ 16 ∣ 110) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 110 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_111 (h4 : 4 ∣ 111) (h16 : ¬ 16 ∣ 111) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 111 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_112 (h4 : 4 ∣ 112) (h16 : ¬ 16 ∣ 112) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 112 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_113 (h4 : 4 ∣ 113) (h16 : ¬ 16 ∣ 113) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 113 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_114 (h4 : 4 ∣ 114) (h16 : ¬ 16 ∣ 114) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 114 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_115 (h4 : 4 ∣ 115) (h16 : ¬ 16 ∣ 115) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 115 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_116 (h4 : 4 ∣ 116) (h16 : ¬ 16 ∣ 116) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 116 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 8, 5, 0, by decide, by decide⟩
private theorem exists_117 (h4 : 4 ∣ 117) (h16 : ¬ 16 ∣ 117) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 117 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_118 (h4 : 4 ∣ 118) (h16 : ¬ 16 ∣ 118) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 118 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_119 (h4 : 4 ∣ 119) (h16 : ¬ 16 ∣ 119) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 119 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_120 (h4 : 4 ∣ 120) (h16 : ¬ 16 ∣ 120) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 120 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 10, 3, 0, by decide, by decide⟩
private theorem exists_121 (h4 : 4 ∣ 121) (h16 : ¬ 16 ∣ 121) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 121 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_122 (h4 : 4 ∣ 122) (h16 : ¬ 16 ∣ 122) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 122 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_123 (h4 : 4 ∣ 123) (h16 : ¬ 16 ∣ 123) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 123 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_124 (h4 : 4 ∣ 124) (h16 : ¬ 16 ∣ 124) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 124 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 7, 6, 0, by decide, by decide⟩
private theorem exists_125 (h4 : 4 ∣ 125) (h16 : ¬ 16 ∣ 125) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 125 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_126 (h4 : 4 ∣ 126) (h16 : ¬ 16 ∣ 126) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 126 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_127 (h4 : 4 ∣ 127) (h16 : ¬ 16 ∣ 127) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 127 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_128 (h4 : 4 ∣ 128) (h16 : ¬ 16 ∣ 128) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 128 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_129 (h4 : 4 ∣ 129) (h16 : ¬ 16 ∣ 129) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 129 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_130 (h4 : 4 ∣ 130) (h16 : ¬ 16 ∣ 130) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 130 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_131 (h4 : 4 ∣ 131) (h16 : ¬ 16 ∣ 131) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 131 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_132 (h4 : 4 ∣ 132) (h16 : ¬ 16 ∣ 132) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 132 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 11, 2, 0, by decide, by decide⟩
private theorem exists_133 (h4 : 4 ∣ 133) (h16 : ¬ 16 ∣ 133) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 133 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_134 (h4 : 4 ∣ 134) (h16 : ¬ 16 ∣ 134) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 134 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_135 (h4 : 4 ∣ 135) (h16 : ¬ 16 ∣ 135) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 135 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_136 (h4 : 4 ∣ 136) (h16 : ¬ 16 ∣ 136) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 136 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 6, 7, 0, by decide, by decide⟩
private theorem exists_137 (h4 : 4 ∣ 137) (h16 : ¬ 16 ∣ 137) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 137 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_138 (h4 : 4 ∣ 138) (h16 : ¬ 16 ∣ 138) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 138 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_139 (h4 : 4 ∣ 139) (h16 : ¬ 16 ∣ 139) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 139 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_140 (h4 : 4 ∣ 140) (h16 : ¬ 16 ∣ 140) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 140 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 10, 4, 1, by decide, by decide⟩
private theorem exists_141 (h4 : 4 ∣ 141) (h16 : ¬ 16 ∣ 141) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 141 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_142 (h4 : 4 ∣ 142) (h16 : ¬ 16 ∣ 142) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 142 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_143 (h4 : 4 ∣ 143) (h16 : ¬ 16 ∣ 143) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 143 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_144 (h4 : 4 ∣ 144) (h16 : ¬ 16 ∣ 144) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 144 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_145 (h4 : 4 ∣ 145) (h16 : ¬ 16 ∣ 145) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 145 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_146 (h4 : 4 ∣ 146) (h16 : ¬ 16 ∣ 146) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 146 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_147 (h4 : 4 ∣ 147) (h16 : ¬ 16 ∣ 147) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 147 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_148 (h4 : 4 ∣ 148) (h16 : ¬ 16 ∣ 148) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 148 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 12, 1, 0, by decide, by decide⟩
private theorem exists_149 (h4 : 4 ∣ 149) (h16 : ¬ 16 ∣ 149) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 149 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_150 (h4 : 4 ∣ 150) (h16 : ¬ 16 ∣ 150) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 150 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_151 (h4 : 4 ∣ 151) (h16 : ¬ 16 ∣ 151) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 151 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_152 (h4 : 4 ∣ 152) (h16 : ¬ 16 ∣ 152) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 152 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 10, 5, 0, by decide, by decide⟩
private theorem exists_153 (h4 : 4 ∣ 153) (h16 : ¬ 16 ∣ 153) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 153 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_154 (h4 : 4 ∣ 154) (h16 : ¬ 16 ∣ 154) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 154 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_155 (h4 : 4 ∣ 155) (h16 : ¬ 16 ∣ 155) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 155 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_156 (h4 : 4 ∣ 156) (h16 : ¬ 16 ∣ 156) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 156 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 11, 4, 0, by decide, by decide⟩
private theorem exists_157 (h4 : 4 ∣ 157) (h16 : ¬ 16 ∣ 157) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 157 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_158 (h4 : 4 ∣ 158) (h16 : ¬ 16 ∣ 158) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 158 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_159 (h4 : 4 ∣ 159) (h16 : ¬ 16 ∣ 159) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 159 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_160 (h4 : 4 ∣ 160) (h16 : ¬ 16 ∣ 160) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 160 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_161 (h4 : 4 ∣ 161) (h16 : ¬ 16 ∣ 161) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 161 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_162 (h4 : 4 ∣ 162) (h16 : ¬ 16 ∣ 162) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 162 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_163 (h4 : 4 ∣ 163) (h16 : ¬ 16 ∣ 163) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 163 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_164 (h4 : 4 ∣ 164) (h16 : ¬ 16 ∣ 164) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 164 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 12, 3, 0, by decide, by decide⟩
private theorem exists_165 (h4 : 4 ∣ 165) (h16 : ¬ 16 ∣ 165) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 165 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_166 (h4 : 4 ∣ 166) (h16 : ¬ 16 ∣ 166) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 166 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_167 (h4 : 4 ∣ 167) (h16 : ¬ 16 ∣ 167) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 167 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_168 (h4 : 4 ∣ 168) (h16 : ¬ 16 ∣ 168) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 168 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 2, 9, 0, by decide, by decide⟩
private theorem exists_169 (h4 : 4 ∣ 169) (h16 : ¬ 16 ∣ 169) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 169 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_170 (h4 : 4 ∣ 170) (h16 : ¬ 16 ∣ 170) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 170 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_171 (h4 : 4 ∣ 171) (h16 : ¬ 16 ∣ 171) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 171 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_172 (h4 : 4 ∣ 172) (h16 : ¬ 16 ∣ 172) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 172 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 6, 8, 1, by decide, by decide⟩
private theorem exists_173 (h4 : 4 ∣ 173) (h16 : ¬ 16 ∣ 173) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 173 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_174 (h4 : 4 ∣ 174) (h16 : ¬ 16 ∣ 174) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 174 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_175 (h4 : 4 ∣ 175) (h16 : ¬ 16 ∣ 175) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 175 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_176 (h4 : 4 ∣ 176) (h16 : ¬ 16 ∣ 176) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 176 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_177 (h4 : 4 ∣ 177) (h16 : ¬ 16 ∣ 177) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 177 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_178 (h4 : 4 ∣ 178) (h16 : ¬ 16 ∣ 178) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 178 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_179 (h4 : 4 ∣ 179) (h16 : ¬ 16 ∣ 179) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 179 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_180 (h4 : 4 ∣ 180) (h16 : ¬ 16 ∣ 180) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 180 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 4, 9, 0, by decide, by decide⟩
private theorem exists_181 (h4 : 4 ∣ 181) (h16 : ¬ 16 ∣ 181) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 181 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_182 (h4 : 4 ∣ 182) (h16 : ¬ 16 ∣ 182) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 182 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_183 (h4 : 4 ∣ 183) (h16 : ¬ 16 ∣ 183) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 183 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_184 (h4 : 4 ∣ 184) (h16 : ¬ 16 ∣ 184) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 184 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 12, 4, 1, by decide, by decide⟩
private theorem exists_185 (h4 : 4 ∣ 185) (h16 : ¬ 16 ∣ 185) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 185 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_186 (h4 : 4 ∣ 186) (h16 : ¬ 16 ∣ 186) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 186 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_187 (h4 : 4 ∣ 187) (h16 : ¬ 16 ∣ 187) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 187 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_188 (h4 : 4 ∣ 188) (h16 : ¬ 16 ∣ 188) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 188 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 9, 7, 1, by decide, by decide⟩
private theorem exists_189 (h4 : 4 ∣ 189) (h16 : ¬ 16 ∣ 189) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 189 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_190 (h4 : 4 ∣ 190) (h16 : ¬ 16 ∣ 190) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 190 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_191 (h4 : 4 ∣ 191) (h16 : ¬ 16 ∣ 191) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 191 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_192 (h4 : 4 ∣ 192) (h16 : ¬ 16 ∣ 192) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 192 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_193 (h4 : 4 ∣ 193) (h16 : ¬ 16 ∣ 193) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 193 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_194 (h4 : 4 ∣ 194) (h16 : ¬ 16 ∣ 194) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 194 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_195 (h4 : 4 ∣ 195) (h16 : ¬ 16 ∣ 195) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 195 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_196 (h4 : 4 ∣ 196) (h16 : ¬ 16 ∣ 196) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 196 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 12, 5, 0, by decide, by decide⟩
private theorem exists_197 (h4 : 4 ∣ 197) (h16 : ¬ 16 ∣ 197) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 197 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_198 (h4 : 4 ∣ 198) (h16 : ¬ 16 ∣ 198) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 198 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_199 (h4 : 4 ∣ 199) (h16 : ¬ 16 ∣ 199) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 199 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_200 (h4 : 4 ∣ 200) (h16 : ¬ 16 ∣ 200) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 200 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 14, 1, 0, by decide, by decide⟩
private theorem exists_201 (h4 : 4 ∣ 201) (h16 : ¬ 16 ∣ 201) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 201 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_202 (h4 : 4 ∣ 202) (h16 : ¬ 16 ∣ 202) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 202 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_203 (h4 : 4 ∣ 203) (h16 : ¬ 16 ∣ 203) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 203 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_204 (h4 : 4 ∣ 204) (h16 : ¬ 16 ∣ 204) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 204 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 10, 6, 2, by decide, by decide⟩
private theorem exists_205 (h4 : 4 ∣ 205) (h16 : ¬ 16 ∣ 205) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 205 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_206 (h4 : 4 ∣ 206) (h16 : ¬ 16 ∣ 206) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 206 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_207 (h4 : 4 ∣ 207) (h16 : ¬ 16 ∣ 207) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 207 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_208 (h4 : 4 ∣ 208) (h16 : ¬ 16 ∣ 208) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 208 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_209 (h4 : 4 ∣ 209) (h16 : ¬ 16 ∣ 209) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 209 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_210 (h4 : 4 ∣ 210) (h16 : ¬ 16 ∣ 210) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 210 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_211 (h4 : 4 ∣ 211) (h16 : ¬ 16 ∣ 211) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 211 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_212 (h4 : 4 ∣ 212) (h16 : ¬ 16 ∣ 212) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 212 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 14, 2, 1, by decide, by decide⟩
private theorem exists_213 (h4 : 4 ∣ 213) (h16 : ¬ 16 ∣ 213) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 213 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_214 (h4 : 4 ∣ 214) (h16 : ¬ 16 ∣ 214) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 214 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_215 (h4 : 4 ∣ 215) (h16 : ¬ 16 ∣ 215) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 215 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_216 (h4 : 4 ∣ 216) (h16 : ¬ 16 ∣ 216) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 216 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 14, 3, 0, by decide, by decide⟩
private theorem exists_217 (h4 : 4 ∣ 217) (h16 : ¬ 16 ∣ 217) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 217 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_218 (h4 : 4 ∣ 218) (h16 : ¬ 16 ∣ 218) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 218 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_219 (h4 : 4 ∣ 219) (h16 : ¬ 16 ∣ 219) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 219 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_220 (h4 : 4 ∣ 220) (h16 : ¬ 16 ∣ 220) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 220 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 7, 9, 1, by decide, by decide⟩
private theorem exists_221 (h4 : 4 ∣ 221) (h16 : ¬ 16 ∣ 221) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 221 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_222 (h4 : 4 ∣ 222) (h16 : ¬ 16 ∣ 222) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 222 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_223 (h4 : 4 ∣ 223) (h16 : ¬ 16 ∣ 223) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 223 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_224 (h4 : 4 ∣ 224) (h16 : ¬ 16 ∣ 224) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 224 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_225 (h4 : 4 ∣ 225) (h16 : ¬ 16 ∣ 225) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 225 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_226 (h4 : 4 ∣ 226) (h16 : ¬ 16 ∣ 226) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 226 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_227 (h4 : 4 ∣ 227) (h16 : ¬ 16 ∣ 227) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 227 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_228 (h4 : 4 ∣ 228) (h16 : ¬ 16 ∣ 228) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 228 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 8, 9, 0, by decide, by decide⟩
private theorem exists_229 (h4 : 4 ∣ 229) (h16 : ¬ 16 ∣ 229) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 229 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_230 (h4 : 4 ∣ 230) (h16 : ¬ 16 ∣ 230) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 230 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_231 (h4 : 4 ∣ 231) (h16 : ¬ 16 ∣ 231) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 231 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_232 (h4 : 4 ∣ 232) (h16 : ¬ 16 ∣ 232) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 232 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 0, 10, 2, by decide, by decide⟩
private theorem exists_233 (h4 : 4 ∣ 233) (h16 : ¬ 16 ∣ 233) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 233 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_234 (h4 : 4 ∣ 234) (h16 : ¬ 16 ∣ 234) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 234 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_235 (h4 : 4 ∣ 235) (h16 : ¬ 16 ∣ 235) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 235 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_236 (h4 : 4 ∣ 236) (h16 : ¬ 16 ∣ 236) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 236 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 14, 4, 1, by decide, by decide⟩
private theorem exists_237 (h4 : 4 ∣ 237) (h16 : ¬ 16 ∣ 237) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 237 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_238 (h4 : 4 ∣ 238) (h16 : ¬ 16 ∣ 238) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 238 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_239 (h4 : 4 ∣ 239) (h16 : ¬ 16 ∣ 239) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 239 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_240 (h4 : 4 ∣ 240) (h16 : ¬ 16 ∣ 240) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 240 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_241 (h4 : 4 ∣ 241) (h16 : ¬ 16 ∣ 241) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 241 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_242 (h4 : 4 ∣ 242) (h16 : ¬ 16 ∣ 242) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 242 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_243 (h4 : 4 ∣ 243) (h16 : ¬ 16 ∣ 243) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 243 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_244 (h4 : 4 ∣ 244) (h16 : ¬ 16 ∣ 244) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 244 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 12, 7, 0, by decide, by decide⟩
private theorem exists_245 (h4 : 4 ∣ 245) (h16 : ¬ 16 ∣ 245) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 245 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_246 (h4 : 4 ∣ 246) (h16 : ¬ 16 ∣ 246) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 246 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_247 (h4 : 4 ∣ 247) (h16 : ¬ 16 ∣ 247) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 247 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_248 (h4 : 4 ∣ 248) (h16 : ¬ 16 ∣ 248) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 248 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 14, 5, 0, by decide, by decide⟩
private theorem exists_249 (h4 : 4 ∣ 249) (h16 : ¬ 16 ∣ 249) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 249 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_250 (h4 : 4 ∣ 250) (h16 : ¬ 16 ∣ 250) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 250 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_251 (h4 : 4 ∣ 251) (h16 : ¬ 16 ∣ 251) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 251 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_252 (h4 : 4 ∣ 252) (h16 : ¬ 16 ∣ 252) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 252 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 11, 8, 0, by decide, by decide⟩
private theorem exists_253 (h4 : 4 ∣ 253) (h16 : ¬ 16 ∣ 253) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 253 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_254 (h4 : 4 ∣ 254) (h16 : ¬ 16 ∣ 254) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 254 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_255 (h4 : 4 ∣ 255) (h16 : ¬ 16 ∣ 255) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 255 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_256 (h4 : 4 ∣ 256) (h16 : ¬ 16 ∣ 256) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 256 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_257 (h4 : 4 ∣ 257) (h16 : ¬ 16 ∣ 257) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 257 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_258 (h4 : 4 ∣ 258) (h16 : ¬ 16 ∣ 258) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 258 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_259 (h4 : 4 ∣ 259) (h16 : ¬ 16 ∣ 259) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 259 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_260 (h4 : 4 ∣ 260) (h16 : ¬ 16 ∣ 260) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 260 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 16, 1, 0, by decide, by decide⟩
private theorem exists_261 (h4 : 4 ∣ 261) (h16 : ¬ 16 ∣ 261) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 261 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_262 (h4 : 4 ∣ 262) (h16 : ¬ 16 ∣ 262) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 262 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_263 (h4 : 4 ∣ 263) (h16 : ¬ 16 ∣ 263) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 263 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_264 (h4 : 4 ∣ 264) (h16 : ¬ 16 ∣ 264) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 264 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 10, 9, 0, by decide, by decide⟩
private theorem exists_265 (h4 : 4 ∣ 265) (h16 : ¬ 16 ∣ 265) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 265 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_266 (h4 : 4 ∣ 266) (h16 : ¬ 16 ∣ 266) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 266 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_267 (h4 : 4 ∣ 267) (h16 : ¬ 16 ∣ 267) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 267 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_268 (h4 : 4 ∣ 268) (h16 : ¬ 16 ∣ 268) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 268 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 6, 10, 2, by decide, by decide⟩
private theorem exists_269 (h4 : 4 ∣ 269) (h16 : ¬ 16 ∣ 269) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 269 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_270 (h4 : 4 ∣ 270) (h16 : ¬ 16 ∣ 270) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 270 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_271 (h4 : 4 ∣ 271) (h16 : ¬ 16 ∣ 271) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 271 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_272 (h4 : 4 ∣ 272) (h16 : ¬ 16 ∣ 272) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 272 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_273 (h4 : 4 ∣ 273) (h16 : ¬ 16 ∣ 273) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 273 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_274 (h4 : 4 ∣ 274) (h16 : ¬ 16 ∣ 274) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 274 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_275 (h4 : 4 ∣ 275) (h16 : ¬ 16 ∣ 275) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 275 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_276 (h4 : 4 ∣ 276) (h16 : ¬ 16 ∣ 276) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 276 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 16, 3, 0, by decide, by decide⟩
private theorem exists_277 (h4 : 4 ∣ 277) (h16 : ¬ 16 ∣ 277) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 277 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_278 (h4 : 4 ∣ 278) (h16 : ¬ 16 ∣ 278) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 278 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_279 (h4 : 4 ∣ 279) (h16 : ¬ 16 ∣ 279) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 279 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_280 (h4 : 4 ∣ 280) (h16 : ¬ 16 ∣ 280) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 280 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 6, 11, 0, by decide, by decide⟩
private theorem exists_281 (h4 : 4 ∣ 281) (h16 : ¬ 16 ∣ 281) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 281 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_282 (h4 : 4 ∣ 282) (h16 : ¬ 16 ∣ 282) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 282 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_283 (h4 : 4 ∣ 283) (h16 : ¬ 16 ∣ 283) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 283 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_284 (h4 : 4 ∣ 284) (h16 : ¬ 16 ∣ 284) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 284 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨1, 9, 10, 0, by decide, by decide⟩
private theorem exists_285 (h4 : 4 ∣ 285) (h16 : ¬ 16 ∣ 285) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 285 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_286 (h4 : 4 ∣ 286) (h16 : ¬ 16 ∣ 286) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 286 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_287 (h4 : 4 ∣ 287) (h16 : ¬ 16 ∣ 287) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 287 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_288 (h4 : 4 ∣ 288) (h16 : ¬ 16 ∣ 288) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 288 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h16 (by omega)
private theorem exists_289 (h4 : 4 ∣ 289) (h16 : ¬ 16 ∣ 289) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 289 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_290 (h4 : 4 ∣ 290) (h16 : ¬ 16 ∣ 290) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 290 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_291 (h4 : 4 ∣ 291) (h16 : ¬ 16 ∣ 291) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 291 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_292 (h4 : 4 ∣ 292) (h16 : ¬ 16 ∣ 292) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 292 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 6, 8, 3, by decide, by decide⟩
private theorem exists_293 (h4 : 4 ∣ 293) (h16 : ¬ 16 ∣ 293) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 293 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_294 (h4 : 4 ∣ 294) (h16 : ¬ 16 ∣ 294) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 294 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_295 (h4 : 4 ∣ 295) (h16 : ¬ 16 ∣ 295) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 295 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_296 (h4 : 4 ∣ 296) (h16 : ¬ 16 ∣ 296) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 296 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 14, 7, 0, by decide, by decide⟩
private theorem exists_297 (h4 : 4 ∣ 297) (h16 : ¬ 16 ∣ 297) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 297 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_298 (h4 : 4 ∣ 298) (h16 : ¬ 16 ∣ 298) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 298 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_299 (h4 : 4 ∣ 299) (h16 : ¬ 16 ∣ 299) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 299 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  absurd h4 (by omega)
private theorem exists_300 (h4 : 4 ∣ 300) (h16 : ¬ 16 ∣ 300) : ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ 300 = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) :=
  ⟨0, 2, 12, 1, by decide, by decide⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_1 h4 h16
  · exact exists_2 h4 h16
  · exact exists_3 h4 h16
  · exact exists_4 h4 h16
  · exact exists_5 h4 h16
  · exact exists_6 h4 h16
  · exact exists_7 h4 h16
  · exact exists_8 h4 h16
  · exact exists_9 h4 h16
  · exact exists_10 h4 h16
  · exact exists_11 h4 h16
  · exact exists_12 h4 h16
  · exact exists_13 h4 h16
  · exact exists_14 h4 h16
  · exact exists_15 h4 h16
  · exact exists_16 h4 h16
  · exact exists_17 h4 h16
  · exact exists_18 h4 h16
  · exact exists_19 h4 h16
  · exact exists_20 h4 h16
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_21 h4 h16
  · exact exists_22 h4 h16
  · exact exists_23 h4 h16
  · exact exists_24 h4 h16
  · exact exists_25 h4 h16
  · exact exists_26 h4 h16
  · exact exists_27 h4 h16
  · exact exists_28 h4 h16
  · exact exists_29 h4 h16
  · exact exists_30 h4 h16
  · exact exists_31 h4 h16
  · exact exists_32 h4 h16
  · exact exists_33 h4 h16
  · exact exists_34 h4 h16
  · exact exists_35 h4 h16
  · exact exists_36 h4 h16
  · exact exists_37 h4 h16
  · exact exists_38 h4 h16
  · exact exists_39 h4 h16
  · exact exists_40 h4 h16
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_41 h4 h16
  · exact exists_42 h4 h16
  · exact exists_43 h4 h16
  · exact exists_44 h4 h16
  · exact exists_45 h4 h16
  · exact exists_46 h4 h16
  · exact exists_47 h4 h16
  · exact exists_48 h4 h16
  · exact exists_49 h4 h16
  · exact exists_50 h4 h16
  · exact exists_51 h4 h16
  · exact exists_52 h4 h16
  · exact exists_53 h4 h16
  · exact exists_54 h4 h16
  · exact exists_55 h4 h16
  · exact exists_56 h4 h16
  · exact exists_57 h4 h16
  · exact exists_58 h4 h16
  · exact exists_59 h4 h16
  · exact exists_60 h4 h16
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_61 h4 h16
  · exact exists_62 h4 h16
  · exact exists_63 h4 h16
  · exact exists_64 h4 h16
  · exact exists_65 h4 h16
  · exact exists_66 h4 h16
  · exact exists_67 h4 h16
  · exact exists_68 h4 h16
  · exact exists_69 h4 h16
  · exact exists_70 h4 h16
  · exact exists_71 h4 h16
  · exact exists_72 h4 h16
  · exact exists_73 h4 h16
  · exact exists_74 h4 h16
  · exact exists_75 h4 h16
  · exact exists_76 h4 h16
  · exact exists_77 h4 h16
  · exact exists_78 h4 h16
  · exact exists_79 h4 h16
  · exact exists_80 h4 h16
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_81 h4 h16
  · exact exists_82 h4 h16
  · exact exists_83 h4 h16
  · exact exists_84 h4 h16
  · exact exists_85 h4 h16
  · exact exists_86 h4 h16
  · exact exists_87 h4 h16
  · exact exists_88 h4 h16
  · exact exists_89 h4 h16
  · exact exists_90 h4 h16
  · exact exists_91 h4 h16
  · exact exists_92 h4 h16
  · exact exists_93 h4 h16
  · exact exists_94 h4 h16
  · exact exists_95 h4 h16
  · exact exists_96 h4 h16
  · exact exists_97 h4 h16
  · exact exists_98 h4 h16
  · exact exists_99 h4 h16
  · exact exists_100 h4 h16
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_101 h4 h16
  · exact exists_102 h4 h16
  · exact exists_103 h4 h16
  · exact exists_104 h4 h16
  · exact exists_105 h4 h16
  · exact exists_106 h4 h16
  · exact exists_107 h4 h16
  · exact exists_108 h4 h16
  · exact exists_109 h4 h16
  · exact exists_110 h4 h16
  · exact exists_111 h4 h16
  · exact exists_112 h4 h16
  · exact exists_113 h4 h16
  · exact exists_114 h4 h16
  · exact exists_115 h4 h16
  · exact exists_116 h4 h16
  · exact exists_117 h4 h16
  · exact exists_118 h4 h16
  · exact exists_119 h4 h16
  · exact exists_120 h4 h16
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_121 h4 h16
  · exact exists_122 h4 h16
  · exact exists_123 h4 h16
  · exact exists_124 h4 h16
  · exact exists_125 h4 h16
  · exact exists_126 h4 h16
  · exact exists_127 h4 h16
  · exact exists_128 h4 h16
  · exact exists_129 h4 h16
  · exact exists_130 h4 h16
  · exact exists_131 h4 h16
  · exact exists_132 h4 h16
  · exact exists_133 h4 h16
  · exact exists_134 h4 h16
  · exact exists_135 h4 h16
  · exact exists_136 h4 h16
  · exact exists_137 h4 h16
  · exact exists_138 h4 h16
  · exact exists_139 h4 h16
  · exact exists_140 h4 h16
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_141 h4 h16
  · exact exists_142 h4 h16
  · exact exists_143 h4 h16
  · exact exists_144 h4 h16
  · exact exists_145 h4 h16
  · exact exists_146 h4 h16
  · exact exists_147 h4 h16
  · exact exists_148 h4 h16
  · exact exists_149 h4 h16
  · exact exists_150 h4 h16
  · exact exists_151 h4 h16
  · exact exists_152 h4 h16
  · exact exists_153 h4 h16
  · exact exists_154 h4 h16
  · exact exists_155 h4 h16
  · exact exists_156 h4 h16
  · exact exists_157 h4 h16
  · exact exists_158 h4 h16
  · exact exists_159 h4 h16
  · exact exists_160 h4 h16
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_161 h4 h16
  · exact exists_162 h4 h16
  · exact exists_163 h4 h16
  · exact exists_164 h4 h16
  · exact exists_165 h4 h16
  · exact exists_166 h4 h16
  · exact exists_167 h4 h16
  · exact exists_168 h4 h16
  · exact exists_169 h4 h16
  · exact exists_170 h4 h16
  · exact exists_171 h4 h16
  · exact exists_172 h4 h16
  · exact exists_173 h4 h16
  · exact exists_174 h4 h16
  · exact exists_175 h4 h16
  · exact exists_176 h4 h16
  · exact exists_177 h4 h16
  · exact exists_178 h4 h16
  · exact exists_179 h4 h16
  · exact exists_180 h4 h16
private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_181 h4 h16
  · exact exists_182 h4 h16
  · exact exists_183 h4 h16
  · exact exists_184 h4 h16
  · exact exists_185 h4 h16
  · exact exists_186 h4 h16
  · exact exists_187 h4 h16
  · exact exists_188 h4 h16
  · exact exists_189 h4 h16
  · exact exists_190 h4 h16
  · exact exists_191 h4 h16
  · exact exists_192 h4 h16
  · exact exists_193 h4 h16
  · exact exists_194 h4 h16
  · exact exists_195 h4 h16
  · exact exists_196 h4 h16
  · exact exists_197 h4 h16
  · exact exists_198 h4 h16
  · exact exists_199 h4 h16
  · exact exists_200 h4 h16
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_201 h4 h16
  · exact exists_202 h4 h16
  · exact exists_203 h4 h16
  · exact exists_204 h4 h16
  · exact exists_205 h4 h16
  · exact exists_206 h4 h16
  · exact exists_207 h4 h16
  · exact exists_208 h4 h16
  · exact exists_209 h4 h16
  · exact exists_210 h4 h16
  · exact exists_211 h4 h16
  · exact exists_212 h4 h16
  · exact exists_213 h4 h16
  · exact exists_214 h4 h16
  · exact exists_215 h4 h16
  · exact exists_216 h4 h16
  · exact exists_217 h4 h16
  · exact exists_218 h4 h16
  · exact exists_219 h4 h16
  · exact exists_220 h4 h16
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_221 h4 h16
  · exact exists_222 h4 h16
  · exact exists_223 h4 h16
  · exact exists_224 h4 h16
  · exact exists_225 h4 h16
  · exact exists_226 h4 h16
  · exact exists_227 h4 h16
  · exact exists_228 h4 h16
  · exact exists_229 h4 h16
  · exact exists_230 h4 h16
  · exact exists_231 h4 h16
  · exact exists_232 h4 h16
  · exact exists_233 h4 h16
  · exact exists_234 h4 h16
  · exact exists_235 h4 h16
  · exact exists_236 h4 h16
  · exact exists_237 h4 h16
  · exact exists_238 h4 h16
  · exact exists_239 h4 h16
  · exact exists_240 h4 h16
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_241 h4 h16
  · exact exists_242 h4 h16
  · exact exists_243 h4 h16
  · exact exists_244 h4 h16
  · exact exists_245 h4 h16
  · exact exists_246 h4 h16
  · exact exists_247 h4 h16
  · exact exists_248 h4 h16
  · exact exists_249 h4 h16
  · exact exists_250 h4 h16
  · exact exists_251 h4 h16
  · exact exists_252 h4 h16
  · exact exists_253 h4 h16
  · exact exists_254 h4 h16
  · exact exists_255 h4 h16
  · exact exists_256 h4 h16
  · exact exists_257 h4 h16
  · exact exists_258 h4 h16
  · exact exists_259 h4 h16
  · exact exists_260 h4 h16
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_261 h4 h16
  · exact exists_262 h4 h16
  · exact exists_263 h4 h16
  · exact exists_264 h4 h16
  · exact exists_265 h4 h16
  · exact exists_266 h4 h16
  · exact exists_267 h4 h16
  · exact exists_268 h4 h16
  · exact exists_269 h4 h16
  · exact exists_270 h4 h16
  · exact exists_271 h4 h16
  · exact exists_272 h4 h16
  · exact exists_273 h4 h16
  · exact exists_274 h4 h16
  · exact exists_275 h4 h16
  · exact exists_276 h4 h16
  · exact exists_277 h4 h16
  · exact exists_278 h4 h16
  · exact exists_279 h4 h16
  · exact exists_280 h4 h16
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  interval_cases n
  · exact exists_281 h4 h16
  · exact exists_282 h4 h16
  · exact exists_283 h4 h16
  · exact exists_284 h4 h16
  · exact exists_285 h4 h16
  · exact exists_286 h4 h16
  · exact exists_287 h4 h16
  · exact exists_288 h4 h16
  · exact exists_289 h4 h16
  · exact exists_290 h4 h16
  · exact exists_291 h4 h16
  · exact exists_292 h4 h16
  · exact exists_293 h4 h16
  · exact exists_294 h4 h16
  · exact exists_295 h4 h16
  · exact exists_296 h4 h16
  · exact exists_297 h4 h16
  · exact exists_298 h4 h16
  · exact exists_299 h4 h16
  · exact exists_300 h4 h16

private theorem exists_of_range (n : ℕ) (hlo : 1 ≤ n) (hN : n ≤ 300) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n) :
    ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2) := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n hlo (Nat.lt_succ_iff.mp h21) h4 h16
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) h4 h16
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) h4 h16
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) h4 h16
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) h4 h16
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) h4 h16
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) h4 h16
  rcases Nat.lt_or_ge n 161 with h161 | h161
  · exact exists_block_141_160 n h141 (Nat.lt_succ_iff.mp h161) h4 h16
  rcases Nat.lt_or_ge n 181 with h181 | h181
  · exact exists_block_161_180 n h161 (Nat.lt_succ_iff.mp h181) h4 h16
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact exists_block_181_200 n h181 (Nat.lt_succ_iff.mp h201) h4 h16
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n h201 (Nat.lt_succ_iff.mp h221) h4 h16
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241) h4 h16
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261) h4 h16
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281) h4 h16
  exact exists_block_281_300 n h281 hN h4 h16

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 300 → 4 ∣ n → ¬ 16 ∣ n → ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 4 ∣ n → ¬ 16 ∣ n → ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2)

theorem H1_holds : H1 := by
  intro n h1 hN h4 h16
  exact exists_of_range n h1 hN h4 h16

theorem main : H1 → H2 → OMA.R_oeis_a350021_R2.H2 := by
  intro h1 h2 n hpos h4 h16
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h h4 h16
  · exact h1 n hpos h h4 h16

end OMA.R_oeis_a350021_R2_H2_R1
