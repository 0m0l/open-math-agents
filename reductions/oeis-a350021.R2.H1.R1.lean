import OMAReductions.R_oeis_a350021_R2
import Mathlib

/-
  Explicit witnesses for 1 ≤ n ≤ 300 of H1 of oeis-a350021.R2; n divisible by 4 are excluded by contradiction.
  The leftover is the same statement for n > 300.
-/

namespace OMA.R_oeis_a350021_R2_H1_R1

private theorem exists_1 (h4 : ¬ 4 ∣ 1) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 1 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 0, 1, 0, by decide, by decide⟩
private theorem exists_2 (h4 : ¬ 4 ∣ 2) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 2 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 1, 0, by decide, by decide⟩
private theorem exists_3 (h4 : ¬ 4 ∣ 3) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 3 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 1, 1, 0, by decide, by decide⟩
private theorem exists_4 (h4 : ¬ 4 ∣ 4) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 4 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_5 (h4 : ¬ 4 ∣ 5) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 5 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 2, 1, 0, by decide, by decide⟩
private theorem exists_6 (h4 : ¬ 4 ∣ 6) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 6 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 3, 0, by decide, by decide⟩
private theorem exists_7 (h4 : ¬ 4 ∣ 7) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 7 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 1, 3, 0, by decide, by decide⟩
private theorem exists_8 (h4 : ¬ 4 ∣ 8) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 8 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_9 (h4 : ¬ 4 ∣ 9) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 9 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 2, 3, 0, by decide, by decide⟩
private theorem exists_10 (h4 : ¬ 4 ∣ 10) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 10 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 1, 0, by decide, by decide⟩
private theorem exists_11 (h4 : ¬ 4 ∣ 11) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 11 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 4, 1, by decide, by decide⟩
private theorem exists_12 (h4 : ¬ 4 ∣ 12) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 12 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_13 (h4 : ¬ 4 ∣ 13) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 13 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 0, 5, 0, by decide, by decide⟩
private theorem exists_14 (h4 : ¬ 4 ∣ 14) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 14 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 3, 0, by decide, by decide⟩
private theorem exists_15 (h4 : ¬ 4 ∣ 15) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 15 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 3, 3, 0, by decide, by decide⟩
private theorem exists_16 (h4 : ¬ 4 ∣ 16) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 16 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_17 (h4 : ¬ 4 ∣ 17) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 17 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 4, 1, 0, by decide, by decide⟩
private theorem exists_18 (h4 : ¬ 4 ∣ 18) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 18 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 4, 1, 0, by decide, by decide⟩
private theorem exists_19 (h4 : ¬ 4 ∣ 19) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 19 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 4, 1, by decide, by decide⟩
private theorem exists_20 (h4 : ¬ 4 ∣ 20) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 20 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_21 (h4 : ¬ 4 ∣ 21) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 21 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 4, 3, 0, by decide, by decide⟩
private theorem exists_22 (h4 : ¬ 4 ∣ 22) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 22 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 5, 0, by decide, by decide⟩
private theorem exists_23 (h4 : ¬ 4 ∣ 23) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 23 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 3, 5, 0, by decide, by decide⟩
private theorem exists_24 (h4 : ¬ 4 ∣ 24) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 24 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_25 (h4 : ¬ 4 ∣ 25) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 25 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 0, 7, 0, by decide, by decide⟩
private theorem exists_26 (h4 : ¬ 4 ∣ 26) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 26 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 1, 0, by decide, by decide⟩
private theorem exists_27 (h4 : ¬ 4 ∣ 27) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 27 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 6, 2, by decide, by decide⟩
private theorem exists_28 (h4 : ¬ 4 ∣ 28) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 28 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_29 (h4 : ¬ 4 ∣ 29) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 29 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 4, 5, 0, by decide, by decide⟩
private theorem exists_30 (h4 : ¬ 4 ∣ 30) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 30 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 3, 0, by decide, by decide⟩
private theorem exists_31 (h4 : ¬ 4 ∣ 31) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 31 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 5, 3, 0, by decide, by decide⟩
private theorem exists_32 (h4 : ¬ 4 ∣ 32) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 32 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_33 (h4 : ¬ 4 ∣ 33) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 33 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 4, 4, 2, by decide, by decide⟩
private theorem exists_34 (h4 : ¬ 4 ∣ 34) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 34 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 7, 0, by decide, by decide⟩
private theorem exists_35 (h4 : ¬ 4 ∣ 35) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 35 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 4, 1, by decide, by decide⟩
private theorem exists_36 (h4 : ¬ 4 ∣ 36) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 36 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_37 (h4 : ¬ 4 ∣ 37) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 37 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 6, 1, 0, by decide, by decide⟩
private theorem exists_38 (h4 : ¬ 4 ∣ 38) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 38 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 5, 0, by decide, by decide⟩
private theorem exists_39 (h4 : ¬ 4 ∣ 39) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 39 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 5, 5, 0, by decide, by decide⟩
private theorem exists_40 (h4 : ¬ 4 ∣ 40) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 40 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_41 (h4 : ¬ 4 ∣ 41) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 41 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 6, 3, 0, by decide, by decide⟩
private theorem exists_42 (h4 : ¬ 4 ∣ 42) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 42 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 9, 0, by decide, by decide⟩
private theorem exists_43 (h4 : ¬ 4 ∣ 43) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 43 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 8, 1, by decide, by decide⟩
private theorem exists_44 (h4 : ¬ 4 ∣ 44) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 44 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_45 (h4 : ¬ 4 ∣ 45) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 45 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 2, 9, 0, by decide, by decide⟩
private theorem exists_46 (h4 : ¬ 4 ∣ 46) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 46 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 6, 4, 1, by decide, by decide⟩
private theorem exists_47 (h4 : ¬ 4 ∣ 47) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 47 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 6, 4, 1, by decide, by decide⟩
private theorem exists_48 (h4 : ¬ 4 ∣ 48) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 48 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_49 (h4 : ¬ 4 ∣ 49) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 49 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 6, 5, 0, by decide, by decide⟩
private theorem exists_50 (h4 : ¬ 4 ∣ 50) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 50 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 1, 0, by decide, by decide⟩
private theorem exists_51 (h4 : ¬ 4 ∣ 51) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 51 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 6, 2, by decide, by decide⟩
private theorem exists_52 (h4 : ¬ 4 ∣ 52) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 52 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_53 (h4 : ¬ 4 ∣ 53) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 53 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 2, 1, by decide, by decide⟩
private theorem exists_54 (h4 : ¬ 4 ∣ 54) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 54 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 3, 0, by decide, by decide⟩
private theorem exists_55 (h4 : ¬ 4 ∣ 55) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 55 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 7, 3, 0, by decide, by decide⟩
private theorem exists_56 (h4 : ¬ 4 ∣ 56) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 56 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_57 (h4 : ¬ 4 ∣ 57) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 57 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 4, 9, 0, by decide, by decide⟩
private theorem exists_58 (h4 : ¬ 4 ∣ 58) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 58 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 0, 10, 2, by decide, by decide⟩
private theorem exists_59 (h4 : ¬ 4 ∣ 59) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 59 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 4, 1, by decide, by decide⟩
private theorem exists_60 (h4 : ¬ 4 ∣ 60) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 60 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_61 (h4 : ¬ 4 ∣ 61) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 61 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 6, 7, 0, by decide, by decide⟩
private theorem exists_62 (h4 : ¬ 4 ∣ 62) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 62 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 5, 0, by decide, by decide⟩
private theorem exists_63 (h4 : ¬ 4 ∣ 63) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 63 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 7, 5, 0, by decide, by decide⟩
private theorem exists_64 (h4 : ¬ 4 ∣ 64) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 64 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_65 (h4 : ¬ 4 ∣ 65) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 65 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 8, 1, 0, by decide, by decide⟩
private theorem exists_66 (h4 : ¬ 4 ∣ 66) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 66 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 9, 0, by decide, by decide⟩
private theorem exists_67 (h4 : ¬ 4 ∣ 67) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 67 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 10, 2, by decide, by decide⟩
private theorem exists_68 (h4 : ¬ 4 ∣ 68) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 68 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_69 (h4 : ¬ 4 ∣ 69) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 69 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 8, 3, 0, by decide, by decide⟩
private theorem exists_70 (h4 : ¬ 4 ∣ 70) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 70 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 11, 0, by decide, by decide⟩
private theorem exists_71 (h4 : ¬ 4 ∣ 71) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 71 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 3, 11, 0, by decide, by decide⟩
private theorem exists_72 (h4 : ¬ 4 ∣ 72) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 72 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_73 (h4 : ¬ 4 ∣ 73) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 73 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 8, 3, by decide, by decide⟩
private theorem exists_74 (h4 : ¬ 4 ∣ 74) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 74 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 7, 0, by decide, by decide⟩
private theorem exists_75 (h4 : ¬ 4 ∣ 75) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 75 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 12, 1, by decide, by decide⟩
private theorem exists_76 (h4 : ¬ 4 ∣ 76) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 76 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_77 (h4 : ¬ 4 ∣ 77) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 77 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 8, 5, 0, by decide, by decide⟩
private theorem exists_78 (h4 : ¬ 4 ∣ 78) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 78 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 2, 12, 1, by decide, by decide⟩
private theorem exists_79 (h4 : ¬ 4 ∣ 79) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 79 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 2, 12, 1, by decide, by decide⟩
private theorem exists_80 (h4 : ¬ 4 ∣ 80) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 80 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_81 (h4 : ¬ 4 ∣ 81) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 81 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 12, 2, by decide, by decide⟩
private theorem exists_82 (h4 : ¬ 4 ∣ 82) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 82 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 1, 0, by decide, by decide⟩
private theorem exists_83 (h4 : ¬ 4 ∣ 83) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 83 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 8, 1, by decide, by decide⟩
private theorem exists_84 (h4 : ¬ 4 ∣ 84) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 84 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_85 (h4 : ¬ 4 ∣ 85) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 85 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 0, 13, 0, by decide, by decide⟩
private theorem exists_86 (h4 : ¬ 4 ∣ 86) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 86 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 3, 0, by decide, by decide⟩
private theorem exists_87 (h4 : ¬ 4 ∣ 87) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 87 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 9, 3, 0, by decide, by decide⟩
private theorem exists_88 (h4 : ¬ 4 ∣ 88) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 88 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_89 (h4 : ¬ 4 ∣ 89) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 89 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 8, 7, 0, by decide, by decide⟩
private theorem exists_90 (h4 : ¬ 4 ∣ 90) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 90 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 9, 0, by decide, by decide⟩
private theorem exists_91 (h4 : ¬ 4 ∣ 91) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 91 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 4, 1, by decide, by decide⟩
private theorem exists_92 (h4 : ¬ 4 ∣ 92) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 92 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_93 (h4 : ¬ 4 ∣ 93) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 93 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨2, 8, 5, 0, by decide, by decide⟩
private theorem exists_94 (h4 : ¬ 4 ∣ 94) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 94 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 5, 0, by decide, by decide⟩
private theorem exists_95 (h4 : ¬ 4 ∣ 95) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 95 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 9, 5, 0, by decide, by decide⟩
private theorem exists_96 (h4 : ¬ 4 ∣ 96) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 96 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_97 (h4 : ¬ 4 ∣ 97) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 97 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 6, 11, 0, by decide, by decide⟩
private theorem exists_98 (h4 : ¬ 4 ∣ 98) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 98 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 8, 8, 1, by decide, by decide⟩
private theorem exists_99 (h4 : ¬ 4 ∣ 99) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 99 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 12, 1, by decide, by decide⟩
private theorem exists_100 (h4 : ¬ 4 ∣ 100) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 100 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_101 (h4 : ¬ 4 ∣ 101) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 101 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 10, 1, 0, by decide, by decide⟩
private theorem exists_102 (h4 : ¬ 4 ∣ 102) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 102 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 10, 1, 0, by decide, by decide⟩
private theorem exists_103 (h4 : ¬ 4 ∣ 103) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 103 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨3, 3, 5, 0, by decide, by decide⟩
private theorem exists_104 (h4 : ¬ 4 ∣ 104) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 104 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_105 (h4 : ¬ 4 ∣ 105) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 105 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 10, 3, 0, by decide, by decide⟩
private theorem exists_106 (h4 : ¬ 4 ∣ 106) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 106 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 7, 0, by decide, by decide⟩
private theorem exists_107 (h4 : ¬ 4 ∣ 107) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 107 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 6, 2, by decide, by decide⟩
private theorem exists_108 (h4 : ¬ 4 ∣ 108) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 108 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_109 (h4 : ¬ 4 ∣ 109) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 109 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 14, 1, by decide, by decide⟩
private theorem exists_110 (h4 : ¬ 4 ∣ 110) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 110 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 11, 0, by decide, by decide⟩
private theorem exists_111 (h4 : ¬ 4 ∣ 111) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 111 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 7, 11, 0, by decide, by decide⟩
private theorem exists_112 (h4 : ¬ 4 ∣ 112) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 112 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_113 (h4 : ¬ 4 ∣ 113) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 113 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 10, 5, 0, by decide, by decide⟩
private theorem exists_114 (h4 : ¬ 4 ∣ 114) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 114 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 15, 0, by decide, by decide⟩
private theorem exists_115 (h4 : ¬ 4 ∣ 115) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 115 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 8, 1, by decide, by decide⟩
private theorem exists_116 (h4 : ¬ 4 ∣ 116) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 116 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_117 (h4 : ¬ 4 ∣ 117) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 117 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 2, 15, 0, by decide, by decide⟩
private theorem exists_118 (h4 : ¬ 4 ∣ 118) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 118 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 6, 10, 3, by decide, by decide⟩
private theorem exists_119 (h4 : ¬ 4 ∣ 119) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 119 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 6, 10, 3, by decide, by decide⟩
private theorem exists_120 (h4 : ¬ 4 ∣ 120) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 120 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_121 (h4 : ¬ 4 ∣ 121) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 121 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 6, 13, 0, by decide, by decide⟩
private theorem exists_122 (h4 : ¬ 4 ∣ 122) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 122 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 1, 0, by decide, by decide⟩
private theorem exists_123 (h4 : ¬ 4 ∣ 123) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 123 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 12, 1, by decide, by decide⟩
private theorem exists_124 (h4 : ¬ 4 ∣ 124) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 124 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_125 (h4 : ¬ 4 ∣ 125) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 125 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 10, 7, 0, by decide, by decide⟩
private theorem exists_126 (h4 : ¬ 4 ∣ 126) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 126 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 3, 0, by decide, by decide⟩
private theorem exists_127 (h4 : ¬ 4 ∣ 127) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 127 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 11, 3, 0, by decide, by decide⟩
private theorem exists_128 (h4 : ¬ 4 ∣ 128) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 128 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_129 (h4 : ¬ 4 ∣ 129) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 129 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 4, 15, 0, by decide, by decide⟩
private theorem exists_130 (h4 : ¬ 4 ∣ 130) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 130 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 0, 16, 1, by decide, by decide⟩
private theorem exists_131 (h4 : ¬ 4 ∣ 131) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 131 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 4, 1, by decide, by decide⟩
private theorem exists_132 (h4 : ¬ 4 ∣ 132) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 132 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_133 (h4 : ¬ 4 ∣ 133) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 133 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 10, 1, by decide, by decide⟩
private theorem exists_134 (h4 : ¬ 4 ∣ 134) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 134 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 5, 0, by decide, by decide⟩
private theorem exists_135 (h4 : ¬ 4 ∣ 135) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 135 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 11, 5, 0, by decide, by decide⟩
private theorem exists_136 (h4 : ¬ 4 ∣ 136) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 136 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_137 (h4 : ¬ 4 ∣ 137) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 137 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 4, 2, by decide, by decide⟩
private theorem exists_138 (h4 : ¬ 4 ∣ 138) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 138 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 15, 0, by decide, by decide⟩
private theorem exists_139 (h4 : ¬ 4 ∣ 139) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 139 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 16, 1, by decide, by decide⟩
private theorem exists_140 (h4 : ¬ 4 ∣ 140) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 140 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_141 (h4 : ¬ 4 ∣ 141) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 141 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 10, 9, 0, by decide, by decide⟩
private theorem exists_142 (h4 : ¬ 4 ∣ 142) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 142 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 11, 0, by decide, by decide⟩
private theorem exists_143 (h4 : ¬ 4 ∣ 143) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 143 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 9, 11, 0, by decide, by decide⟩
private theorem exists_144 (h4 : ¬ 4 ∣ 144) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 144 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_145 (h4 : ¬ 4 ∣ 145) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 145 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 12, 1, 0, by decide, by decide⟩
private theorem exists_146 (h4 : ¬ 4 ∣ 146) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 146 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 7, 0, by decide, by decide⟩
private theorem exists_147 (h4 : ¬ 4 ∣ 147) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 147 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 6, 2, by decide, by decide⟩
private theorem exists_148 (h4 : ¬ 4 ∣ 148) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 148 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_149 (h4 : ¬ 4 ∣ 149) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 149 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 12, 3, 0, by decide, by decide⟩
private theorem exists_150 (h4 : ¬ 4 ∣ 150) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 150 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 12, 3, 0, by decide, by decide⟩
private theorem exists_151 (h4 : ¬ 4 ∣ 151) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 151 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨3, 3, 11, 0, by decide, by decide⟩
private theorem exists_152 (h4 : ¬ 4 ∣ 152) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 152 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_153 (h4 : ¬ 4 ∣ 153) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 153 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 12, 3, by decide, by decide⟩
private theorem exists_154 (h4 : ¬ 4 ∣ 154) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 154 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 17, 0, by decide, by decide⟩
private theorem exists_155 (h4 : ¬ 4 ∣ 155) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 155 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 8, 1, by decide, by decide⟩
private theorem exists_156 (h4 : ¬ 4 ∣ 156) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 156 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_157 (h4 : ¬ 4 ∣ 157) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 157 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 12, 5, 0, by decide, by decide⟩
private theorem exists_158 (h4 : ¬ 4 ∣ 158) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 158 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 10, 10, 2, by decide, by decide⟩
private theorem exists_159 (h4 : ¬ 4 ∣ 159) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 159 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 10, 10, 2, by decide, by decide⟩
private theorem exists_160 (h4 : ¬ 4 ∣ 160) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 160 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_161 (h4 : ¬ 4 ∣ 161) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 161 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 10, 11, 0, by decide, by decide⟩
private theorem exists_162 (h4 : ¬ 4 ∣ 162) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 162 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 9, 0, by decide, by decide⟩
private theorem exists_163 (h4 : ¬ 4 ∣ 163) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 163 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 10, 3, by decide, by decide⟩
private theorem exists_164 (h4 : ¬ 4 ∣ 164) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 164 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_165 (h4 : ¬ 4 ∣ 165) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 165 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 18, 1, by decide, by decide⟩
private theorem exists_166 (h4 : ¬ 4 ∣ 166) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 166 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 13, 0, by decide, by decide⟩
private theorem exists_167 (h4 : ¬ 4 ∣ 167) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 167 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 9, 13, 0, by decide, by decide⟩
private theorem exists_168 (h4 : ¬ 4 ∣ 168) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 168 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_169 (h4 : ¬ 4 ∣ 169) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 169 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 12, 7, 0, by decide, by decide⟩
private theorem exists_170 (h4 : ¬ 4 ∣ 170) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 170 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 1, 0, by decide, by decide⟩
private theorem exists_171 (h4 : ¬ 4 ∣ 171) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 171 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 18, 2, by decide, by decide⟩
private theorem exists_172 (h4 : ¬ 4 ∣ 172) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 172 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_173 (h4 : ¬ 4 ∣ 173) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 173 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 2, 1, by decide, by decide⟩
private theorem exists_174 (h4 : ¬ 4 ∣ 174) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 174 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 3, 0, by decide, by decide⟩
private theorem exists_175 (h4 : ¬ 4 ∣ 175) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 175 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 13, 3, 0, by decide, by decide⟩
private theorem exists_176 (h4 : ¬ 4 ∣ 176) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 176 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_177 (h4 : ¬ 4 ∣ 177) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 177 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 8, 15, 0, by decide, by decide⟩
private theorem exists_178 (h4 : ¬ 4 ∣ 178) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 178 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 12, 8, 1, by decide, by decide⟩
private theorem exists_179 (h4 : ¬ 4 ∣ 179) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 179 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 4, 1, by decide, by decide⟩
private theorem exists_180 (h4 : ¬ 4 ∣ 180) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 180 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_181 (h4 : ¬ 4 ∣ 181) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 181 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 6, 17, 0, by decide, by decide⟩
private theorem exists_182 (h4 : ¬ 4 ∣ 182) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 182 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 5, 0, by decide, by decide⟩
private theorem exists_183 (h4 : ¬ 4 ∣ 183) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 183 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 13, 5, 0, by decide, by decide⟩
private theorem exists_184 (h4 : ¬ 4 ∣ 184) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 184 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_185 (h4 : ¬ 4 ∣ 185) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 185 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 12, 9, 0, by decide, by decide⟩
private theorem exists_186 (h4 : ¬ 4 ∣ 186) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 186 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 4, 18, 2, by decide, by decide⟩
private theorem exists_187 (h4 : ¬ 4 ∣ 187) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 187 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 14, 2, by decide, by decide⟩
private theorem exists_188 (h4 : ¬ 4 ∣ 188) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 188 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_189 (h4 : ¬ 4 ∣ 189) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 189 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 6, 1, by decide, by decide⟩
private theorem exists_190 (h4 : ¬ 4 ∣ 190) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 190 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 19, 0, by decide, by decide⟩
private theorem exists_191 (h4 : ¬ 4 ∣ 191) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 191 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 3, 19, 0, by decide, by decide⟩
private theorem exists_192 (h4 : ¬ 4 ∣ 192) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 192 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_193 (h4 : ¬ 4 ∣ 193) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 193 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨2, 8, 15, 0, by decide, by decide⟩
private theorem exists_194 (h4 : ¬ 4 ∣ 194) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 194 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 7, 0, by decide, by decide⟩
private theorem exists_195 (h4 : ¬ 4 ∣ 195) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 195 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 12, 1, by decide, by decide⟩
private theorem exists_196 (h4 : ¬ 4 ∣ 196) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 196 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_197 (h4 : ¬ 4 ∣ 197) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 197 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 14, 1, 0, by decide, by decide⟩
private theorem exists_198 (h4 : ¬ 4 ∣ 198) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 198 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 2, 18, 3, by decide, by decide⟩
private theorem exists_199 (h4 : ¬ 4 ∣ 199) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 199 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 2, 18, 3, by decide, by decide⟩
private theorem exists_200 (h4 : ¬ 4 ∣ 200) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 200 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_201 (h4 : ¬ 4 ∣ 201) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 201 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 14, 3, 0, by decide, by decide⟩
private theorem exists_202 (h4 : ¬ 4 ∣ 202) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 202 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 0, 20, 1, by decide, by decide⟩
private theorem exists_203 (h4 : ¬ 4 ∣ 203) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 203 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 8, 1, by decide, by decide⟩
private theorem exists_204 (h4 : ¬ 4 ∣ 204) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 204 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_205 (h4 : ¬ 4 ∣ 205) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 205 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 12, 11, 0, by decide, by decide⟩
private theorem exists_206 (h4 : ¬ 4 ∣ 206) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 206 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 13, 0, by decide, by decide⟩
private theorem exists_207 (h4 : ¬ 4 ∣ 207) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 207 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 11, 13, 0, by decide, by decide⟩
private theorem exists_208 (h4 : ¬ 4 ∣ 208) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 208 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_209 (h4 : ¬ 4 ∣ 209) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 209 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 14, 5, 0, by decide, by decide⟩
private theorem exists_210 (h4 : ¬ 4 ∣ 210) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 210 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 9, 0, by decide, by decide⟩
private theorem exists_211 (h4 : ¬ 4 ∣ 211) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 211 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 16, 1, by decide, by decide⟩
private theorem exists_212 (h4 : ¬ 4 ∣ 212) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 212 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_213 (h4 : ¬ 4 ∣ 213) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 213 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 10, 15, 0, by decide, by decide⟩
private theorem exists_214 (h4 : ¬ 4 ∣ 214) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 214 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 10, 15, 0, by decide, by decide⟩
private theorem exists_215 (h4 : ¬ 4 ∣ 215) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 215 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨3, 11, 5, 0, by decide, by decide⟩
private theorem exists_216 (h4 : ¬ 4 ∣ 216) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 216 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_217 (h4 : ¬ 4 ∣ 217) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 217 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 6, 19, 0, by decide, by decide⟩
private theorem exists_218 (h4 : ¬ 4 ∣ 218) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 218 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 12, 12, 1, by decide, by decide⟩
private theorem exists_219 (h4 : ¬ 4 ∣ 219) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 219 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 18, 2, by decide, by decide⟩
private theorem exists_220 (h4 : ¬ 4 ∣ 220) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 220 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_221 (h4 : ¬ 4 ∣ 221) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 221 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 14, 7, 0, by decide, by decide⟩
private theorem exists_222 (h4 : ¬ 4 ∣ 222) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 222 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 21, 0, by decide, by decide⟩
private theorem exists_223 (h4 : ¬ 4 ∣ 223) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 223 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 1, 21, 0, by decide, by decide⟩
private theorem exists_224 (h4 : ¬ 4 ∣ 224) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 224 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_225 (h4 : ¬ 4 ∣ 225) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 225 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 2, 21, 0, by decide, by decide⟩
private theorem exists_226 (h4 : ¬ 4 ∣ 226) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 226 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 15, 1, 0, by decide, by decide⟩
private theorem exists_227 (h4 : ¬ 4 ∣ 227) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 227 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 20, 1, by decide, by decide⟩
private theorem exists_228 (h4 : ¬ 4 ∣ 228) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 228 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_229 (h4 : ¬ 4 ∣ 229) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 229 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 12, 13, 0, by decide, by decide⟩
private theorem exists_230 (h4 : ¬ 4 ∣ 230) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 230 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 15, 3, 0, by decide, by decide⟩
private theorem exists_231 (h4 : ¬ 4 ∣ 231) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 231 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 15, 3, 0, by decide, by decide⟩
private theorem exists_232 (h4 : ¬ 4 ∣ 232) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 232 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_233 (h4 : ¬ 4 ∣ 233) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 233 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 20, 2, by decide, by decide⟩
private theorem exists_234 (h4 : ¬ 4 ∣ 234) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 234 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 15, 0, by decide, by decide⟩
private theorem exists_235 (h4 : ¬ 4 ∣ 235) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 235 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 15, 4, 1, by decide, by decide⟩
private theorem exists_236 (h4 : ¬ 4 ∣ 236) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 236 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_237 (h4 : ¬ 4 ∣ 237) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 237 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 14, 9, 0, by decide, by decide⟩
private theorem exists_238 (h4 : ¬ 4 ∣ 238) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 238 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 15, 5, 0, by decide, by decide⟩
private theorem exists_239 (h4 : ¬ 4 ∣ 239) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 239 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 15, 5, 0, by decide, by decide⟩
private theorem exists_240 (h4 : ¬ 4 ∣ 240) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 240 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_241 (h4 : ¬ 4 ∣ 241) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 241 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 15, 4, 2, by decide, by decide⟩
private theorem exists_242 (h4 : ¬ 4 ∣ 242) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 242 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 15, 4, 2, by decide, by decide⟩
private theorem exists_243 (h4 : ¬ 4 ∣ 243) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 243 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 12, 1, by decide, by decide⟩
private theorem exists_244 (h4 : ¬ 4 ∣ 244) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 244 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_245 (h4 : ¬ 4 ∣ 245) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 245 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 10, 17, 0, by decide, by decide⟩
private theorem exists_246 (h4 : ¬ 4 ∣ 246) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 246 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 5, 21, 0, by decide, by decide⟩
private theorem exists_247 (h4 : ¬ 4 ∣ 247) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 247 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 5, 21, 0, by decide, by decide⟩
private theorem exists_248 (h4 : ¬ 4 ∣ 248) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 248 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_249 (h4 : ¬ 4 ∣ 249) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 249 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 12, 2, by decide, by decide⟩
private theorem exists_250 (h4 : ¬ 4 ∣ 250) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 250 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 15, 7, 0, by decide, by decide⟩
private theorem exists_251 (h4 : ¬ 4 ∣ 251) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 251 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 11, 16, 1, by decide, by decide⟩
private theorem exists_252 (h4 : ¬ 4 ∣ 252) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 252 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_253 (h4 : ¬ 4 ∣ 253) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 253 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 22, 1, by decide, by decide⟩
private theorem exists_254 (h4 : ¬ 4 ∣ 254) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 254 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 13, 0, by decide, by decide⟩
private theorem exists_255 (h4 : ¬ 4 ∣ 255) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 255 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 13, 13, 0, by decide, by decide⟩
private theorem exists_256 (h4 : ¬ 4 ∣ 256) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 256 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_257 (h4 : ¬ 4 ∣ 257) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 257 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 16, 1, 0, by decide, by decide⟩
private theorem exists_258 (h4 : ¬ 4 ∣ 258) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 258 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 8, 18, 3, by decide, by decide⟩
private theorem exists_259 (h4 : ¬ 4 ∣ 259) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 259 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 15, 8, 1, by decide, by decide⟩
private theorem exists_260 (h4 : ¬ 4 ∣ 260) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 260 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_261 (h4 : ¬ 4 ∣ 261) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 261 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 16, 3, 0, by decide, by decide⟩
private theorem exists_262 (h4 : ¬ 4 ∣ 262) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 262 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 19, 0, by decide, by decide⟩
private theorem exists_263 (h4 : ¬ 4 ∣ 263) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 263 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 9, 19, 0, by decide, by decide⟩
private theorem exists_264 (h4 : ¬ 4 ∣ 264) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 264 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_265 (h4 : ¬ 4 ∣ 265) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 265 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 0, 23, 0, by decide, by decide⟩
private theorem exists_266 (h4 : ¬ 4 ∣ 266) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 266 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 15, 9, 0, by decide, by decide⟩
private theorem exists_267 (h4 : ¬ 4 ∣ 267) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 267 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 15, 9, 0, by decide, by decide⟩
private theorem exists_268 (h4 : ¬ 4 ∣ 268) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 268 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_269 (h4 : ¬ 4 ∣ 269) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 269 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 16, 5, 0, by decide, by decide⟩
private theorem exists_270 (h4 : ¬ 4 ∣ 270) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 270 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 7, 21, 0, by decide, by decide⟩
private theorem exists_271 (h4 : ¬ 4 ∣ 271) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 271 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 7, 21, 0, by decide, by decide⟩
private theorem exists_272 (h4 : ¬ 4 ∣ 272) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 272 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_273 (h4 : ¬ 4 ∣ 273) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 273 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 12, 3, by decide, by decide⟩
private theorem exists_274 (h4 : ¬ 4 ∣ 274) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 274 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 3, 23, 0, by decide, by decide⟩
private theorem exists_275 (h4 : ¬ 4 ∣ 275) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 275 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 14, 2, by decide, by decide⟩
private theorem exists_276 (h4 : ¬ 4 ∣ 276) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 276 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_277 (h4 : ¬ 4 ∣ 277) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 277 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 15, 10, 1, by decide, by decide⟩
private theorem exists_278 (h4 : ¬ 4 ∣ 278) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 278 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 14, 10, 3, by decide, by decide⟩
private theorem exists_279 (h4 : ¬ 4 ∣ 279) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 279 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 14, 10, 3, by decide, by decide⟩
private theorem exists_280 (h4 : ¬ 4 ∣ 280) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 280 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_281 (h4 : ¬ 4 ∣ 281) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 281 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 16, 7, 0, by decide, by decide⟩
private theorem exists_282 (h4 : ¬ 4 ∣ 282) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 282 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 13, 15, 0, by decide, by decide⟩
private theorem exists_283 (h4 : ¬ 4 ∣ 283) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 283 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 9, 20, 1, by decide, by decide⟩
private theorem exists_284 (h4 : ¬ 4 ∣ 284) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 284 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_285 (h4 : ¬ 4 ∣ 285) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 285 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 8, 21, 0, by decide, by decide⟩
private theorem exists_286 (h4 : ¬ 4 ∣ 286) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 286 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 15, 11, 0, by decide, by decide⟩
private theorem exists_287 (h4 : ¬ 4 ∣ 287) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 287 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 15, 11, 0, by decide, by decide⟩
private theorem exists_288 (h4 : ¬ 4 ∣ 288) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 288 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_289 (h4 : ¬ 4 ∣ 289) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 289 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 12, 17, 0, by decide, by decide⟩
private theorem exists_290 (h4 : ¬ 4 ∣ 290) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 290 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 17, 1, 0, by decide, by decide⟩
private theorem exists_291 (h4 : ¬ 4 ∣ 291) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 291 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 1, 24, 1, by decide, by decide⟩
private theorem exists_292 (h4 : ¬ 4 ∣ 292) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 292 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_293 (h4 : ¬ 4 ∣ 293) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 293 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 17, 2, 1, by decide, by decide⟩
private theorem exists_294 (h4 : ¬ 4 ∣ 294) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 294 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 17, 3, 0, by decide, by decide⟩
private theorem exists_295 (h4 : ¬ 4 ∣ 295) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 295 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 17, 3, 0, by decide, by decide⟩
private theorem exists_296 (h4 : ¬ 4 ∣ 296) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 296 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_297 (h4 : ¬ 4 ∣ 297) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 297 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 16, 9, 0, by decide, by decide⟩
private theorem exists_298 (h4 : ¬ 4 ∣ 298) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 298 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨1, 16, 9, 0, by decide, by decide⟩
private theorem exists_299 (h4 : ¬ 4 ∣ 299) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 299 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  ⟨0, 17, 4, 1, by decide, by decide⟩
private theorem exists_300 (h4 : ¬ 4 ∣ 300) : ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * 300 = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 :=
  absurd h4 (by omega)
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_1 h4
  · exact exists_2 h4
  · exact exists_3 h4
  · exact exists_4 h4
  · exact exists_5 h4
  · exact exists_6 h4
  · exact exists_7 h4
  · exact exists_8 h4
  · exact exists_9 h4
  · exact exists_10 h4
  · exact exists_11 h4
  · exact exists_12 h4
  · exact exists_13 h4
  · exact exists_14 h4
  · exact exists_15 h4
  · exact exists_16 h4
  · exact exists_17 h4
  · exact exists_18 h4
  · exact exists_19 h4
  · exact exists_20 h4
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_21 h4
  · exact exists_22 h4
  · exact exists_23 h4
  · exact exists_24 h4
  · exact exists_25 h4
  · exact exists_26 h4
  · exact exists_27 h4
  · exact exists_28 h4
  · exact exists_29 h4
  · exact exists_30 h4
  · exact exists_31 h4
  · exact exists_32 h4
  · exact exists_33 h4
  · exact exists_34 h4
  · exact exists_35 h4
  · exact exists_36 h4
  · exact exists_37 h4
  · exact exists_38 h4
  · exact exists_39 h4
  · exact exists_40 h4
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_41 h4
  · exact exists_42 h4
  · exact exists_43 h4
  · exact exists_44 h4
  · exact exists_45 h4
  · exact exists_46 h4
  · exact exists_47 h4
  · exact exists_48 h4
  · exact exists_49 h4
  · exact exists_50 h4
  · exact exists_51 h4
  · exact exists_52 h4
  · exact exists_53 h4
  · exact exists_54 h4
  · exact exists_55 h4
  · exact exists_56 h4
  · exact exists_57 h4
  · exact exists_58 h4
  · exact exists_59 h4
  · exact exists_60 h4
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_61 h4
  · exact exists_62 h4
  · exact exists_63 h4
  · exact exists_64 h4
  · exact exists_65 h4
  · exact exists_66 h4
  · exact exists_67 h4
  · exact exists_68 h4
  · exact exists_69 h4
  · exact exists_70 h4
  · exact exists_71 h4
  · exact exists_72 h4
  · exact exists_73 h4
  · exact exists_74 h4
  · exact exists_75 h4
  · exact exists_76 h4
  · exact exists_77 h4
  · exact exists_78 h4
  · exact exists_79 h4
  · exact exists_80 h4
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_81 h4
  · exact exists_82 h4
  · exact exists_83 h4
  · exact exists_84 h4
  · exact exists_85 h4
  · exact exists_86 h4
  · exact exists_87 h4
  · exact exists_88 h4
  · exact exists_89 h4
  · exact exists_90 h4
  · exact exists_91 h4
  · exact exists_92 h4
  · exact exists_93 h4
  · exact exists_94 h4
  · exact exists_95 h4
  · exact exists_96 h4
  · exact exists_97 h4
  · exact exists_98 h4
  · exact exists_99 h4
  · exact exists_100 h4
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_101 h4
  · exact exists_102 h4
  · exact exists_103 h4
  · exact exists_104 h4
  · exact exists_105 h4
  · exact exists_106 h4
  · exact exists_107 h4
  · exact exists_108 h4
  · exact exists_109 h4
  · exact exists_110 h4
  · exact exists_111 h4
  · exact exists_112 h4
  · exact exists_113 h4
  · exact exists_114 h4
  · exact exists_115 h4
  · exact exists_116 h4
  · exact exists_117 h4
  · exact exists_118 h4
  · exact exists_119 h4
  · exact exists_120 h4
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_121 h4
  · exact exists_122 h4
  · exact exists_123 h4
  · exact exists_124 h4
  · exact exists_125 h4
  · exact exists_126 h4
  · exact exists_127 h4
  · exact exists_128 h4
  · exact exists_129 h4
  · exact exists_130 h4
  · exact exists_131 h4
  · exact exists_132 h4
  · exact exists_133 h4
  · exact exists_134 h4
  · exact exists_135 h4
  · exact exists_136 h4
  · exact exists_137 h4
  · exact exists_138 h4
  · exact exists_139 h4
  · exact exists_140 h4
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_141 h4
  · exact exists_142 h4
  · exact exists_143 h4
  · exact exists_144 h4
  · exact exists_145 h4
  · exact exists_146 h4
  · exact exists_147 h4
  · exact exists_148 h4
  · exact exists_149 h4
  · exact exists_150 h4
  · exact exists_151 h4
  · exact exists_152 h4
  · exact exists_153 h4
  · exact exists_154 h4
  · exact exists_155 h4
  · exact exists_156 h4
  · exact exists_157 h4
  · exact exists_158 h4
  · exact exists_159 h4
  · exact exists_160 h4
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_161 h4
  · exact exists_162 h4
  · exact exists_163 h4
  · exact exists_164 h4
  · exact exists_165 h4
  · exact exists_166 h4
  · exact exists_167 h4
  · exact exists_168 h4
  · exact exists_169 h4
  · exact exists_170 h4
  · exact exists_171 h4
  · exact exists_172 h4
  · exact exists_173 h4
  · exact exists_174 h4
  · exact exists_175 h4
  · exact exists_176 h4
  · exact exists_177 h4
  · exact exists_178 h4
  · exact exists_179 h4
  · exact exists_180 h4
private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_181 h4
  · exact exists_182 h4
  · exact exists_183 h4
  · exact exists_184 h4
  · exact exists_185 h4
  · exact exists_186 h4
  · exact exists_187 h4
  · exact exists_188 h4
  · exact exists_189 h4
  · exact exists_190 h4
  · exact exists_191 h4
  · exact exists_192 h4
  · exact exists_193 h4
  · exact exists_194 h4
  · exact exists_195 h4
  · exact exists_196 h4
  · exact exists_197 h4
  · exact exists_198 h4
  · exact exists_199 h4
  · exact exists_200 h4
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_201 h4
  · exact exists_202 h4
  · exact exists_203 h4
  · exact exists_204 h4
  · exact exists_205 h4
  · exact exists_206 h4
  · exact exists_207 h4
  · exact exists_208 h4
  · exact exists_209 h4
  · exact exists_210 h4
  · exact exists_211 h4
  · exact exists_212 h4
  · exact exists_213 h4
  · exact exists_214 h4
  · exact exists_215 h4
  · exact exists_216 h4
  · exact exists_217 h4
  · exact exists_218 h4
  · exact exists_219 h4
  · exact exists_220 h4
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_221 h4
  · exact exists_222 h4
  · exact exists_223 h4
  · exact exists_224 h4
  · exact exists_225 h4
  · exact exists_226 h4
  · exact exists_227 h4
  · exact exists_228 h4
  · exact exists_229 h4
  · exact exists_230 h4
  · exact exists_231 h4
  · exact exists_232 h4
  · exact exists_233 h4
  · exact exists_234 h4
  · exact exists_235 h4
  · exact exists_236 h4
  · exact exists_237 h4
  · exact exists_238 h4
  · exact exists_239 h4
  · exact exists_240 h4
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_241 h4
  · exact exists_242 h4
  · exact exists_243 h4
  · exact exists_244 h4
  · exact exists_245 h4
  · exact exists_246 h4
  · exact exists_247 h4
  · exact exists_248 h4
  · exact exists_249 h4
  · exact exists_250 h4
  · exact exists_251 h4
  · exact exists_252 h4
  · exact exists_253 h4
  · exact exists_254 h4
  · exact exists_255 h4
  · exact exists_256 h4
  · exact exists_257 h4
  · exact exists_258 h4
  · exact exists_259 h4
  · exact exists_260 h4
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_261 h4
  · exact exists_262 h4
  · exact exists_263 h4
  · exact exists_264 h4
  · exact exists_265 h4
  · exact exists_266 h4
  · exact exists_267 h4
  · exact exists_268 h4
  · exact exists_269 h4
  · exact exists_270 h4
  · exact exists_271 h4
  · exact exists_272 h4
  · exact exists_273 h4
  · exact exists_274 h4
  · exact exists_275 h4
  · exact exists_276 h4
  · exact exists_277 h4
  · exact exists_278 h4
  · exact exists_279 h4
  · exact exists_280 h4
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  interval_cases n
  · exact exists_281 h4
  · exact exists_282 h4
  · exact exists_283 h4
  · exact exists_284 h4
  · exact exists_285 h4
  · exact exists_286 h4
  · exact exists_287 h4
  · exact exists_288 h4
  · exact exists_289 h4
  · exact exists_290 h4
  · exact exists_291 h4
  · exact exists_292 h4
  · exact exists_293 h4
  · exact exists_294 h4
  · exact exists_295 h4
  · exact exists_296 h4
  · exact exists_297 h4
  · exact exists_298 h4
  · exact exists_299 h4
  · exact exists_300 h4

private theorem exists_of_range (n : ℕ) (hlo : 1 ≤ n) (hN : n ≤ 300) (h4 : ¬ 4 ∣ n) :
    ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2 := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n hlo (Nat.lt_succ_iff.mp h21) h4
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) h4
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) h4
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) h4
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) h4
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) h4
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) h4
  rcases Nat.lt_or_ge n 161 with h161 | h161
  · exact exists_block_141_160 n h141 (Nat.lt_succ_iff.mp h161) h4
  rcases Nat.lt_or_ge n 181 with h181 | h181
  · exact exists_block_161_180 n h161 (Nat.lt_succ_iff.mp h181) h4
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact exists_block_181_200 n h181 (Nat.lt_succ_iff.mp h201) h4
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n h201 (Nat.lt_succ_iff.mp h221) h4
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241) h4
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261) h4
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281) h4
  exact exists_block_281_300 n h281 hN h4

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 300 → ¬ 4 ∣ n → ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ 4 ∣ n → ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2

theorem H1_holds : H1 := by
  intro n h1 hN h4
  exact exists_of_range n h1 hN h4

theorem main : H1 → H2 → OMA.R_oeis_a350021_R2.H1 := by
  intro h1 h2 n hpos h4
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h h4
  · exact h1 n hpos h h4

end OMA.R_oeis_a350021_R2_H1_R1
