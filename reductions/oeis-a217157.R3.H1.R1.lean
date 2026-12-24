import OMAReductions.R_oeis_a217157_R3
import Mathlib

/-
  Explicit witnesses for 3 ≤ n ≤ 152 of H1 of oeis-a217157.R3; multiples of 5 are contradictory.
  The leftover is the same statement for n > 152.
-/

namespace OMA.R_oeis_a217157_R3_H1_R1

open OMA.S_oeis_a217157

private theorem exists_3 (h5 : ¬ 5 ∣ 3) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (3^k) :=
  ⟨11, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_4 (h5 : ¬ 5 ∣ 4) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (4^k) :=
  ⟨8, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_5 (h5 : ¬ 5 ∣ 5) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (5^k) :=
  absurd (by decide) h5
private theorem exists_6 (h5 : ¬ 5 ∣ 6) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (6^k) :=
  ⟨5, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_7 (h5 : ¬ 5 ∣ 7) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (7^k) :=
  ⟨6, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_8 (h5 : ¬ 5 ∣ 8) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (8^k) :=
  ⟨6, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_9 (h5 : ¬ 5 ∣ 9) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (9^k) :=
  ⟨6, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_10 (h5 : ¬ 5 ∣ 10) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (10^k) :=
  absurd (by decide) h5
private theorem exists_11 (h5 : ¬ 5 ∣ 11) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (11^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_12 (h5 : ¬ 5 ∣ 12) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (12^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_13 (h5 : ¬ 5 ∣ 13) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (13^k) :=
  ⟨9, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_14 (h5 : ¬ 5 ∣ 14) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (14^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_15 (h5 : ¬ 5 ∣ 15) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (15^k) :=
  absurd (by decide) h5
private theorem exists_16 (h5 : ¬ 5 ∣ 16) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (16^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_17 (h5 : ¬ 5 ∣ 17) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (17^k) :=
  ⟨7, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_18 (h5 : ¬ 5 ∣ 18) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (18^k) :=
  ⟨5, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_19 (h5 : ¬ 5 ∣ 19) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (19^k) :=
  ⟨5, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_20 (h5 : ¬ 5 ∣ 20) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (20^k) :=
  absurd (by decide) h5
private theorem exists_21 (h5 : ¬ 5 ∣ 21) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (21^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_22 (h5 : ¬ 5 ∣ 22) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (22^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_23 (h5 : ¬ 5 ∣ 23) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (23^k) :=
  ⟨6, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_24 (h5 : ¬ 5 ∣ 24) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (24^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_25 (h5 : ¬ 5 ∣ 25) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (25^k) :=
  absurd (by decide) h5
private theorem exists_26 (h5 : ¬ 5 ∣ 26) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (26^k) :=
  ⟨5, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_27 (h5 : ¬ 5 ∣ 27) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (27^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_28 (h5 : ¬ 5 ∣ 28) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (28^k) :=
  ⟨8, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_29 (h5 : ¬ 5 ∣ 29) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (29^k) :=
  ⟨5, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_30 (h5 : ¬ 5 ∣ 30) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (30^k) :=
  absurd (by decide) h5
private theorem exists_31 (h5 : ¬ 5 ∣ 31) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (31^k) :=
  ⟨6, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_32 (h5 : ¬ 5 ∣ 32) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (32^k) :=
  ⟨5, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_33 (h5 : ¬ 5 ∣ 33) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (33^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_34 (h5 : ¬ 5 ∣ 34) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (34^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_35 (h5 : ¬ 5 ∣ 35) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (35^k) :=
  absurd (by decide) h5
private theorem exists_36 (h5 : ¬ 5 ∣ 36) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (36^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_37 (h5 : ¬ 5 ∣ 37) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (37^k) :=
  ⟨7, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_38 (h5 : ¬ 5 ∣ 38) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (38^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_39 (h5 : ¬ 5 ∣ 39) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (39^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_40 (h5 : ¬ 5 ∣ 40) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (40^k) :=
  absurd (by decide) h5
private theorem exists_41 (h5 : ¬ 5 ∣ 41) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (41^k) :=
  ⟨5, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_42 (h5 : ¬ 5 ∣ 42) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (42^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_43 (h5 : ¬ 5 ∣ 43) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (43^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_44 (h5 : ¬ 5 ∣ 44) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (44^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_45 (h5 : ¬ 5 ∣ 45) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (45^k) :=
  absurd (by decide) h5
private theorem exists_46 (h5 : ¬ 5 ∣ 46) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (46^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_47 (h5 : ¬ 5 ∣ 47) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (47^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_48 (h5 : ¬ 5 ∣ 48) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (48^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_49 (h5 : ¬ 5 ∣ 49) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (49^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_50 (h5 : ¬ 5 ∣ 50) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (50^k) :=
  absurd (by decide) h5
private theorem exists_51 (h5 : ¬ 5 ∣ 51) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (51^k) :=
  ⟨7, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_52 (h5 : ¬ 5 ∣ 52) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (52^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_53 (h5 : ¬ 5 ∣ 53) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (53^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_54 (h5 : ¬ 5 ∣ 54) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (54^k) :=
  ⟨6, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_55 (h5 : ¬ 5 ∣ 55) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (55^k) :=
  absurd (by decide) h5
private theorem exists_56 (h5 : ¬ 5 ∣ 56) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (56^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_57 (h5 : ¬ 5 ∣ 57) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (57^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_58 (h5 : ¬ 5 ∣ 58) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (58^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_59 (h5 : ¬ 5 ∣ 59) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (59^k) :=
  ⟨4, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_60 (h5 : ¬ 5 ∣ 60) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (60^k) :=
  absurd (by decide) h5
private theorem exists_61 (h5 : ¬ 5 ∣ 61) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (61^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_62 (h5 : ¬ 5 ∣ 62) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (62^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_63 (h5 : ¬ 5 ∣ 63) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (63^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_64 (h5 : ¬ 5 ∣ 64) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (64^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_65 (h5 : ¬ 5 ∣ 65) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (65^k) :=
  absurd (by decide) h5
private theorem exists_66 (h5 : ¬ 5 ∣ 66) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (66^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_67 (h5 : ¬ 5 ∣ 67) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (67^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_68 (h5 : ¬ 5 ∣ 68) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (68^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_69 (h5 : ¬ 5 ∣ 69) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (69^k) :=
  ⟨4, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_70 (h5 : ¬ 5 ∣ 70) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (70^k) :=
  absurd (by decide) h5
private theorem exists_71 (h5 : ¬ 5 ∣ 71) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (71^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_72 (h5 : ¬ 5 ∣ 72) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (72^k) :=
  ⟨7, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_73 (h5 : ¬ 5 ∣ 73) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (73^k) :=
  ⟨6, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_74 (h5 : ¬ 5 ∣ 74) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (74^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_75 (h5 : ¬ 5 ∣ 75) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (75^k) :=
  absurd (by decide) h5
private theorem exists_76 (h5 : ¬ 5 ∣ 76) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (76^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_77 (h5 : ¬ 5 ∣ 77) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (77^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_78 (h5 : ¬ 5 ∣ 78) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (78^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_79 (h5 : ¬ 5 ∣ 79) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (79^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_80 (h5 : ¬ 5 ∣ 80) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (80^k) :=
  absurd (by decide) h5
private theorem exists_81 (h5 : ¬ 5 ∣ 81) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (81^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_82 (h5 : ¬ 5 ∣ 82) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (82^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_83 (h5 : ¬ 5 ∣ 83) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (83^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_84 (h5 : ¬ 5 ∣ 84) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (84^k) :=
  ⟨5, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_85 (h5 : ¬ 5 ∣ 85) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (85^k) :=
  absurd (by decide) h5
private theorem exists_86 (h5 : ¬ 5 ∣ 86) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (86^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_87 (h5 : ¬ 5 ∣ 87) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (87^k) :=
  ⟨6, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_88 (h5 : ¬ 5 ∣ 88) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (88^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_89 (h5 : ¬ 5 ∣ 89) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (89^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_90 (h5 : ¬ 5 ∣ 90) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (90^k) :=
  absurd (by decide) h5
private theorem exists_91 (h5 : ¬ 5 ∣ 91) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (91^k) :=
  ⟨9, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_92 (h5 : ¬ 5 ∣ 92) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (92^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_93 (h5 : ¬ 5 ∣ 93) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (93^k) :=
  ⟨5, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_94 (h5 : ¬ 5 ∣ 94) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (94^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_95 (h5 : ¬ 5 ∣ 95) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (95^k) :=
  absurd (by decide) h5
private theorem exists_96 (h5 : ¬ 5 ∣ 96) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (96^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_97 (h5 : ¬ 5 ∣ 97) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (97^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_98 (h5 : ¬ 5 ∣ 98) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (98^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_99 (h5 : ¬ 5 ∣ 99) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (99^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_100 (h5 : ¬ 5 ∣ 100) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (100^k) :=
  absurd (by decide) h5
private theorem exists_101 (h5 : ¬ 5 ∣ 101) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (101^k) :=
  ⟨5, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_102 (h5 : ¬ 5 ∣ 102) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (102^k) :=
  ⟨5, by norm_num, by norm_num, ⟨9, by decide, by decide⟩⟩
private theorem exists_103 (h5 : ¬ 5 ∣ 103) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (103^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_104 (h5 : ¬ 5 ∣ 104) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (104^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_105 (h5 : ¬ 5 ∣ 105) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (105^k) :=
  absurd (by decide) h5
private theorem exists_106 (h5 : ¬ 5 ∣ 106) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (106^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_107 (h5 : ¬ 5 ∣ 107) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (107^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_108 (h5 : ¬ 5 ∣ 108) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (108^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_109 (h5 : ¬ 5 ∣ 109) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (109^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_110 (h5 : ¬ 5 ∣ 110) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (110^k) :=
  absurd (by decide) h5
private theorem exists_111 (h5 : ¬ 5 ∣ 111) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (111^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_112 (h5 : ¬ 5 ∣ 112) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (112^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_113 (h5 : ¬ 5 ∣ 113) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (113^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_114 (h5 : ¬ 5 ∣ 114) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (114^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_115 (h5 : ¬ 5 ∣ 115) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (115^k) :=
  absurd (by decide) h5
private theorem exists_116 (h5 : ¬ 5 ∣ 116) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (116^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_117 (h5 : ¬ 5 ∣ 117) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (117^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_118 (h5 : ¬ 5 ∣ 118) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (118^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_119 (h5 : ¬ 5 ∣ 119) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (119^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_120 (h5 : ¬ 5 ∣ 120) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (120^k) :=
  absurd (by decide) h5
private theorem exists_121 (h5 : ¬ 5 ∣ 121) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (121^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_122 (h5 : ¬ 5 ∣ 122) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (122^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_123 (h5 : ¬ 5 ∣ 123) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (123^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_124 (h5 : ¬ 5 ∣ 124) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (124^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_125 (h5 : ¬ 5 ∣ 125) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (125^k) :=
  absurd (by decide) h5
private theorem exists_126 (h5 : ¬ 5 ∣ 126) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (126^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_127 (h5 : ¬ 5 ∣ 127) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (127^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_128 (h5 : ¬ 5 ∣ 128) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (128^k) :=
  ⟨6, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_129 (h5 : ¬ 5 ∣ 129) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (129^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_130 (h5 : ¬ 5 ∣ 130) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (130^k) :=
  absurd (by decide) h5
private theorem exists_131 (h5 : ¬ 5 ∣ 131) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (131^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_132 (h5 : ¬ 5 ∣ 132) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (132^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_133 (h5 : ¬ 5 ∣ 133) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (133^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_134 (h5 : ¬ 5 ∣ 134) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (134^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_135 (h5 : ¬ 5 ∣ 135) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (135^k) :=
  absurd (by decide) h5
private theorem exists_136 (h5 : ¬ 5 ∣ 136) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (136^k) :=
  ⟨6, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_137 (h5 : ¬ 5 ∣ 137) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (137^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_138 (h5 : ¬ 5 ∣ 138) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (138^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_139 (h5 : ¬ 5 ∣ 139) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (139^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_140 (h5 : ¬ 5 ∣ 140) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (140^k) :=
  absurd (by decide) h5
private theorem exists_141 (h5 : ¬ 5 ∣ 141) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (141^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_142 (h5 : ¬ 5 ∣ 142) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (142^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_143 (h5 : ¬ 5 ∣ 143) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (143^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_144 (h5 : ¬ 5 ∣ 144) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (144^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_145 (h5 : ¬ 5 ∣ 145) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (145^k) :=
  absurd (by decide) h5
private theorem exists_146 (h5 : ¬ 5 ∣ 146) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (146^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_147 (h5 : ¬ 5 ∣ 147) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (147^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_148 (h5 : ¬ 5 ∣ 148) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (148^k) :=
  ⟨5, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_149 (h5 : ¬ 5 ∣ 149) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (149^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_150 (h5 : ¬ 5 ∣ 150) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (150^k) :=
  absurd (by decide) h5
private theorem exists_151 (h5 : ¬ 5 ∣ 151) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (151^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_152 (h5 : ¬ 5 ∣ 152) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (152^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_block_3_22 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 22) (h5 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_3 h5
  · exact exists_4 h5
  · exact exists_5 h5
  · exact exists_6 h5
  · exact exists_7 h5
  · exact exists_8 h5
  · exact exists_9 h5
  · exact exists_10 h5
  · exact exists_11 h5
  · exact exists_12 h5
  · exact exists_13 h5
  · exact exists_14 h5
  · exact exists_15 h5
  · exact exists_16 h5
  · exact exists_17 h5
  · exact exists_18 h5
  · exact exists_19 h5
  · exact exists_20 h5
  · exact exists_21 h5
  · exact exists_22 h5
private theorem exists_block_23_42 (n : ℕ) (hlo : 23 ≤ n) (hhi : n ≤ 42) (h5 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_23 h5
  · exact exists_24 h5
  · exact exists_25 h5
  · exact exists_26 h5
  · exact exists_27 h5
  · exact exists_28 h5
  · exact exists_29 h5
  · exact exists_30 h5
  · exact exists_31 h5
  · exact exists_32 h5
  · exact exists_33 h5
  · exact exists_34 h5
  · exact exists_35 h5
  · exact exists_36 h5
  · exact exists_37 h5
  · exact exists_38 h5
  · exact exists_39 h5
  · exact exists_40 h5
  · exact exists_41 h5
  · exact exists_42 h5
private theorem exists_block_43_62 (n : ℕ) (hlo : 43 ≤ n) (hhi : n ≤ 62) (h5 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_43 h5
  · exact exists_44 h5
  · exact exists_45 h5
  · exact exists_46 h5
  · exact exists_47 h5
  · exact exists_48 h5
  · exact exists_49 h5
  · exact exists_50 h5
  · exact exists_51 h5
  · exact exists_52 h5
  · exact exists_53 h5
  · exact exists_54 h5
  · exact exists_55 h5
  · exact exists_56 h5
  · exact exists_57 h5
  · exact exists_58 h5
  · exact exists_59 h5
  · exact exists_60 h5
  · exact exists_61 h5
  · exact exists_62 h5
private theorem exists_block_63_82 (n : ℕ) (hlo : 63 ≤ n) (hhi : n ≤ 82) (h5 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_63 h5
  · exact exists_64 h5
  · exact exists_65 h5
  · exact exists_66 h5
  · exact exists_67 h5
  · exact exists_68 h5
  · exact exists_69 h5
  · exact exists_70 h5
  · exact exists_71 h5
  · exact exists_72 h5
  · exact exists_73 h5
  · exact exists_74 h5
  · exact exists_75 h5
  · exact exists_76 h5
  · exact exists_77 h5
  · exact exists_78 h5
  · exact exists_79 h5
  · exact exists_80 h5
  · exact exists_81 h5
  · exact exists_82 h5
private theorem exists_block_83_102 (n : ℕ) (hlo : 83 ≤ n) (hhi : n ≤ 102) (h5 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_83 h5
  · exact exists_84 h5
  · exact exists_85 h5
  · exact exists_86 h5
  · exact exists_87 h5
  · exact exists_88 h5
  · exact exists_89 h5
  · exact exists_90 h5
  · exact exists_91 h5
  · exact exists_92 h5
  · exact exists_93 h5
  · exact exists_94 h5
  · exact exists_95 h5
  · exact exists_96 h5
  · exact exists_97 h5
  · exact exists_98 h5
  · exact exists_99 h5
  · exact exists_100 h5
  · exact exists_101 h5
  · exact exists_102 h5
private theorem exists_block_103_122 (n : ℕ) (hlo : 103 ≤ n) (hhi : n ≤ 122) (h5 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_103 h5
  · exact exists_104 h5
  · exact exists_105 h5
  · exact exists_106 h5
  · exact exists_107 h5
  · exact exists_108 h5
  · exact exists_109 h5
  · exact exists_110 h5
  · exact exists_111 h5
  · exact exists_112 h5
  · exact exists_113 h5
  · exact exists_114 h5
  · exact exists_115 h5
  · exact exists_116 h5
  · exact exists_117 h5
  · exact exists_118 h5
  · exact exists_119 h5
  · exact exists_120 h5
  · exact exists_121 h5
  · exact exists_122 h5
private theorem exists_block_123_142 (n : ℕ) (hlo : 123 ≤ n) (hhi : n ≤ 142) (h5 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_123 h5
  · exact exists_124 h5
  · exact exists_125 h5
  · exact exists_126 h5
  · exact exists_127 h5
  · exact exists_128 h5
  · exact exists_129 h5
  · exact exists_130 h5
  · exact exists_131 h5
  · exact exists_132 h5
  · exact exists_133 h5
  · exact exists_134 h5
  · exact exists_135 h5
  · exact exists_136 h5
  · exact exists_137 h5
  · exact exists_138 h5
  · exact exists_139 h5
  · exact exists_140 h5
  · exact exists_141 h5
  · exact exists_142 h5
private theorem exists_block_143_152 (n : ℕ) (hlo : 143 ≤ n) (hhi : n ≤ 152) (h5 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_143 h5
  · exact exists_144 h5
  · exact exists_145 h5
  · exact exists_146 h5
  · exact exists_147 h5
  · exact exists_148 h5
  · exact exists_149 h5
  · exact exists_150 h5
  · exact exists_151 h5
  · exact exists_152 h5

private theorem exists_of_range (n : ℕ) (hlo : 3 ≤ n) (hN : n ≤ 152) (h5 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  rcases Nat.lt_or_ge n 23 with h23 | h23
  · exact exists_block_3_22 n hlo (Nat.lt_succ_iff.mp h23) h5
  rcases Nat.lt_or_ge n 43 with h43 | h43
  · exact exists_block_23_42 n h23 (Nat.lt_succ_iff.mp h43) h5
  rcases Nat.lt_or_ge n 63 with h63 | h63
  · exact exists_block_43_62 n h43 (Nat.lt_succ_iff.mp h63) h5
  rcases Nat.lt_or_ge n 83 with h83 | h83
  · exact exists_block_63_82 n h63 (Nat.lt_succ_iff.mp h83) h5
  rcases Nat.lt_or_ge n 103 with h103 | h103
  · exact exists_block_83_102 n h83 (Nat.lt_succ_iff.mp h103) h5
  rcases Nat.lt_or_ge n 123 with h123 | h123
  · exact exists_block_103_122 n h103 (Nat.lt_succ_iff.mp h123) h5
  rcases Nat.lt_or_ge n 143 with h143 | h143
  · exact exists_block_123_142 n h123 (Nat.lt_succ_iff.mp h143) h5
  exact exists_block_143_152 n h143 hN h5

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 152 → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

def H2 : Prop :=
  ∀ n : ℕ, 152 < n → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

theorem H1_holds : H1 := by
  intro n hn hN h5
  exact exists_of_range n (by omega) hN h5

theorem main : H1 → H2 → OMA.R_oeis_a217157_R3.H1 := by
  intro h1 h2 n hn h5
  rcases Nat.lt_or_ge 152 n with h | h
  · exact h2 n h h5
  · exact h1 n hn h h5

end OMA.R_oeis_a217157_R3_H1_R1
