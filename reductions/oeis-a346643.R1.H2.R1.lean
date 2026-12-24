import OMAReductions.R_oeis_a346643_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H2 of oeis-a346643.R1; excluded cases are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a346643_R1_H2_R1

open OMA.S_oeis_a346643

private theorem exists_0 (he : Even 0) (h16 : ¬ (16 ∣ 0)) (hne : 0 ≠ 158) : ∃ w x y z : ℕ, P 0 w x y z :=
  absurd (by decide) h16
private theorem exists_1 (he : Even 1) (h16 : ¬ (16 ∣ 1)) (hne : 1 ≠ 158) : ∃ w x y z : ℕ, P 1 w x y z :=
  absurd he (by decide)
private theorem exists_2 (he : Even 2) (h16 : ¬ (16 ∣ 2)) (hne : 2 ≠ 158) : ∃ w x y z : ℕ, P 2 w x y z :=
  ⟨0, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_3 (he : Even 3) (h16 : ¬ (16 ∣ 3)) (hne : 3 ≠ 158) : ∃ w x y z : ℕ, P 3 w x y z :=
  absurd he (by decide)
private theorem exists_4 (he : Even 4) (h16 : ¬ (16 ∣ 4)) (hne : 4 ≠ 158) : ∃ w x y z : ℕ, P 4 w x y z :=
  ⟨2, 0, 0, 0, by unfold P; norm_num⟩
private theorem exists_5 (he : Even 5) (h16 : ¬ (16 ∣ 5)) (hne : 5 ≠ 158) : ∃ w x y z : ℕ, P 5 w x y z :=
  absurd he (by decide)
private theorem exists_6 (he : Even 6) (h16 : ¬ (16 ∣ 6)) (hne : 6 ≠ 158) : ∃ w x y z : ℕ, P 6 w x y z :=
  ⟨2, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_7 (he : Even 7) (h16 : ¬ (16 ∣ 7)) (hne : 7 ≠ 158) : ∃ w x y z : ℕ, P 7 w x y z :=
  absurd he (by decide)
private theorem exists_8 (he : Even 8) (h16 : ¬ (16 ∣ 8)) (hne : 8 ≠ 158) : ∃ w x y z : ℕ, P 8 w x y z :=
  ⟨0, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_9 (he : Even 9) (h16 : ¬ (16 ∣ 9)) (hne : 9 ≠ 158) : ∃ w x y z : ℕ, P 9 w x y z :=
  absurd he (by decide)
private theorem exists_10 (he : Even 10) (h16 : ¬ (16 ∣ 10)) (hne : 10 ≠ 158) : ∃ w x y z : ℕ, P 10 w x y z :=
  ⟨2, 1, 0, 1, by unfold P; norm_num⟩
private theorem exists_11 (he : Even 11) (h16 : ¬ (16 ∣ 11)) (hne : 11 ≠ 158) : ∃ w x y z : ℕ, P 11 w x y z :=
  absurd he (by decide)
private theorem exists_12 (he : Even 12) (h16 : ¬ (16 ∣ 12)) (hne : 12 ≠ 158) : ∃ w x y z : ℕ, P 12 w x y z :=
  ⟨2, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_13 (he : Even 13) (h16 : ¬ (16 ∣ 13)) (hne : 13 ≠ 158) : ∃ w x y z : ℕ, P 13 w x y z :=
  absurd he (by decide)
private theorem exists_14 (he : Even 14) (h16 : ¬ (16 ∣ 14)) (hne : 14 ≠ 158) : ∃ w x y z : ℕ, P 14 w x y z :=
  ⟨3, 1, 1, 0, by unfold P; norm_num⟩
private theorem exists_15 (he : Even 15) (h16 : ¬ (16 ∣ 15)) (hne : 15 ≠ 158) : ∃ w x y z : ℕ, P 15 w x y z :=
  absurd he (by decide)
private theorem exists_16 (he : Even 16) (h16 : ¬ (16 ∣ 16)) (hne : 16 ≠ 158) : ∃ w x y z : ℕ, P 16 w x y z :=
  absurd (by decide) h16
private theorem exists_17 (he : Even 17) (h16 : ¬ (16 ∣ 17)) (hne : 17 ≠ 158) : ∃ w x y z : ℕ, P 17 w x y z :=
  absurd he (by decide)
private theorem exists_18 (he : Even 18) (h16 : ¬ (16 ∣ 18)) (hne : 18 ≠ 158) : ∃ w x y z : ℕ, P 18 w x y z :=
  ⟨4, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_19 (he : Even 19) (h16 : ¬ (16 ∣ 19)) (hne : 19 ≠ 158) : ∃ w x y z : ℕ, P 19 w x y z :=
  absurd he (by decide)
private theorem exists_20 (he : Even 20) (h16 : ¬ (16 ∣ 20)) (hne : 20 ≠ 158) : ∃ w x y z : ℕ, P 20 w x y z :=
  ⟨3, 2, 1, 0, by unfold P; norm_num⟩
private theorem exists_21 (he : Even 21) (h16 : ¬ (16 ∣ 21)) (hne : 21 ≠ 158) : ∃ w x y z : ℕ, P 21 w x y z :=
  absurd he (by decide)
private theorem exists_22 (he : Even 22) (h16 : ¬ (16 ∣ 22)) (hne : 22 ≠ 158) : ∃ w x y z : ℕ, P 22 w x y z :=
  ⟨2, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_23 (he : Even 23) (h16 : ¬ (16 ∣ 23)) (hne : 23 ≠ 158) : ∃ w x y z : ℕ, P 23 w x y z :=
  absurd he (by decide)
private theorem exists_24 (he : Even 24) (h16 : ¬ (16 ∣ 24)) (hne : 24 ≠ 158) : ∃ w x y z : ℕ, P 24 w x y z :=
  ⟨4, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_25 (he : Even 25) (h16 : ¬ (16 ∣ 25)) (hne : 25 ≠ 158) : ∃ w x y z : ℕ, P 25 w x y z :=
  absurd he (by decide)
private theorem exists_26 (he : Even 26) (h16 : ¬ (16 ∣ 26)) (hne : 26 ≠ 158) : ∃ w x y z : ℕ, P 26 w x y z :=
  ⟨2, 3, 0, 1, by unfold P; norm_num⟩
private theorem exists_27 (he : Even 27) (h16 : ¬ (16 ∣ 27)) (hne : 27 ≠ 158) : ∃ w x y z : ℕ, P 27 w x y z :=
  absurd he (by decide)
private theorem exists_28 (he : Even 28) (h16 : ¬ (16 ∣ 28)) (hne : 28 ≠ 158) : ∃ w x y z : ℕ, P 28 w x y z :=
  ⟨5, 0, 1, 0, by unfold P; norm_num⟩
private theorem exists_29 (he : Even 29) (h16 : ¬ (16 ∣ 29)) (hne : 29 ≠ 158) : ∃ w x y z : ℕ, P 29 w x y z :=
  absurd he (by decide)
private theorem exists_30 (he : Even 30) (h16 : ¬ (16 ∣ 30)) (hne : 30 ≠ 158) : ∃ w x y z : ℕ, P 30 w x y z :=
  ⟨5, 1, 1, 0, by unfold P; norm_num⟩
private theorem exists_31 (he : Even 31) (h16 : ¬ (16 ∣ 31)) (hne : 31 ≠ 158) : ∃ w x y z : ℕ, P 31 w x y z :=
  absurd he (by decide)
private theorem exists_32 (he : Even 32) (h16 : ¬ (16 ∣ 32)) (hne : 32 ≠ 158) : ∃ w x y z : ℕ, P 32 w x y z :=
  absurd (by decide) h16
private theorem exists_33 (he : Even 33) (h16 : ¬ (16 ∣ 33)) (hne : 33 ≠ 158) : ∃ w x y z : ℕ, P 33 w x y z :=
  absurd he (by decide)
private theorem exists_34 (he : Even 34) (h16 : ¬ (16 ∣ 34)) (hne : 34 ≠ 158) : ∃ w x y z : ℕ, P 34 w x y z :=
  ⟨4, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_35 (he : Even 35) (h16 : ¬ (16 ∣ 35)) (hne : 35 ≠ 158) : ∃ w x y z : ℕ, P 35 w x y z :=
  absurd he (by decide)
private theorem exists_36 (he : Even 36) (h16 : ¬ (16 ∣ 36)) (hne : 36 ≠ 158) : ∃ w x y z : ℕ, P 36 w x y z :=
  ⟨6, 0, 0, 0, by unfold P; norm_num⟩
private theorem exists_37 (he : Even 37) (h16 : ¬ (16 ∣ 37)) (hne : 37 ≠ 158) : ∃ w x y z : ℕ, P 37 w x y z :=
  absurd he (by decide)
private theorem exists_38 (he : Even 38) (h16 : ¬ (16 ∣ 38)) (hne : 38 ≠ 158) : ∃ w x y z : ℕ, P 38 w x y z :=
  ⟨6, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_39 (he : Even 39) (h16 : ¬ (16 ∣ 39)) (hne : 39 ≠ 158) : ∃ w x y z : ℕ, P 39 w x y z :=
  absurd he (by decide)
private theorem exists_40 (he : Even 40) (h16 : ¬ (16 ∣ 40)) (hne : 40 ≠ 158) : ∃ w x y z : ℕ, P 40 w x y z :=
  ⟨6, 0, 0, 1, by unfold P; norm_num⟩
private theorem exists_41 (he : Even 41) (h16 : ¬ (16 ∣ 41)) (hne : 41 ≠ 158) : ∃ w x y z : ℕ, P 41 w x y z :=
  absurd he (by decide)
private theorem exists_42 (he : Even 42) (h16 : ¬ (16 ∣ 42)) (hne : 42 ≠ 158) : ∃ w x y z : ℕ, P 42 w x y z :=
  ⟨6, 1, 0, 1, by unfold P; norm_num⟩
private theorem exists_43 (he : Even 43) (h16 : ¬ (16 ∣ 43)) (hne : 43 ≠ 158) : ∃ w x y z : ℕ, P 43 w x y z :=
  absurd he (by decide)
private theorem exists_44 (he : Even 44) (h16 : ¬ (16 ∣ 44)) (hne : 44 ≠ 158) : ∃ w x y z : ℕ, P 44 w x y z :=
  ⟨6, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_45 (he : Even 45) (h16 : ¬ (16 ∣ 45)) (hne : 45 ≠ 158) : ∃ w x y z : ℕ, P 45 w x y z :=
  absurd he (by decide)
private theorem exists_46 (he : Even 46) (h16 : ¬ (16 ∣ 46)) (hne : 46 ≠ 158) : ∃ w x y z : ℕ, P 46 w x y z :=
  ⟨5, 3, 1, 0, by unfold P; norm_num⟩
private theorem exists_47 (he : Even 47) (h16 : ¬ (16 ∣ 47)) (hne : 47 ≠ 158) : ∃ w x y z : ℕ, P 47 w x y z :=
  absurd he (by decide)
private theorem exists_48 (he : Even 48) (h16 : ¬ (16 ∣ 48)) (hne : 48 ≠ 158) : ∃ w x y z : ℕ, P 48 w x y z :=
  absurd (by decide) h16
private theorem exists_49 (he : Even 49) (h16 : ¬ (16 ∣ 49)) (hne : 49 ≠ 158) : ∃ w x y z : ℕ, P 49 w x y z :=
  absurd he (by decide)
private theorem exists_50 (he : Even 50) (h16 : ¬ (16 ∣ 50)) (hne : 50 ≠ 158) : ∃ w x y z : ℕ, P 50 w x y z :=
  ⟨0, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_51 (he : Even 51) (h16 : ¬ (16 ∣ 51)) (hne : 51 ≠ 158) : ∃ w x y z : ℕ, P 51 w x y z :=
  absurd he (by decide)
private theorem exists_52 (he : Even 52) (h16 : ¬ (16 ∣ 52)) (hne : 52 ≠ 158) : ∃ w x y z : ℕ, P 52 w x y z :=
  ⟨7, 0, 1, 0, by unfold P; norm_num⟩
private theorem exists_53 (he : Even 53) (h16 : ¬ (16 ∣ 53)) (hne : 53 ≠ 158) : ∃ w x y z : ℕ, P 53 w x y z :=
  absurd he (by decide)
private theorem exists_54 (he : Even 54) (h16 : ¬ (16 ∣ 54)) (hne : 54 ≠ 158) : ∃ w x y z : ℕ, P 54 w x y z :=
  ⟨6, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_55 (he : Even 55) (h16 : ¬ (16 ∣ 55)) (hne : 55 ≠ 158) : ∃ w x y z : ℕ, P 55 w x y z :=
  absurd he (by decide)
private theorem exists_56 (he : Even 56) (h16 : ¬ (16 ∣ 56)) (hne : 56 ≠ 158) : ∃ w x y z : ℕ, P 56 w x y z :=
  ⟨0, 2, 2, 0, by unfold P; norm_num⟩
private theorem exists_57 (he : Even 57) (h16 : ¬ (16 ∣ 57)) (hne : 57 ≠ 158) : ∃ w x y z : ℕ, P 57 w x y z :=
  absurd he (by decide)
private theorem exists_58 (he : Even 58) (h16 : ¬ (16 ∣ 58)) (hne : 58 ≠ 158) : ∃ w x y z : ℕ, P 58 w x y z :=
  ⟨6, 3, 0, 1, by unfold P; norm_num⟩
private theorem exists_59 (he : Even 59) (h16 : ¬ (16 ∣ 59)) (hne : 59 ≠ 158) : ∃ w x y z : ℕ, P 59 w x y z :=
  absurd he (by decide)
private theorem exists_60 (he : Even 60) (h16 : ¬ (16 ∣ 60)) (hne : 60 ≠ 158) : ∃ w x y z : ℕ, P 60 w x y z :=
  ⟨7, 2, 1, 0, by unfold P; norm_num⟩
private theorem exists_61 (he : Even 61) (h16 : ¬ (16 ∣ 61)) (hne : 61 ≠ 158) : ∃ w x y z : ℕ, P 61 w x y z :=
  absurd he (by decide)
private theorem exists_62 (he : Even 62) (h16 : ¬ (16 ∣ 62)) (hne : 62 ≠ 158) : ∃ w x y z : ℕ, P 62 w x y z :=
  ⟨3, 5, 1, 0, by unfold P; norm_num⟩
private theorem exists_63 (he : Even 63) (h16 : ¬ (16 ∣ 63)) (hne : 63 ≠ 158) : ∃ w x y z : ℕ, P 63 w x y z :=
  absurd he (by decide)
private theorem exists_64 (he : Even 64) (h16 : ¬ (16 ∣ 64)) (hne : 64 ≠ 158) : ∃ w x y z : ℕ, P 64 w x y z :=
  absurd (by decide) h16
private theorem exists_65 (he : Even 65) (h16 : ¬ (16 ∣ 65)) (hne : 65 ≠ 158) : ∃ w x y z : ℕ, P 65 w x y z :=
  absurd he (by decide)
private theorem exists_66 (he : Even 66) (h16 : ¬ (16 ∣ 66)) (hne : 66 ≠ 158) : ∃ w x y z : ℕ, P 66 w x y z :=
  ⟨8, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_67 (he : Even 67) (h16 : ¬ (16 ∣ 67)) (hne : 67 ≠ 158) : ∃ w x y z : ℕ, P 67 w x y z :=
  absurd he (by decide)
private theorem exists_68 (he : Even 68) (h16 : ¬ (16 ∣ 68)) (hne : 68 ≠ 158) : ∃ w x y z : ℕ, P 68 w x y z :=
  ⟨6, 4, 0, 0, by unfold P; norm_num⟩
private theorem exists_69 (he : Even 69) (h16 : ¬ (16 ∣ 69)) (hne : 69 ≠ 158) : ∃ w x y z : ℕ, P 69 w x y z :=
  absurd he (by decide)
private theorem exists_70 (he : Even 70) (h16 : ¬ (16 ∣ 70)) (hne : 70 ≠ 158) : ∃ w x y z : ℕ, P 70 w x y z :=
  ⟨7, 3, 1, 0, by unfold P; norm_num⟩
private theorem exists_71 (he : Even 71) (h16 : ¬ (16 ∣ 71)) (hne : 71 ≠ 158) : ∃ w x y z : ℕ, P 71 w x y z :=
  absurd he (by decide)
private theorem exists_72 (he : Even 72) (h16 : ¬ (16 ∣ 72)) (hne : 72 ≠ 158) : ∃ w x y z : ℕ, P 72 w x y z :=
  ⟨8, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_73 (he : Even 73) (h16 : ¬ (16 ∣ 73)) (hne : 73 ≠ 158) : ∃ w x y z : ℕ, P 73 w x y z :=
  absurd he (by decide)
private theorem exists_74 (he : Even 74) (h16 : ¬ (16 ∣ 74)) (hne : 74 ≠ 158) : ∃ w x y z : ℕ, P 74 w x y z :=
  ⟨7, 3, 1, 1, by unfold P; norm_num⟩
private theorem exists_75 (he : Even 75) (h16 : ¬ (16 ∣ 75)) (hne : 75 ≠ 158) : ∃ w x y z : ℕ, P 75 w x y z :=
  absurd he (by decide)
private theorem exists_76 (he : Even 76) (h16 : ¬ (16 ∣ 76)) (hne : 76 ≠ 158) : ∃ w x y z : ℕ, P 76 w x y z :=
  ⟨2, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_77 (he : Even 77) (h16 : ¬ (16 ∣ 77)) (hne : 77 ≠ 158) : ∃ w x y z : ℕ, P 77 w x y z :=
  absurd he (by decide)
private theorem exists_78 (he : Even 78) (h16 : ¬ (16 ∣ 78)) (hne : 78 ≠ 158) : ∃ w x y z : ℕ, P 78 w x y z :=
  ⟨5, 5, 1, 0, by unfold P; norm_num⟩
private theorem exists_79 (he : Even 79) (h16 : ¬ (16 ∣ 79)) (hne : 79 ≠ 158) : ∃ w x y z : ℕ, P 79 w x y z :=
  absurd he (by decide)
private theorem exists_80 (he : Even 80) (h16 : ¬ (16 ∣ 80)) (hne : 80 ≠ 158) : ∃ w x y z : ℕ, P 80 w x y z :=
  absurd (by decide) h16
private theorem exists_81 (he : Even 81) (h16 : ¬ (16 ∣ 81)) (hne : 81 ≠ 158) : ∃ w x y z : ℕ, P 81 w x y z :=
  absurd he (by decide)
private theorem exists_82 (he : Even 82) (h16 : ¬ (16 ∣ 82)) (hne : 82 ≠ 158) : ∃ w x y z : ℕ, P 82 w x y z :=
  ⟨8, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_83 (he : Even 83) (h16 : ¬ (16 ∣ 83)) (hne : 83 ≠ 158) : ∃ w x y z : ℕ, P 83 w x y z :=
  absurd he (by decide)
private theorem exists_84 (he : Even 84) (h16 : ¬ (16 ∣ 84)) (hne : 84 ≠ 158) : ∃ w x y z : ℕ, P 84 w x y z :=
  ⟨9, 0, 1, 0, by unfold P; norm_num⟩
private theorem exists_85 (he : Even 85) (h16 : ¬ (16 ∣ 85)) (hne : 85 ≠ 158) : ∃ w x y z : ℕ, P 85 w x y z :=
  absurd he (by decide)
private theorem exists_86 (he : Even 86) (h16 : ¬ (16 ∣ 86)) (hne : 86 ≠ 158) : ∃ w x y z : ℕ, P 86 w x y z :=
  ⟨6, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_87 (he : Even 87) (h16 : ¬ (16 ∣ 87)) (hne : 87 ≠ 158) : ∃ w x y z : ℕ, P 87 w x y z :=
  absurd he (by decide)
private theorem exists_88 (he : Even 88) (h16 : ¬ (16 ∣ 88)) (hne : 88 ≠ 158) : ∃ w x y z : ℕ, P 88 w x y z :=
  ⟨4, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_89 (he : Even 89) (h16 : ¬ (16 ∣ 89)) (hne : 89 ≠ 158) : ∃ w x y z : ℕ, P 89 w x y z :=
  absurd he (by decide)
private theorem exists_90 (he : Even 90) (h16 : ¬ (16 ∣ 90)) (hne : 90 ≠ 158) : ∃ w x y z : ℕ, P 90 w x y z :=
  ⟨6, 5, 0, 1, by unfold P; norm_num⟩
private theorem exists_91 (he : Even 91) (h16 : ¬ (16 ∣ 91)) (hne : 91 ≠ 158) : ∃ w x y z : ℕ, P 91 w x y z :=
  absurd he (by decide)
private theorem exists_92 (he : Even 92) (h16 : ¬ (16 ∣ 92)) (hne : 92 ≠ 158) : ∃ w x y z : ℕ, P 92 w x y z :=
  ⟨9, 2, 1, 0, by unfold P; norm_num⟩
private theorem exists_93 (he : Even 93) (h16 : ¬ (16 ∣ 93)) (hne : 93 ≠ 158) : ∃ w x y z : ℕ, P 93 w x y z :=
  absurd he (by decide)
private theorem exists_94 (he : Even 94) (h16 : ¬ (16 ∣ 94)) (hne : 94 ≠ 158) : ∃ w x y z : ℕ, P 94 w x y z :=
  ⟨5, 1, 1, 2, by unfold P; norm_num⟩
private theorem exists_95 (he : Even 95) (h16 : ¬ (16 ∣ 95)) (hne : 95 ≠ 158) : ∃ w x y z : ℕ, P 95 w x y z :=
  absurd he (by decide)
private theorem exists_96 (he : Even 96) (h16 : ¬ (16 ∣ 96)) (hne : 96 ≠ 158) : ∃ w x y z : ℕ, P 96 w x y z :=
  absurd (by decide) h16
private theorem exists_97 (he : Even 97) (h16 : ¬ (16 ∣ 97)) (hne : 97 ≠ 158) : ∃ w x y z : ℕ, P 97 w x y z :=
  absurd he (by decide)
private theorem exists_98 (he : Even 98) (h16 : ¬ (16 ∣ 98)) (hne : 98 ≠ 158) : ∃ w x y z : ℕ, P 98 w x y z :=
  ⟨0, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_99 (he : Even 99) (h16 : ¬ (16 ∣ 99)) (hne : 99 ≠ 158) : ∃ w x y z : ℕ, P 99 w x y z :=
  absurd he (by decide)
private theorem exists_100 (he : Even 100) (h16 : ¬ (16 ∣ 100)) (hne : 100 ≠ 158) : ∃ w x y z : ℕ, P 100 w x y z :=
  ⟨10, 0, 0, 0, by unfold P; norm_num⟩
private theorem exists_101 (he : Even 101) (h16 : ¬ (16 ∣ 101)) (hne : 101 ≠ 158) : ∃ w x y z : ℕ, P 101 w x y z :=
  absurd he (by decide)
private theorem exists_102 (he : Even 102) (h16 : ¬ (16 ∣ 102)) (hne : 102 ≠ 158) : ∃ w x y z : ℕ, P 102 w x y z :=
  ⟨10, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_103 (he : Even 103) (h16 : ¬ (16 ∣ 103)) (hne : 103 ≠ 158) : ∃ w x y z : ℕ, P 103 w x y z :=
  absurd he (by decide)
private theorem exists_104 (he : Even 104) (h16 : ¬ (16 ∣ 104)) (hne : 104 ≠ 158) : ∃ w x y z : ℕ, P 104 w x y z :=
  ⟨10, 0, 0, 1, by unfold P; norm_num⟩
private theorem exists_105 (he : Even 105) (h16 : ¬ (16 ∣ 105)) (hne : 105 ≠ 158) : ∃ w x y z : ℕ, P 105 w x y z :=
  absurd he (by decide)
private theorem exists_106 (he : Even 106) (h16 : ¬ (16 ∣ 106)) (hne : 106 ≠ 158) : ∃ w x y z : ℕ, P 106 w x y z :=
  ⟨10, 1, 0, 1, by unfold P; norm_num⟩
private theorem exists_107 (he : Even 107) (h16 : ¬ (16 ∣ 107)) (hne : 107 ≠ 158) : ∃ w x y z : ℕ, P 107 w x y z :=
  absurd he (by decide)
private theorem exists_108 (he : Even 108) (h16 : ¬ (16 ∣ 108)) (hne : 108 ≠ 158) : ∃ w x y z : ℕ, P 108 w x y z :=
  ⟨10, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_109 (he : Even 109) (h16 : ¬ (16 ∣ 109)) (hne : 109 ≠ 158) : ∃ w x y z : ℕ, P 109 w x y z :=
  absurd he (by decide)
private theorem exists_110 (he : Even 110) (h16 : ¬ (16 ∣ 110)) (hne : 110 ≠ 158) : ∃ w x y z : ℕ, P 110 w x y z :=
  ⟨3, 7, 1, 0, by unfold P; norm_num⟩
private theorem exists_111 (he : Even 111) (h16 : ¬ (16 ∣ 111)) (hne : 111 ≠ 158) : ∃ w x y z : ℕ, P 111 w x y z :=
  absurd he (by decide)
private theorem exists_112 (he : Even 112) (h16 : ¬ (16 ∣ 112)) (hne : 112 ≠ 158) : ∃ w x y z : ℕ, P 112 w x y z :=
  absurd (by decide) h16
private theorem exists_113 (he : Even 113) (h16 : ¬ (16 ∣ 113)) (hne : 113 ≠ 158) : ∃ w x y z : ℕ, P 113 w x y z :=
  absurd he (by decide)
private theorem exists_114 (he : Even 114) (h16 : ¬ (16 ∣ 114)) (hne : 114 ≠ 158) : ∃ w x y z : ℕ, P 114 w x y z :=
  ⟨8, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_115 (he : Even 115) (h16 : ¬ (16 ∣ 115)) (hne : 115 ≠ 158) : ∃ w x y z : ℕ, P 115 w x y z :=
  absurd he (by decide)
private theorem exists_116 (he : Even 116) (h16 : ¬ (16 ∣ 116)) (hne : 116 ≠ 158) : ∃ w x y z : ℕ, P 116 w x y z :=
  ⟨9, 4, 1, 0, by unfold P; norm_num⟩
private theorem exists_117 (he : Even 117) (h16 : ¬ (16 ∣ 117)) (hne : 117 ≠ 158) : ∃ w x y z : ℕ, P 117 w x y z :=
  absurd he (by decide)
private theorem exists_118 (he : Even 118) (h16 : ¬ (16 ∣ 118)) (hne : 118 ≠ 158) : ∃ w x y z : ℕ, P 118 w x y z :=
  ⟨10, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_119 (he : Even 119) (h16 : ¬ (16 ∣ 119)) (hne : 119 ≠ 158) : ∃ w x y z : ℕ, P 119 w x y z :=
  absurd he (by decide)
private theorem exists_120 (he : Even 120) (h16 : ¬ (16 ∣ 120)) (hne : 120 ≠ 158) : ∃ w x y z : ℕ, P 120 w x y z :=
  ⟨8, 2, 2, 0, by unfold P; norm_num⟩
private theorem exists_121 (he : Even 121) (h16 : ¬ (16 ∣ 121)) (hne : 121 ≠ 158) : ∃ w x y z : ℕ, P 121 w x y z :=
  absurd he (by decide)
private theorem exists_122 (he : Even 122) (h16 : ¬ (16 ∣ 122)) (hne : 122 ≠ 158) : ∃ w x y z : ℕ, P 122 w x y z :=
  ⟨10, 3, 0, 1, by unfold P; norm_num⟩
private theorem exists_123 (he : Even 123) (h16 : ¬ (16 ∣ 123)) (hne : 123 ≠ 158) : ∃ w x y z : ℕ, P 123 w x y z :=
  absurd he (by decide)
private theorem exists_124 (he : Even 124) (h16 : ¬ (16 ∣ 124)) (hne : 124 ≠ 158) : ∃ w x y z : ℕ, P 124 w x y z :=
  ⟨11, 0, 1, 0, by unfold P; norm_num⟩
private theorem exists_125 (he : Even 125) (h16 : ¬ (16 ∣ 125)) (hne : 125 ≠ 158) : ∃ w x y z : ℕ, P 125 w x y z :=
  absurd he (by decide)
private theorem exists_126 (he : Even 126) (h16 : ¬ (16 ∣ 126)) (hne : 126 ≠ 158) : ∃ w x y z : ℕ, P 126 w x y z :=
  ⟨11, 1, 1, 0, by unfold P; norm_num⟩
private theorem exists_127 (he : Even 127) (h16 : ¬ (16 ∣ 127)) (hne : 127 ≠ 158) : ∃ w x y z : ℕ, P 127 w x y z :=
  absurd he (by decide)
private theorem exists_128 (he : Even 128) (h16 : ¬ (16 ∣ 128)) (hne : 128 ≠ 158) : ∃ w x y z : ℕ, P 128 w x y z :=
  absurd (by decide) h16
private theorem exists_129 (he : Even 129) (h16 : ¬ (16 ∣ 129)) (hne : 129 ≠ 158) : ∃ w x y z : ℕ, P 129 w x y z :=
  absurd he (by decide)
private theorem exists_130 (he : Even 130) (h16 : ¬ (16 ∣ 130)) (hne : 130 ≠ 158) : ∃ w x y z : ℕ, P 130 w x y z :=
  ⟨8, 3, 2, 0, by unfold P; norm_num⟩
private theorem exists_131 (he : Even 131) (h16 : ¬ (16 ∣ 131)) (hne : 131 ≠ 158) : ∃ w x y z : ℕ, P 131 w x y z :=
  absurd he (by decide)
private theorem exists_132 (he : Even 132) (h16 : ¬ (16 ∣ 132)) (hne : 132 ≠ 158) : ∃ w x y z : ℕ, P 132 w x y z :=
  ⟨10, 4, 0, 0, by unfold P; norm_num⟩
private theorem exists_133 (he : Even 133) (h16 : ¬ (16 ∣ 133)) (hne : 133 ≠ 158) : ∃ w x y z : ℕ, P 133 w x y z :=
  absurd he (by decide)
private theorem exists_134 (he : Even 134) (h16 : ¬ (16 ∣ 134)) (hne : 134 ≠ 158) : ∃ w x y z : ℕ, P 134 w x y z :=
  ⟨6, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_135 (he : Even 135) (h16 : ¬ (16 ∣ 135)) (hne : 135 ≠ 158) : ∃ w x y z : ℕ, P 135 w x y z :=
  absurd he (by decide)
private theorem exists_136 (he : Even 136) (h16 : ¬ (16 ∣ 136)) (hne : 136 ≠ 158) : ∃ w x y z : ℕ, P 136 w x y z :=
  ⟨8, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_137 (he : Even 137) (h16 : ¬ (16 ∣ 137)) (hne : 137 ≠ 158) : ∃ w x y z : ℕ, P 137 w x y z :=
  absurd he (by decide)
private theorem exists_138 (he : Even 138) (h16 : ¬ (16 ∣ 138)) (hne : 138 ≠ 158) : ∃ w x y z : ℕ, P 138 w x y z :=
  ⟨6, 7, 0, 1, by unfold P; norm_num⟩
private theorem exists_139 (he : Even 139) (h16 : ¬ (16 ∣ 139)) (hne : 139 ≠ 158) : ∃ w x y z : ℕ, P 139 w x y z :=
  absurd he (by decide)
private theorem exists_140 (he : Even 140) (h16 : ¬ (16 ∣ 140)) (hne : 140 ≠ 158) : ∃ w x y z : ℕ, P 140 w x y z :=
  ⟨3, 8, 1, 0, by unfold P; norm_num⟩
private theorem exists_141 (he : Even 141) (h16 : ¬ (16 ∣ 141)) (hne : 141 ≠ 158) : ∃ w x y z : ℕ, P 141 w x y z :=
  absurd he (by decide)
private theorem exists_142 (he : Even 142) (h16 : ¬ (16 ∣ 142)) (hne : 142 ≠ 158) : ∃ w x y z : ℕ, P 142 w x y z :=
  ⟨11, 3, 1, 0, by unfold P; norm_num⟩
private theorem exists_143 (he : Even 143) (h16 : ¬ (16 ∣ 143)) (hne : 143 ≠ 158) : ∃ w x y z : ℕ, P 143 w x y z :=
  absurd he (by decide)
private theorem exists_144 (he : Even 144) (h16 : ¬ (16 ∣ 144)) (hne : 144 ≠ 158) : ∃ w x y z : ℕ, P 144 w x y z :=
  absurd (by decide) h16
private theorem exists_145 (he : Even 145) (h16 : ¬ (16 ∣ 145)) (hne : 145 ≠ 158) : ∃ w x y z : ℕ, P 145 w x y z :=
  absurd he (by decide)
private theorem exists_146 (he : Even 146) (h16 : ¬ (16 ∣ 146)) (hne : 146 ≠ 158) : ∃ w x y z : ℕ, P 146 w x y z :=
  ⟨12, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_147 (he : Even 147) (h16 : ¬ (16 ∣ 147)) (hne : 147 ≠ 158) : ∃ w x y z : ℕ, P 147 w x y z :=
  absurd he (by decide)
private theorem exists_148 (he : Even 148) (h16 : ¬ (16 ∣ 148)) (hne : 148 ≠ 158) : ∃ w x y z : ℕ, P 148 w x y z :=
  ⟨10, 0, 2, 0, by unfold P; norm_num⟩
private theorem exists_149 (he : Even 149) (h16 : ¬ (16 ∣ 149)) (hne : 149 ≠ 158) : ∃ w x y z : ℕ, P 149 w x y z :=
  absurd he (by decide)
private theorem exists_150 (he : Even 150) (h16 : ¬ (16 ∣ 150)) (hne : 150 ≠ 158) : ∃ w x y z : ℕ, P 150 w x y z :=
  ⟨10, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (he : Even n) (h16 : ¬ (16 ∣ n)) (hne : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_0 he h16 hne
  · exact exists_1 he h16 hne
  · exact exists_2 he h16 hne
  · exact exists_3 he h16 hne
  · exact exists_4 he h16 hne
  · exact exists_5 he h16 hne
  · exact exists_6 he h16 hne
  · exact exists_7 he h16 hne
  · exact exists_8 he h16 hne
  · exact exists_9 he h16 hne
  · exact exists_10 he h16 hne
  · exact exists_11 he h16 hne
  · exact exists_12 he h16 hne
  · exact exists_13 he h16 hne
  · exact exists_14 he h16 hne
  · exact exists_15 he h16 hne
  · exact exists_16 he h16 hne
  · exact exists_17 he h16 hne
  · exact exists_18 he h16 hne
  · exact exists_19 he h16 hne
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (he : Even n) (h16 : ¬ (16 ∣ n)) (hne : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_20 he h16 hne
  · exact exists_21 he h16 hne
  · exact exists_22 he h16 hne
  · exact exists_23 he h16 hne
  · exact exists_24 he h16 hne
  · exact exists_25 he h16 hne
  · exact exists_26 he h16 hne
  · exact exists_27 he h16 hne
  · exact exists_28 he h16 hne
  · exact exists_29 he h16 hne
  · exact exists_30 he h16 hne
  · exact exists_31 he h16 hne
  · exact exists_32 he h16 hne
  · exact exists_33 he h16 hne
  · exact exists_34 he h16 hne
  · exact exists_35 he h16 hne
  · exact exists_36 he h16 hne
  · exact exists_37 he h16 hne
  · exact exists_38 he h16 hne
  · exact exists_39 he h16 hne
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (he : Even n) (h16 : ¬ (16 ∣ n)) (hne : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_40 he h16 hne
  · exact exists_41 he h16 hne
  · exact exists_42 he h16 hne
  · exact exists_43 he h16 hne
  · exact exists_44 he h16 hne
  · exact exists_45 he h16 hne
  · exact exists_46 he h16 hne
  · exact exists_47 he h16 hne
  · exact exists_48 he h16 hne
  · exact exists_49 he h16 hne
  · exact exists_50 he h16 hne
  · exact exists_51 he h16 hne
  · exact exists_52 he h16 hne
  · exact exists_53 he h16 hne
  · exact exists_54 he h16 hne
  · exact exists_55 he h16 hne
  · exact exists_56 he h16 hne
  · exact exists_57 he h16 hne
  · exact exists_58 he h16 hne
  · exact exists_59 he h16 hne
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (he : Even n) (h16 : ¬ (16 ∣ n)) (hne : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_60 he h16 hne
  · exact exists_61 he h16 hne
  · exact exists_62 he h16 hne
  · exact exists_63 he h16 hne
  · exact exists_64 he h16 hne
  · exact exists_65 he h16 hne
  · exact exists_66 he h16 hne
  · exact exists_67 he h16 hne
  · exact exists_68 he h16 hne
  · exact exists_69 he h16 hne
  · exact exists_70 he h16 hne
  · exact exists_71 he h16 hne
  · exact exists_72 he h16 hne
  · exact exists_73 he h16 hne
  · exact exists_74 he h16 hne
  · exact exists_75 he h16 hne
  · exact exists_76 he h16 hne
  · exact exists_77 he h16 hne
  · exact exists_78 he h16 hne
  · exact exists_79 he h16 hne
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (he : Even n) (h16 : ¬ (16 ∣ n)) (hne : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_80 he h16 hne
  · exact exists_81 he h16 hne
  · exact exists_82 he h16 hne
  · exact exists_83 he h16 hne
  · exact exists_84 he h16 hne
  · exact exists_85 he h16 hne
  · exact exists_86 he h16 hne
  · exact exists_87 he h16 hne
  · exact exists_88 he h16 hne
  · exact exists_89 he h16 hne
  · exact exists_90 he h16 hne
  · exact exists_91 he h16 hne
  · exact exists_92 he h16 hne
  · exact exists_93 he h16 hne
  · exact exists_94 he h16 hne
  · exact exists_95 he h16 hne
  · exact exists_96 he h16 hne
  · exact exists_97 he h16 hne
  · exact exists_98 he h16 hne
  · exact exists_99 he h16 hne
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (he : Even n) (h16 : ¬ (16 ∣ n)) (hne : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_100 he h16 hne
  · exact exists_101 he h16 hne
  · exact exists_102 he h16 hne
  · exact exists_103 he h16 hne
  · exact exists_104 he h16 hne
  · exact exists_105 he h16 hne
  · exact exists_106 he h16 hne
  · exact exists_107 he h16 hne
  · exact exists_108 he h16 hne
  · exact exists_109 he h16 hne
  · exact exists_110 he h16 hne
  · exact exists_111 he h16 hne
  · exact exists_112 he h16 hne
  · exact exists_113 he h16 hne
  · exact exists_114 he h16 hne
  · exact exists_115 he h16 hne
  · exact exists_116 he h16 hne
  · exact exists_117 he h16 hne
  · exact exists_118 he h16 hne
  · exact exists_119 he h16 hne
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (he : Even n) (h16 : ¬ (16 ∣ n)) (hne : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_120 he h16 hne
  · exact exists_121 he h16 hne
  · exact exists_122 he h16 hne
  · exact exists_123 he h16 hne
  · exact exists_124 he h16 hne
  · exact exists_125 he h16 hne
  · exact exists_126 he h16 hne
  · exact exists_127 he h16 hne
  · exact exists_128 he h16 hne
  · exact exists_129 he h16 hne
  · exact exists_130 he h16 hne
  · exact exists_131 he h16 hne
  · exact exists_132 he h16 hne
  · exact exists_133 he h16 hne
  · exact exists_134 he h16 hne
  · exact exists_135 he h16 hne
  · exact exists_136 he h16 hne
  · exact exists_137 he h16 hne
  · exact exists_138 he h16 hne
  · exact exists_139 he h16 hne
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (he : Even n) (h16 : ¬ (16 ∣ n)) (hne : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_140 he h16 hne
  · exact exists_141 he h16 hne
  · exact exists_142 he h16 hne
  · exact exists_143 he h16 hne
  · exact exists_144 he h16 hne
  · exact exists_145 he h16 hne
  · exact exists_146 he h16 hne
  · exact exists_147 he h16 hne
  · exact exists_148 he h16 hne
  · exact exists_149 he h16 hne
  · exact exists_150 he h16 hne

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (he : Even n) (h16 : ¬ (16 ∣ n)) (hne : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) he h16 hne
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) he h16 hne
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) he h16 hne
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) he h16 hne
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) he h16 hne
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) he h16 hne
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) he h16 hne
  exact exists_block_140_150 n h140 hN he h16 hne

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hN he h16 hne
  exact exists_of_range n (Nat.zero_le n) hN he h16 hne

theorem main : H1 → H2 → OMA.R_oeis_a346643_R1.H2 := by
  intro h1 h2 n he h16 hne
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h he h16 hne
  · exact h1 n h he h16 hne

end OMA.R_oeis_a346643_R1_H2_R1
