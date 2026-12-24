import OMAReductions.R_oeis_a401314_R1
import Mathlib

/-
  Explicit iteration counts for 1000 ≤ n ≤ 1150 of H2 of oeis-a401314.R1.
  The leftover is the same statement for n > 1150.
-/

namespace OMA.R_oeis_a401314_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_1000 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1000) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2000 = 267) (by decide : step^[12] 267 = 2))⟩
private theorem exists_1001 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1001) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2002 = 2141) (by decide : step^[15] 2141 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1002 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1002) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2004 = 51394) (by decide : step^[15] 51394 = 1143)) (by decide : step^[15] 1143 = 58642)) (by decide : step^[15] 58642 = 62626)) (by decide : step^[15] 62626 = 66886)) (by decide : step^[15] 66886 = 11906)) (by decide : step^[15] 11906 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1003 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1003) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2006 = 2146) (by decide : step^[13] 2146 = 2))⟩
private theorem exists_1004 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1004) = 2 :=
  ⟨13, by decide⟩
private theorem exists_1005 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1005) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2010 = 2158) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1006 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1006) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2012 = 1078) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1007 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1007) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2014 = 4306) (by decide : step^[15] 4306 = 383)) (by decide : step^[15] 383 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_1008 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1008) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2016 = 2158) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1009 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1009) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2018 = 45) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1010 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1010) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2020 = 2159) (by decide : step^[15] 2159 = 4613)) (by decide : step^[15] 4613 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1011 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1011) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2022 = 542) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1012 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1012) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2024 = 542) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1013 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1013) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2026 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1014 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1014) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2028 = 45) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1015 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1015) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2030 = 90) (by decide : step^[9] 90 = 2))⟩
private theorem exists_1016 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1016) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2032 = 26062) (by decide : step^[15] 26062 = 27833)) (by decide : step^[15] 27833 = 29726)) (by decide : step^[15] 29726 = 5291)) (by decide : step^[15] 5291 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1017 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1017) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2034 = 1088) (by decide : step^[15] 1088 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1018 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1018) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2036 = 2175) (by decide : step^[15] 2175 = 9294)) (by decide : step^[15] 9294 = 827)) (by decide : step^[15] 827 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1019 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1019) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2038 = 1090) (by decide : step^[15] 1090 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1020 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1020) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2040 = 2186) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1021 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1021) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2042 = 8746) (by decide : step^[15] 8746 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1022 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1022) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2044 = 6554) (by decide : step^[15] 6554 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1023 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1023) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2046 = 8747) (by decide : step^[15] 8747 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1024 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1024) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2048 = 274) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1025 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1025) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2050 = 11) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1026 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1026) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2052 = 2194) (by decide : step^[15] 2194 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1027 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1027) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2054 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1028 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1028) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2056 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1029 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1029) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2058 = 23) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1030 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1030) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2060 = 1102) (by decide : step^[15] 1102 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_1031 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1031) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2062 = 7) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1032 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1032) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2064 = 1103) (by decide : step^[15] 1103 = 56590)) (by decide : step^[15] 56590 = 15110)) (by decide : step^[15] 15110 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1033 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1033) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2066 = 1106) (by decide : step^[15] 1106 = 1184)) (by decide : step^[15] 1184 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1034 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1034) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2068 = 26518) (by decide : step^[15] 26518 = 590)) (by decide : step^[15] 590 = 634)) (by decide : step^[15] 634 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1035 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1035) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2070 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1036 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1036) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2072 = 554) (by decide : step^[8] 554 = 2))⟩
private theorem exists_1037 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1037) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2074 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1038 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1038) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2076 = 278) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1039 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1039) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2078 = 185) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1040 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1040) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2080 = 1114) (by decide : step^[15] 1114 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_1041 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1041) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2082 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1042 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1042) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2084 = 4454) (by decide : step^[15] 4454 = 99)) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1043 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1043) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2086 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1044 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1044) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2088 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1045 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1045) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2090 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1046 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1046) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2092 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1047 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1047) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2094 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1048 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1048) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2096 = 2240) (by decide : step^[15] 2240 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1049 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1049) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2098 = 93) (by decide : step^[15] 93 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1050 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1050) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2100 = 93) (by decide : step^[15] 93 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1051 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1051) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2102 = 2247) (by decide : step^[15] 2247 = 2402)) (by decide : step^[15] 2402 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1052 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1052) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2104 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1053 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1053) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2106 = 188) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1054 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1054) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2108 = 27034) (by decide : step^[15] 27034 = 2410)) (by decide : step^[9] 2410 = 2))⟩
private theorem exists_1055 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1055) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2110 = 2255) (by decide : step^[15] 2255 = 28910)) (by decide : step^[15] 28910 = 2573)) (by decide : step^[15] 2573 = 65974)) (by decide : step^[15] 65974 = 2935)) (by decide : step^[15] 2935 = 6270)) (by decide : step^[15] 6270 = 6698)) (by decide : step^[15] 6698 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1056 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1056) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2112 = 564) (by decide : step^[15] 564 = 302)) (by decide : step^[8] 302 = 2))⟩
private theorem exists_1057 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1057) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2114 = 2266) (by decide : step^[15] 2266 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1058 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1058) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2116 = 27134) (by decide : step^[15] 27134 = 115910)) (by decide : step^[15] 115910 = 2579)) (by decide : step^[15] 2579 = 1378)) (by decide : step^[15] 1378 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1059 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1059) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2118 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1060 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1060) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2120 = 2267) (by decide : step^[15] 2267 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1061 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1061) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2122 = 47) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1062 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1062) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2124 = 23) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1063 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1063) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2126 = 1138) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1064 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1064) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2128 = 568) (by decide : step^[8] 568 = 2))⟩
private theorem exists_1065 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1065) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2130 = 2278) (by decide : step^[15] 2278 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1066 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1066) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2132 = 54674) (by decide : step^[15] 54674 = 2434)) (by decide : step^[15] 2434 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1067 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1067) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2134 = 574) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_1068 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1068) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2136 = 574) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_1069 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1069) = 2 :=
  ⟨13, by decide⟩
private theorem exists_1070 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1070) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2140 = 47) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1071 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1071) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2142 = 2290) (by decide : step^[15] 2290 = 612)) (by decide : step^[15] 612 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1072 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1072) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2144 = 573) (by decide : step^[15] 573 = 153)) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1073 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1073) = 2 :=
  ⟨13, by decide⟩
private theorem exists_1074 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1074) = 2 :=
  ⟨13, by decide⟩
private theorem exists_1075 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1075) = 2 :=
  ⟨14, by decide⟩
private theorem exists_1076 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1076) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2152 = 2302) (by decide : step^[15] 2302 = 4920)) (by decide : step^[15] 4920 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1077 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1077) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2154 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1078 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1078) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2156 = 1154) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1079 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1079) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2158 = 384) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1080 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1080) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2160 = 55402) (by decide : step^[15] 55402 = 2470)) (by decide : step^[15] 2470 = 440)) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1081 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1081) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2162 = 290) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1082 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1082) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2164 = 2312) (by decide : step^[15] 2312 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1083 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1083) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2166 = 96) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1084 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1084) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2168 = 24) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1085 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1085) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2170 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_1086 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1086) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2172 = 2321) (by decide : step^[15] 2321 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1087 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1087) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2174 = 193) (by decide : step^[15] 193 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1088 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1088) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2176 = 146) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1089 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1089) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2178 = 24) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1090 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1090) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2180 = 582) (by decide : step^[15] 582 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1091 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1091) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2182 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_1092 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1092) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2184 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_1093 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1093) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2186 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1094 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1094) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2188 = 4678) (by decide : step^[15] 4678 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1095 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1095) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2190 = 585) (by decide : step^[15] 585 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1096 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1096) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2192 = 1174) (by decide : step^[15] 1174 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1097 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1097) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2194 = 195) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1098 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1098) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2196 = 2346) (by decide : step^[15] 2346 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1099 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1099) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2198 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1100 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1100) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2200 = 294) (by decide : step^[15] 294 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1101 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1101) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2202 = 197) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1102 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1102) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2204 = 14134) (by decide : step^[15] 14134 = 1258)) (by decide : step^[15] 1258 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1103 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1103) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2206 = 394) (by decide : step^[15] 394 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1104 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1104) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2208 = 1186) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1105 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1105) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2210 = 197) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1106 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1106) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2212 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_1107 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1107) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2214 = 4738) (by decide : step^[15] 4738 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1108 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1108) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2216 = 4738) (by decide : step^[15] 4738 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1109 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1109) = 2 :=
  ⟨9, by decide⟩
private theorem exists_1110 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1110) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2220 = 1187) (by decide : step^[15] 1187 = 30454)) (by decide : step^[15] 30454 = 16262)) (by decide : step^[15] 16262 = 17374)) (by decide : step^[15] 17374 = 18555)) (by decide : step^[15] 18555 = 39634)) (by decide : step^[15] 39634 = 3527)) (by decide : step^[15] 3527 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1111 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1111) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2222 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1112 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1112) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2224 = 3566) (by decide : step^[15] 3566 = 3814)) (by decide : step^[15] 3814 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_1113 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1113) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2226 = 598) (by decide : step^[15] 598 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1114 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1114) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2228 = 49) (by decide : step^[15] 49 = 2))⟩
private theorem exists_1115 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1115) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2230 = 2384) (by decide : step^[15] 2384 = 318)) (by decide : step^[15] 318 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1116 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1116) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2232 = 50) (by decide : step^[15] 50 = 2))⟩
private theorem exists_1117 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1117) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2234 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1118 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1118) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2236 = 57346) (by decide : step^[15] 57346 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1119 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1119) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2238 = 4786) (by decide : step^[15] 4786 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1120 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1120) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2240 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1121 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1121) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2242 = 50) (by decide : step^[15] 50 = 2))⟩
private theorem exists_1122 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1122) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2244 = 2398) (by decide : step^[15] 2398 = 213)) (by decide : step^[15] 213 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1123 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1123) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2246 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1124 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1124) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2248 = 50) (by decide : step^[15] 50 = 2))⟩
private theorem exists_1125 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1125) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2250 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1126 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1126) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2252 = 2410) (by decide : step^[9] 2410 = 2))⟩
private theorem exists_1127 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1127) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2254 = 2409) (by decide : step^[15] 2409 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1128 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1128) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2256 = 14470) (by decide : step^[15] 14470 = 644)) (by decide : step^[15] 644 = 4138)) (by decide : step^[15] 4138 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1129 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1129) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2258 = 100) (by decide : step^[9] 100 = 2))⟩
private theorem exists_1130 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1130) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2260 = 4829) (by decide : step^[15] 4829 = 2579)) (by decide : step^[15] 2579 = 1378)) (by decide : step^[15] 1378 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1131 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1131) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2262 = 1210) (by decide : step^[9] 1210 = 2))⟩
private theorem exists_1132 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1132) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2264 = 1214) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1133 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1133) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2266 = 4858) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1134 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1134) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2268 = 1214) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1135 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1135) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2270 = 2426) (by decide : step^[15] 2426 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1136 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1136) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2272 = 2429) (by decide : step^[15] 2429 = 1297)) (by decide : step^[15] 1297 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1137 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1137) = 2 :=
  ⟨9, by decide⟩
private theorem exists_1138 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1138) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2276 = 608) (by decide : step^[15] 608 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1139 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1139) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2278 = 1222) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1140 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1140) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2280 = 1222) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1141 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1141) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2282 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1142 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1142) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2284 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1143 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1143) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2286 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1144 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1144) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2288 = 2446) (by decide : step^[15] 2446 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1145 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1145) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2290 = 612) (by decide : step^[15] 612 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1146 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1146) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2292 = 1224) (by decide : step^[15] 1224 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1147 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1147) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2294 = 614) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1148 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1148) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2296 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1149 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1149) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2298 = 102) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1150 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1150) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2300 = 614) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_block_1000_1019 (n : ℕ) (hlo : 1000 ≤ n) (hhi : n ≤ 1019) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1000
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
private theorem exists_block_1020_1039 (n : ℕ) (hlo : 1020 ≤ n) (hhi : n ≤ 1039) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
private theorem exists_block_1040_1059 (n : ℕ) (hlo : 1040 ≤ n) (hhi : n ≤ 1059) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
private theorem exists_block_1060_1079 (n : ℕ) (hlo : 1060 ≤ n) (hhi : n ≤ 1079) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
private theorem exists_block_1080_1099 (n : ℕ) (hlo : 1080 ≤ n) (hhi : n ≤ 1099) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
private theorem exists_block_1100_1119 (n : ℕ) (hlo : 1100 ≤ n) (hhi : n ≤ 1119) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1100
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
private theorem exists_block_1120_1139 (n : ℕ) (hlo : 1120 ≤ n) (hhi : n ≤ 1139) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
private theorem exists_block_1140_1150 (n : ℕ) (hlo : 1140 ≤ n) (hhi : n ≤ 1150) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150

private theorem exists_of_range (n : ℕ) (hlo : 1000 ≤ n) (hN : n ≤ 1150) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  rcases Nat.lt_or_ge n 1020 with h1020 | h1020
  · exact exists_block_1000_1019 n hlo (Nat.lt_succ_iff.mp h1020)
  rcases Nat.lt_or_ge n 1040 with h1040 | h1040
  · exact exists_block_1020_1039 n h1020 (Nat.lt_succ_iff.mp h1040)
  rcases Nat.lt_or_ge n 1060 with h1060 | h1060
  · exact exists_block_1040_1059 n h1040 (Nat.lt_succ_iff.mp h1060)
  rcases Nat.lt_or_ge n 1080 with h1080 | h1080
  · exact exists_block_1060_1079 n h1060 (Nat.lt_succ_iff.mp h1080)
  rcases Nat.lt_or_ge n 1100 with h1100 | h1100
  · exact exists_block_1080_1099 n h1080 (Nat.lt_succ_iff.mp h1100)
  rcases Nat.lt_or_ge n 1120 with h1120 | h1120
  · exact exists_block_1100_1119 n h1100 (Nat.lt_succ_iff.mp h1120)
  rcases Nat.lt_or_ge n 1140 with h1140 | h1140
  · exact exists_block_1120_1139 n h1120 (Nat.lt_succ_iff.mp h1140)
  exact exists_block_1140_1150 n h1140 hN

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n ≤ 1150 → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  exact exists_of_range n hlo hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R1.H2 := by
  intro h1 h2 n hlo
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hlo h

end OMA.R_oeis_a401314_R1_H2_R1
