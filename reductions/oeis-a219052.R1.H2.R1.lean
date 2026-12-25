import OMAReductions.R_oeis_a219052_R1
import Mathlib

/-
  Every n with 1084 < n ≤ 1234 has primes p, q with n = p + q * c n, 2q ≤ n, and p^2+q^2-1 prime.
  The leftover is every n > 1234.
-/

namespace OMA.R_oeis_a219052_R1_H2_R1

private theorem exists_1085 : ∃ p q : ℕ, 1085 = p + q * OMA.S_oeis_a219052.c 1085 ∧ 2 * q ≤ 1085 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ p q : ℕ, 1086 = p + q * OMA.S_oeis_a219052.c 1086 ∧ 2 * q ≤ 1086 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ p q : ℕ, 1087 = p + q * OMA.S_oeis_a219052.c 1087 ∧ 2 * q ≤ 1087 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨941, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ p q : ℕ, 1088 = p + q * OMA.S_oeis_a219052.c 1088 ∧ 2 * q ≤ 1088 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1009, 79, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ p q : ℕ, 1089 = p + q * OMA.S_oeis_a219052.c 1089 ∧ 2 * q ≤ 1089 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 53, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ p q : ℕ, 1090 = p + q * OMA.S_oeis_a219052.c 1090 ∧ 2 * q ≤ 1090 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1061, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ p q : ℕ, 1091 = p + q * OMA.S_oeis_a219052.c 1091 ∧ 2 * q ≤ 1091 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ p q : ℕ, 1092 = p + q * OMA.S_oeis_a219052.c 1092 ∧ 2 * q ≤ 1092 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ p q : ℕ, 1093 = p + q * OMA.S_oeis_a219052.c 1093 ∧ 2 * q ≤ 1093 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1031, 31, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ p q : ℕ, 1094 = p + q * OMA.S_oeis_a219052.c 1094 ∧ 2 * q ≤ 1094 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1087, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ p q : ℕ, 1095 = p + q * OMA.S_oeis_a219052.c 1095 ∧ 2 * q ≤ 1095 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 13, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ p q : ℕ, 1096 = p + q * OMA.S_oeis_a219052.c 1096 ∧ 2 * q ≤ 1096 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1013, 83, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ p q : ℕ, 1097 = p + q * OMA.S_oeis_a219052.c 1097 ∧ 2 * q ≤ 1097 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ p q : ℕ, 1098 = p + q * OMA.S_oeis_a219052.c 1098 ∧ 2 * q ≤ 1098 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ p q : ℕ, 1099 = p + q * OMA.S_oeis_a219052.c 1099 ∧ 2 * q ≤ 1099 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1013, 43, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ p q : ℕ, 1100 = p + q * OMA.S_oeis_a219052.c 1100 ∧ 2 * q ≤ 1100 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1039, 61, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ p q : ℕ, 1101 = p + q * OMA.S_oeis_a219052.c 1101 ∧ 2 * q ≤ 1101 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1087, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p q : ℕ, 1102 = p + q * OMA.S_oeis_a219052.c 1102 ∧ 2 * q ≤ 1102 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨953, 149, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p q : ℕ, 1103 = p + q * OMA.S_oeis_a219052.c 1103 ∧ 2 * q ≤ 1103 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p q : ℕ, 1104 = p + q * OMA.S_oeis_a219052.c 1104 ∧ 2 * q ≤ 1104 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1097, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p q : ℕ, 1105 = p + q * OMA.S_oeis_a219052.c 1105 ∧ 2 * q ≤ 1105 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨887, 109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p q : ℕ, 1106 = p + q * OMA.S_oeis_a219052.c 1106 ∧ 2 * q ≤ 1106 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1009, 97, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p q : ℕ, 1107 = p + q * OMA.S_oeis_a219052.c 1107 ∧ 2 * q ≤ 1107 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1021, 43, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p q : ℕ, 1108 = p + q * OMA.S_oeis_a219052.c 1108 ∧ 2 * q ≤ 1108 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨761, 347, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p q : ℕ, 1109 = p + q * OMA.S_oeis_a219052.c 1109 ∧ 2 * q ≤ 1109 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 23, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p q : ℕ, 1110 = p + q * OMA.S_oeis_a219052.c 1110 ∧ 2 * q ≤ 1110 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 41, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p q : ℕ, 1111 = p + q * OMA.S_oeis_a219052.c 1111 ∧ 2 * q ≤ 1111 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1097, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p q : ℕ, 1112 = p + q * OMA.S_oeis_a219052.c 1112 ∧ 2 * q ≤ 1112 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 61, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p q : ℕ, 1113 = p + q * OMA.S_oeis_a219052.c 1113 ∧ 2 * q ≤ 1113 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨919, 97, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p q : ℕ, 1114 = p + q * OMA.S_oeis_a219052.c 1114 ∧ 2 * q ≤ 1114 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p q : ℕ, 1115 = p + q * OMA.S_oeis_a219052.c 1115 ∧ 2 * q ≤ 1115 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p q : ℕ, 1116 = p + q * OMA.S_oeis_a219052.c 1116 ∧ 2 * q ≤ 1116 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 13, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p q : ℕ, 1117 = p + q * OMA.S_oeis_a219052.c 1117 ∧ 2 * q ≤ 1117 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 67, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p q : ℕ, 1118 = p + q * OMA.S_oeis_a219052.c 1118 ∧ 2 * q ≤ 1118 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1021, 97, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p q : ℕ, 1119 = p + q * OMA.S_oeis_a219052.c 1119 ∧ 2 * q ≤ 1119 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1061, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p q : ℕ, 1120 = p + q * OMA.S_oeis_a219052.c 1120 ∧ 2 * q ≤ 1120 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1049, 71, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ p q : ℕ, 1121 = p + q * OMA.S_oeis_a219052.c 1121 ∧ 2 * q ≤ 1121 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p q : ℕ, 1122 = p + q * OMA.S_oeis_a219052.c 1122 ∧ 2 * q ≤ 1122 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p q : ℕ, 1123 = p + q * OMA.S_oeis_a219052.c 1123 ∧ 2 * q ≤ 1123 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨797, 163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p q : ℕ, 1124 = p + q * OMA.S_oeis_a219052.c 1124 ∧ 2 * q ≤ 1124 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p q : ℕ, 1125 = p + q * OMA.S_oeis_a219052.c 1125 ∧ 2 * q ≤ 1125 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p q : ℕ, 1126 = p + q * OMA.S_oeis_a219052.c 1126 ∧ 2 * q ≤ 1126 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1109, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p q : ℕ, 1127 = p + q * OMA.S_oeis_a219052.c 1127 ∧ 2 * q ≤ 1127 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p q : ℕ, 1128 = p + q * OMA.S_oeis_a219052.c 1128 ∧ 2 * q ≤ 1128 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1109, 19, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p q : ℕ, 1129 = p + q * OMA.S_oeis_a219052.c 1129 ∧ 2 * q ≤ 1129 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 13, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p q : ℕ, 1130 = p + q * OMA.S_oeis_a219052.c 1130 ∧ 2 * q ≤ 1130 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ p q : ℕ, 1131 = p + q * OMA.S_oeis_a219052.c 1131 ∧ 2 * q ≤ 1131 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ p q : ℕ, 1132 = p + q * OMA.S_oeis_a219052.c 1132 ∧ 2 * q ≤ 1132 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 149, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ p q : ℕ, 1133 = p + q * OMA.S_oeis_a219052.c 1133 ∧ 2 * q ≤ 1133 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨859, 137, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ p q : ℕ, 1134 = p + q * OMA.S_oeis_a219052.c 1134 ∧ 2 * q ≤ 1134 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 41, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ p q : ℕ, 1135 = p + q * OMA.S_oeis_a219052.c 1135 ∧ 2 * q ≤ 1135 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1049, 43, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ p q : ℕ, 1136 = p + q * OMA.S_oeis_a219052.c 1136 ∧ 2 * q ≤ 1136 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 67, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ p q : ℕ, 1137 = p + q * OMA.S_oeis_a219052.c 1137 ∧ 2 * q ≤ 1137 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ p q : ℕ, 1138 = p + q * OMA.S_oeis_a219052.c 1138 ∧ 2 * q ≤ 1138 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1097, 41, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ p q : ℕ, 1139 = p + q * OMA.S_oeis_a219052.c 1139 ∧ 2 * q ≤ 1139 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨997, 71, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ p q : ℕ, 1140 = p + q * OMA.S_oeis_a219052.c 1140 ∧ 2 * q ≤ 1140 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 23, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ p q : ℕ, 1141 = p + q * OMA.S_oeis_a219052.c 1141 ∧ 2 * q ≤ 1141 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 61, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ p q : ℕ, 1142 = p + q * OMA.S_oeis_a219052.c 1142 ∧ 2 * q ≤ 1142 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 19, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ p q : ℕ, 1143 = p + q * OMA.S_oeis_a219052.c 1143 ∧ 2 * q ≤ 1143 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1109, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ p q : ℕ, 1144 = p + q * OMA.S_oeis_a219052.c 1144 ∧ 2 * q ≤ 1144 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1031, 113, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ p q : ℕ, 1145 = p + q * OMA.S_oeis_a219052.c 1145 ∧ 2 * q ≤ 1145 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨967, 89, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ p q : ℕ, 1146 = p + q * OMA.S_oeis_a219052.c 1146 ∧ 2 * q ≤ 1146 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1129, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ p q : ℕ, 1147 = p + q * OMA.S_oeis_a219052.c 1147 ∧ 2 * q ≤ 1147 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1109, 19, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ p q : ℕ, 1148 = p + q * OMA.S_oeis_a219052.c 1148 ∧ 2 * q ≤ 1148 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1039, 109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ p q : ℕ, 1149 = p + q * OMA.S_oeis_a219052.c 1149 ∧ 2 * q ≤ 1149 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨991, 79, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ p q : ℕ, 1150 = p + q * OMA.S_oeis_a219052.c 1150 ∧ 2 * q ≤ 1150 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1091, 59, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ p q : ℕ, 1151 = p + q * OMA.S_oeis_a219052.c 1151 ∧ 2 * q ≤ 1151 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ p q : ℕ, 1152 = p + q * OMA.S_oeis_a219052.c 1152 ∧ 2 * q ≤ 1152 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ p q : ℕ, 1153 = p + q * OMA.S_oeis_a219052.c 1153 ∧ 2 * q ≤ 1153 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 67, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ p q : ℕ, 1154 = p + q * OMA.S_oeis_a219052.c 1154 ∧ 2 * q ≤ 1154 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 37, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ p q : ℕ, 1155 = p + q * OMA.S_oeis_a219052.c 1155 ∧ 2 * q ≤ 1155 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1009, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ p q : ℕ, 1156 = p + q * OMA.S_oeis_a219052.c 1156 ∧ 2 * q ≤ 1156 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1109, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ p q : ℕ, 1157 = p + q * OMA.S_oeis_a219052.c 1157 ∧ 2 * q ≤ 1157 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ p q : ℕ, 1158 = p + q * OMA.S_oeis_a219052.c 1158 ∧ 2 * q ≤ 1158 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ p q : ℕ, 1159 = p + q * OMA.S_oeis_a219052.c 1159 ∧ 2 * q ≤ 1159 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1097, 31, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ p q : ℕ, 1160 = p + q * OMA.S_oeis_a219052.c 1160 ∧ 2 * q ≤ 1160 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ p q : ℕ, 1161 = p + q * OMA.S_oeis_a219052.c 1161 ∧ 2 * q ≤ 1161 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 19, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ p q : ℕ, 1162 = p + q * OMA.S_oeis_a219052.c 1162 ∧ 2 * q ≤ 1162 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1109, 53, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ p q : ℕ, 1163 = p + q * OMA.S_oeis_a219052.c 1163 ∧ 2 * q ≤ 1163 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1129, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ p q : ℕ, 1164 = p + q * OMA.S_oeis_a219052.c 1164 ∧ 2 * q ≤ 1164 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ p q : ℕ, 1165 = p + q * OMA.S_oeis_a219052.c 1165 ∧ 2 * q ≤ 1165 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ p q : ℕ, 1166 = p + q * OMA.S_oeis_a219052.c 1166 ∧ 2 * q ≤ 1166 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ p q : ℕ, 1167 = p + q * OMA.S_oeis_a219052.c 1167 ∧ 2 * q ≤ 1167 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ p q : ℕ, 1168 = p + q * OMA.S_oeis_a219052.c 1168 ∧ 2 * q ≤ 1168 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ p q : ℕ, 1169 = p + q * OMA.S_oeis_a219052.c 1169 ∧ 2 * q ≤ 1169 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨991, 89, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ p q : ℕ, 1170 = p + q * OMA.S_oeis_a219052.c 1170 ∧ 2 * q ≤ 1170 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ p q : ℕ, 1171 = p + q * OMA.S_oeis_a219052.c 1171 ∧ 2 * q ≤ 1171 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨773, 199, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ p q : ℕ, 1172 = p + q * OMA.S_oeis_a219052.c 1172 ∧ 2 * q ≤ 1172 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 79, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ p q : ℕ, 1173 = p + q * OMA.S_oeis_a219052.c 1173 ∧ 2 * q ≤ 1173 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1051, 61, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ p q : ℕ, 1174 = p + q * OMA.S_oeis_a219052.c 1174 ∧ 2 * q ≤ 1174 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨983, 191, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ p q : ℕ, 1175 = p + q * OMA.S_oeis_a219052.c 1175 ∧ 2 * q ≤ 1175 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ p q : ℕ, 1176 = p + q * OMA.S_oeis_a219052.c 1176 ∧ 2 * q ≤ 1176 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ p q : ℕ, 1177 = p + q * OMA.S_oeis_a219052.c 1177 ∧ 2 * q ≤ 1177 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 13, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ p q : ℕ, 1178 = p + q * OMA.S_oeis_a219052.c 1178 ∧ 2 * q ≤ 1178 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 61, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ p q : ℕ, 1179 = p + q * OMA.S_oeis_a219052.c 1179 ∧ 2 * q ≤ 1179 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1097, 41, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ p q : ℕ, 1180 = p + q * OMA.S_oeis_a219052.c 1180 ∧ 2 * q ≤ 1180 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1091, 89, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ p q : ℕ, 1181 = p + q * OMA.S_oeis_a219052.c 1181 ∧ 2 * q ≤ 1181 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ p q : ℕ, 1182 = p + q * OMA.S_oeis_a219052.c 1182 ∧ 2 * q ≤ 1182 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ p q : ℕ, 1183 = p + q * OMA.S_oeis_a219052.c 1183 ∧ 2 * q ≤ 1183 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1097, 43, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ p q : ℕ, 1184 = p + q * OMA.S_oeis_a219052.c 1184 ∧ 2 * q ≤ 1184 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 67, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ p q : ℕ, 1185 = p + q * OMA.S_oeis_a219052.c 1185 ∧ 2 * q ≤ 1185 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ p q : ℕ, 1186 = p + q * OMA.S_oeis_a219052.c 1186 ∧ 2 * q ≤ 1186 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1049, 137, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ p q : ℕ, 1187 = p + q * OMA.S_oeis_a219052.c 1187 ∧ 2 * q ≤ 1187 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ p q : ℕ, 1188 = p + q * OMA.S_oeis_a219052.c 1188 ∧ 2 * q ≤ 1188 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 71, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ p q : ℕ, 1189 = p + q * OMA.S_oeis_a219052.c 1189 ∧ 2 * q ≤ 1189 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 43, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ p q : ℕ, 1190 = p + q * OMA.S_oeis_a219052.c 1190 ∧ 2 * q ≤ 1190 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 67, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ p q : ℕ, 1191 = p + q * OMA.S_oeis_a219052.c 1191 ∧ 2 * q ≤ 1191 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1129, 31, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ p q : ℕ, 1192 = p + q * OMA.S_oeis_a219052.c 1192 ∧ 2 * q ≤ 1192 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 5, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ p q : ℕ, 1193 = p + q * OMA.S_oeis_a219052.c 1193 ∧ 2 * q ≤ 1193 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1087, 53, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ p q : ℕ, 1194 = p + q * OMA.S_oeis_a219052.c 1194 ∧ 2 * q ≤ 1194 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ p q : ℕ, 1195 = p + q * OMA.S_oeis_a219052.c 1195 ∧ 2 * q ≤ 1195 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ p q : ℕ, 1196 = p + q * OMA.S_oeis_a219052.c 1196 ∧ 2 * q ≤ 1196 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1093, 103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ p q : ℕ, 1197 = p + q * OMA.S_oeis_a219052.c 1197 ∧ 2 * q ≤ 1197 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 5, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ p q : ℕ, 1198 = p + q * OMA.S_oeis_a219052.c 1198 ∧ 2 * q ≤ 1198 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 5, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ p q : ℕ, 1199 = p + q * OMA.S_oeis_a219052.c 1199 ∧ 2 * q ≤ 1199 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨997, 101, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ p q : ℕ, 1200 = p + q * OMA.S_oeis_a219052.c 1200 ∧ 2 * q ≤ 1200 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ p q : ℕ, 1201 = p + q * OMA.S_oeis_a219052.c 1201 ∧ 2 * q ≤ 1201 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ p q : ℕ, 1202 = p + q * OMA.S_oeis_a219052.c 1202 ∧ 2 * q ≤ 1202 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1129, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ p q : ℕ, 1203 = p + q * OMA.S_oeis_a219052.c 1203 ∧ 2 * q ≤ 1203 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 5, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ p q : ℕ, 1204 = p + q * OMA.S_oeis_a219052.c 1204 ∧ 2 * q ≤ 1204 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ p q : ℕ, 1205 = p + q * OMA.S_oeis_a219052.c 1205 ∧ 2 * q ≤ 1205 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1063, 71, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ p q : ℕ, 1206 = p + q * OMA.S_oeis_a219052.c 1206 ∧ 2 * q ≤ 1206 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 13, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ p q : ℕ, 1207 = p + q * OMA.S_oeis_a219052.c 1207 ∧ 2 * q ≤ 1207 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ p q : ℕ, 1208 = p + q * OMA.S_oeis_a219052.c 1208 ∧ 2 * q ≤ 1208 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1069, 139, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ p q : ℕ, 1209 = p + q * OMA.S_oeis_a219052.c 1209 ∧ 2 * q ≤ 1209 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1091, 59, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ p q : ℕ, 1210 = p + q * OMA.S_oeis_a219052.c 1210 ∧ 2 * q ≤ 1210 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1163, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ p q : ℕ, 1211 = p + q * OMA.S_oeis_a219052.c 1211 ∧ 2 * q ≤ 1211 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ p q : ℕ, 1212 = p + q * OMA.S_oeis_a219052.c 1212 ∧ 2 * q ≤ 1212 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 61, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ p q : ℕ, 1213 = p + q * OMA.S_oeis_a219052.c 1213 ∧ 2 * q ≤ 1213 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 31, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ p q : ℕ, 1214 = p + q * OMA.S_oeis_a219052.c 1214 ∧ 2 * q ≤ 1214 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1087, 127, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ p q : ℕ, 1215 = p + q * OMA.S_oeis_a219052.c 1215 ∧ 2 * q ≤ 1215 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ p q : ℕ, 1216 = p + q * OMA.S_oeis_a219052.c 1216 ∧ 2 * q ≤ 1216 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1103, 113, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ p q : ℕ, 1217 = p + q * OMA.S_oeis_a219052.c 1217 ∧ 2 * q ≤ 1217 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ p q : ℕ, 1218 = p + q * OMA.S_oeis_a219052.c 1218 ∧ 2 * q ≤ 1218 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1109, 109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ p q : ℕ, 1219 = p + q * OMA.S_oeis_a219052.c 1219 ∧ 2 * q ≤ 1219 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1193, 13, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ p q : ℕ, 1220 = p + q * OMA.S_oeis_a219052.c 1220 ∧ 2 * q ≤ 1220 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1123, 97, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ p q : ℕ, 1221 = p + q * OMA.S_oeis_a219052.c 1221 ∧ 2 * q ≤ 1221 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1087, 67, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ p q : ℕ, 1222 = p + q * OMA.S_oeis_a219052.c 1222 ∧ 2 * q ≤ 1222 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 5, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ p q : ℕ, 1223 = p + q * OMA.S_oeis_a219052.c 1223 ∧ 2 * q ≤ 1223 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1117, 53, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ p q : ℕ, 1224 = p + q * OMA.S_oeis_a219052.c 1224 ∧ 2 * q ≤ 1224 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1151, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ p q : ℕ, 1225 = p + q * OMA.S_oeis_a219052.c 1225 ∧ 2 * q ≤ 1225 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1187, 19, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ p q : ℕ, 1226 = p + q * OMA.S_oeis_a219052.c 1226 ∧ 2 * q ≤ 1226 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1153, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ p q : ℕ, 1227 = p + q * OMA.S_oeis_a219052.c 1227 ∧ 2 * q ≤ 1227 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 5, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ p q : ℕ, 1228 = p + q * OMA.S_oeis_a219052.c 1228 ∧ 2 * q ≤ 1228 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1061, 167, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ p q : ℕ, 1229 = p + q * OMA.S_oeis_a219052.c 1229 ∧ 2 * q ≤ 1229 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1171, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ p q : ℕ, 1230 = p + q * OMA.S_oeis_a219052.c 1230 ∧ 2 * q ≤ 1230 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1223, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ p q : ℕ, 1231 = p + q * OMA.S_oeis_a219052.c 1231 ∧ 2 * q ≤ 1231 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨977, 127, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ p q : ℕ, 1232 = p + q * OMA.S_oeis_a219052.c 1232 ∧ 2 * q ≤ 1232 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1033, 199, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ p q : ℕ, 1233 = p + q * OMA.S_oeis_a219052.c 1233 ∧ 2 * q ≤ 1233 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1019, 107, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ p q : ℕ, 1234 = p + q * OMA.S_oeis_a219052.c 1234 ∧ 2 * q ≤ 1234 ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime :=
  by exact ⟨1217, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1085_1104 (n : ℕ) (hlo : 1085 ≤ n) (hhi : n ≤ 1104) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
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
  · exact exists_1100
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
private theorem exists_block_1105_1124 (n : ℕ) (hlo : 1105 ≤ n) (hhi : n ≤ 1124) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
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
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
private theorem exists_block_1125_1144 (n : ℕ) (hlo : 1125 ≤ n) (hhi : n ≤ 1144) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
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
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
private theorem exists_block_1145_1164 (n : ℕ) (hlo : 1145 ≤ n) (hhi : n ≤ 1164) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
private theorem exists_block_1165_1184 (n : ℕ) (hlo : 1165 ≤ n) (hhi : n ≤ 1184) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
private theorem exists_block_1185_1204 (n : ℕ) (hlo : 1185 ≤ n) (hhi : n ≤ 1204) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
private theorem exists_block_1205_1224 (n : ℕ) (hlo : 1205 ≤ n) (hhi : n ≤ 1224) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
private theorem exists_block_1225_1234 (n : ℕ) (hlo : 1225 ≤ n) (hhi : n ≤ 1234) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  interval_cases n
  · exact exists_1225
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234

private theorem exists_of_range (n : ℕ) (hn : 1084 < n) (hN : n ≤ 1234) :
    ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime := by
  rcases Nat.lt_or_ge n 1105 with h1105 | h1105
  · exact exists_block_1085_1104 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1105)
  rcases Nat.lt_or_ge n 1125 with h1125 | h1125
  · exact exists_block_1105_1124 n h1105 (Nat.lt_succ_iff.mp h1125)
  rcases Nat.lt_or_ge n 1145 with h1145 | h1145
  · exact exists_block_1125_1144 n h1125 (Nat.lt_succ_iff.mp h1145)
  rcases Nat.lt_or_ge n 1165 with h1165 | h1165
  · exact exists_block_1145_1164 n h1145 (Nat.lt_succ_iff.mp h1165)
  rcases Nat.lt_or_ge n 1185 with h1185 | h1185
  · exact exists_block_1165_1184 n h1165 (Nat.lt_succ_iff.mp h1185)
  rcases Nat.lt_or_ge n 1205 with h1205 | h1205
  · exact exists_block_1185_1204 n h1185 (Nat.lt_succ_iff.mp h1205)
  rcases Nat.lt_or_ge n 1225 with h1225 | h1225
  · exact exists_block_1205_1224 n h1205 (Nat.lt_succ_iff.mp h1225)
  exact exists_block_1225_1234 n h1225 hN

def H1 : Prop :=
  ∀ n : ℕ, 1084 < n → n ≤ 1234 → ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1234 < n → 784 < n → ∃ p q : ℕ, n = p + q * OMA.S_oeis_a219052.c n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (p ^ 2 + q ^ 2 - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219052_R1.H2 := by
  intro h1 h2 n hn h784
  rcases Nat.lt_or_ge 1234 n with h | h
  · exact h2 n h h784
  · exact h1 n hn h

end OMA.R_oeis_a219052_R1_H2_R1
