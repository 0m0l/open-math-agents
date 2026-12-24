import OMAReductions.R_oeis_a230254_R1_H2_R1
import Mathlib

/-
  Every n with 1151 ≤ n ≤ 1300 satisfies oeis-a230254.R1.H2.R1.H2.
  The leftover is every n > 1300.
-/

namespace OMA.R_oeis_a230254_R1_H2_R1_H2_R1

private theorem exists_1151 : ∃ p q : ℕ, p + q = 1151 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1148, by norm_num, by norm_num, ⟨2296, by norm_num⟩, by norm_num⟩
private theorem exists_1152 : ∃ p q : ℕ, p + q = 1152 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨71, 1081, by norm_num, by norm_num, ⟨38916, by norm_num⟩, by norm_num⟩
private theorem exists_1153 : ∃ p q : ℕ, p + q = 1153 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 1110, by norm_num, by norm_num, ⟨24420, by norm_num⟩, by norm_num⟩
private theorem exists_1154 : ∃ p q : ℕ, p + q = 1154 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1135, by norm_num, by norm_num, ⟨11350, by norm_num⟩, by norm_num⟩
private theorem exists_1155 : ∃ p q : ℕ, p + q = 1155 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1138, by norm_num, by norm_num, ⟨10242, by norm_num⟩, by norm_num⟩
private theorem exists_1156 : ∃ p q : ℕ, p + q = 1156 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1149, by norm_num, by norm_num, ⟨4596, by norm_num⟩, by norm_num⟩
private theorem exists_1157 : ∃ p q : ℕ, p + q = 1157 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1154, by norm_num, by norm_num, ⟨2308, by norm_num⟩, by norm_num⟩
private theorem exists_1158 : ∃ p q : ℕ, p + q = 1158 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1155, by norm_num, by norm_num, ⟨2310, by norm_num⟩, by norm_num⟩
private theorem exists_1159 : ∃ p q : ℕ, p + q = 1159 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1154, by norm_num, by norm_num, ⟨3462, by norm_num⟩, by norm_num⟩
private theorem exists_1160 : ∃ p q : ℕ, p + q = 1160 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1141, by norm_num, by norm_num, ⟨11410, by norm_num⟩, by norm_num⟩
private theorem exists_1161 : ∃ p q : ℕ, p + q = 1161 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1156, by norm_num, by norm_num, ⟨3468, by norm_num⟩, by norm_num⟩
private theorem exists_1162 : ∃ p q : ℕ, p + q = 1162 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1160, by norm_num, by norm_num, ⟨1740, by norm_num⟩, by norm_num⟩
private theorem exists_1163 : ∃ p q : ℕ, p + q = 1163 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1140, by norm_num, by norm_num, ⟨13680, by norm_num⟩, by norm_num⟩
private theorem exists_1164 : ∃ p q : ℕ, p + q = 1164 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1141, by norm_num, by norm_num, ⟨13692, by norm_num⟩, by norm_num⟩
private theorem exists_1165 : ∃ p q : ℕ, p + q = 1165 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1148, by norm_num, by norm_num, ⟨10332, by norm_num⟩, by norm_num⟩
private theorem exists_1166 : ∃ p q : ℕ, p + q = 1166 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1164, by norm_num, by norm_num, ⟨1746, by norm_num⟩, by norm_num⟩
private theorem exists_1167 : ∃ p q : ℕ, p + q = 1167 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1144, by norm_num, by norm_num, ⟨13728, by norm_num⟩, by norm_num⟩
private theorem exists_1168 : ∃ p q : ℕ, p + q = 1168 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1149, by norm_num, by norm_num, ⟨11490, by norm_num⟩, by norm_num⟩
private theorem exists_1169 : ∃ p q : ℕ, p + q = 1169 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1166, by norm_num, by norm_num, ⟨2332, by norm_num⟩, by norm_num⟩
private theorem exists_1170 : ∃ p q : ℕ, p + q = 1170 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1168, by norm_num, by norm_num, ⟨1752, by norm_num⟩, by norm_num⟩
private theorem exists_1171 : ∃ p q : ℕ, p + q = 1171 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1166, by norm_num, by norm_num, ⟨3498, by norm_num⟩, by norm_num⟩
private theorem exists_1172 : ∃ p q : ℕ, p + q = 1172 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1169, by norm_num, by norm_num, ⟨2338, by norm_num⟩, by norm_num⟩
private theorem exists_1173 : ∃ p q : ℕ, p + q = 1173 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1170, by norm_num, by norm_num, ⟨2340, by norm_num⟩, by norm_num⟩
private theorem exists_1174 : ∃ p q : ℕ, p + q = 1174 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1172, by norm_num, by norm_num, ⟨1758, by norm_num⟩, by norm_num⟩
private theorem exists_1175 : ∃ p q : ℕ, p + q = 1175 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1170, by norm_num, by norm_num, ⟨3510, by norm_num⟩, by norm_num⟩
private theorem exists_1176 : ∃ p q : ℕ, p + q = 1176 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1173, by norm_num, by norm_num, ⟨2346, by norm_num⟩, by norm_num⟩
private theorem exists_1177 : ∃ p q : ℕ, p + q = 1177 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1172, by norm_num, by norm_num, ⟨3516, by norm_num⟩, by norm_num⟩
private theorem exists_1178 : ∃ p q : ℕ, p + q = 1178 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1175, by norm_num, by norm_num, ⟨2350, by norm_num⟩, by norm_num⟩
private theorem exists_1179 : ∃ p q : ℕ, p + q = 1179 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1162, by norm_num, by norm_num, ⟨10458, by norm_num⟩, by norm_num⟩
private theorem exists_1180 : ∃ p q : ℕ, p + q = 1180 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨79, 1101, by norm_num, by norm_num, ⟨44040, by norm_num⟩, by norm_num⟩
private theorem exists_1181 : ∃ p q : ℕ, p + q = 1181 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1178, by norm_num, by norm_num, ⟨2356, by norm_num⟩, by norm_num⟩
private theorem exists_1182 : ∃ p q : ℕ, p + q = 1182 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1171, by norm_num, by norm_num, ⟨7026, by norm_num⟩, by norm_num⟩
private theorem exists_1183 : ∃ p q : ℕ, p + q = 1183 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1170, by norm_num, by norm_num, ⟨8190, by norm_num⟩, by norm_num⟩
private theorem exists_1184 : ∃ p q : ℕ, p + q = 1184 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1173, by norm_num, by norm_num, ⟨7038, by norm_num⟩, by norm_num⟩
private theorem exists_1185 : ∃ p q : ℕ, p + q = 1185 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1180, by norm_num, by norm_num, ⟨3540, by norm_num⟩, by norm_num⟩
private theorem exists_1186 : ∃ p q : ℕ, p + q = 1186 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1184, by norm_num, by norm_num, ⟨1776, by norm_num⟩, by norm_num⟩
private theorem exists_1187 : ∃ p q : ℕ, p + q = 1187 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1182, by norm_num, by norm_num, ⟨3546, by norm_num⟩, by norm_num⟩
private theorem exists_1188 : ∃ p q : ℕ, p + q = 1188 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1185, by norm_num, by norm_num, ⟨2370, by norm_num⟩, by norm_num⟩
private theorem exists_1189 : ∃ p q : ℕ, p + q = 1189 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1182, by norm_num, by norm_num, ⟨4728, by norm_num⟩, by norm_num⟩
private theorem exists_1190 : ∃ p q : ℕ, p + q = 1190 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1188, by norm_num, by norm_num, ⟨1782, by norm_num⟩, by norm_num⟩
private theorem exists_1191 : ∃ p q : ℕ, p + q = 1191 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1188, by norm_num, by norm_num, ⟨2376, by norm_num⟩, by norm_num⟩
private theorem exists_1192 : ∃ p q : ℕ, p + q = 1192 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1173, by norm_num, by norm_num, ⟨11730, by norm_num⟩, by norm_num⟩
private theorem exists_1193 : ∃ p q : ℕ, p + q = 1193 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1190, by norm_num, by norm_num, ⟨2380, by norm_num⟩, by norm_num⟩
private theorem exists_1194 : ∃ p q : ℕ, p + q = 1194 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1192, by norm_num, by norm_num, ⟨1788, by norm_num⟩, by norm_num⟩
private theorem exists_1195 : ∃ p q : ℕ, p + q = 1195 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1190, by norm_num, by norm_num, ⟨3570, by norm_num⟩, by norm_num⟩
private theorem exists_1196 : ∃ p q : ℕ, p + q = 1196 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 1153, by norm_num, by norm_num, ⟨25366, by norm_num⟩, by norm_num⟩
private theorem exists_1197 : ∃ p q : ℕ, p + q = 1197 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1194, by norm_num, by norm_num, ⟨2388, by norm_num⟩, by norm_num⟩
private theorem exists_1198 : ∃ p q : ℕ, p + q = 1198 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 1155, by norm_num, by norm_num, ⟨25410, by norm_num⟩, by norm_num⟩
private theorem exists_1199 : ∃ p q : ℕ, p + q = 1199 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1196, by norm_num, by norm_num, ⟨2392, by norm_num⟩, by norm_num⟩
private theorem exists_1200 : ∃ p q : ℕ, p + q = 1200 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1153, by norm_num, by norm_num, ⟨27672, by norm_num⟩, by norm_num⟩
private theorem exists_1201 : ∃ p q : ℕ, p + q = 1201 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1188, by norm_num, by norm_num, ⟨8316, by norm_num⟩, by norm_num⟩
private theorem exists_1202 : ∃ p q : ℕ, p + q = 1202 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1200, by norm_num, by norm_num, ⟨1800, by norm_num⟩, by norm_num⟩
private theorem exists_1203 : ∃ p q : ℕ, p + q = 1203 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨53, 1150, by norm_num, by norm_num, ⟨31050, by norm_num⟩, by norm_num⟩
private theorem exists_1204 : ∃ p q : ℕ, p + q = 1204 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1197, by norm_num, by norm_num, ⟨4788, by norm_num⟩, by norm_num⟩
private theorem exists_1205 : ∃ p q : ℕ, p + q = 1205 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1198, by norm_num, by norm_num, ⟨4792, by norm_num⟩, by norm_num⟩
private theorem exists_1206 : ∃ p q : ℕ, p + q = 1206 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1183, by norm_num, by norm_num, ⟨14196, by norm_num⟩, by norm_num⟩
private theorem exists_1207 : ∃ p q : ℕ, p + q = 1207 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1202, by norm_num, by norm_num, ⟨3606, by norm_num⟩, by norm_num⟩
private theorem exists_1208 : ∃ p q : ℕ, p + q = 1208 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1205, by norm_num, by norm_num, ⟨2410, by norm_num⟩, by norm_num⟩
private theorem exists_1209 : ∃ p q : ℕ, p + q = 1209 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1204, by norm_num, by norm_num, ⟨3612, by norm_num⟩, by norm_num⟩
private theorem exists_1210 : ∃ p q : ℕ, p + q = 1210 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1203, by norm_num, by norm_num, ⟨4812, by norm_num⟩, by norm_num⟩
private theorem exists_1211 : ∃ p q : ℕ, p + q = 1211 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1208, by norm_num, by norm_num, ⟨2416, by norm_num⟩, by norm_num⟩
private theorem exists_1212 : ∃ p q : ℕ, p + q = 1212 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1201, by norm_num, by norm_num, ⟨7206, by norm_num⟩, by norm_num⟩
private theorem exists_1213 : ∃ p q : ℕ, p + q = 1213 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1202, by norm_num, by norm_num, ⟨7212, by norm_num⟩, by norm_num⟩
private theorem exists_1214 : ∃ p q : ℕ, p + q = 1214 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1211, by norm_num, by norm_num, ⟨2422, by norm_num⟩, by norm_num⟩
private theorem exists_1215 : ∃ p q : ℕ, p + q = 1215 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1210, by norm_num, by norm_num, ⟨3630, by norm_num⟩, by norm_num⟩
private theorem exists_1216 : ∃ p q : ℕ, p + q = 1216 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1197, by norm_num, by norm_num, ⟨11970, by norm_num⟩, by norm_num⟩
private theorem exists_1217 : ∃ p q : ℕ, p + q = 1217 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1212, by norm_num, by norm_num, ⟨3636, by norm_num⟩, by norm_num⟩
private theorem exists_1218 : ∃ p q : ℕ, p + q = 1218 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1207, by norm_num, by norm_num, ⟨7242, by norm_num⟩, by norm_num⟩
private theorem exists_1219 : ∃ p q : ℕ, p + q = 1219 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1214, by norm_num, by norm_num, ⟨3642, by norm_num⟩, by norm_num⟩
private theorem exists_1220 : ∃ p q : ℕ, p + q = 1220 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1201, by norm_num, by norm_num, ⟨12010, by norm_num⟩, by norm_num⟩
private theorem exists_1221 : ∃ p q : ℕ, p + q = 1221 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1218, by norm_num, by norm_num, ⟨2436, by norm_num⟩, by norm_num⟩
private theorem exists_1222 : ∃ p q : ℕ, p + q = 1222 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1220, by norm_num, by norm_num, ⟨1830, by norm_num⟩, by norm_num⟩
private theorem exists_1223 : ∃ p q : ℕ, p + q = 1223 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1220, by norm_num, by norm_num, ⟨2440, by norm_num⟩, by norm_num⟩
private theorem exists_1224 : ∃ p q : ℕ, p + q = 1224 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨131, 1093, by norm_num, by norm_num, ⟨72138, by norm_num⟩, by norm_num⟩
private theorem exists_1225 : ∃ p q : ℕ, p + q = 1225 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨37, 1188, by norm_num, by norm_num, ⟨22572, by norm_num⟩, by norm_num⟩
private theorem exists_1226 : ∃ p q : ℕ, p + q = 1226 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1223, by norm_num, by norm_num, ⟨2446, by norm_num⟩, by norm_num⟩
private theorem exists_1227 : ∃ p q : ℕ, p + q = 1227 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1216, by norm_num, by norm_num, ⟨7296, by norm_num⟩, by norm_num⟩
private theorem exists_1228 : ∃ p q : ℕ, p + q = 1228 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1205, by norm_num, by norm_num, ⟨14460, by norm_num⟩, by norm_num⟩
private theorem exists_1229 : ∃ p q : ℕ, p + q = 1229 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1224, by norm_num, by norm_num, ⟨3672, by norm_num⟩, by norm_num⟩
private theorem exists_1230 : ∃ p q : ℕ, p + q = 1230 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1183, by norm_num, by norm_num, ⟨28392, by norm_num⟩, by norm_num⟩
private theorem exists_1231 : ∃ p q : ℕ, p + q = 1231 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1220, by norm_num, by norm_num, ⟨7320, by norm_num⟩, by norm_num⟩
private theorem exists_1232 : ∃ p q : ℕ, p + q = 1232 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1229, by norm_num, by norm_num, ⟨2458, by norm_num⟩, by norm_num⟩
private theorem exists_1233 : ∃ p q : ℕ, p + q = 1233 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1222, by norm_num, by norm_num, ⟨7332, by norm_num⟩, by norm_num⟩
private theorem exists_1234 : ∃ p q : ℕ, p + q = 1234 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1227, by norm_num, by norm_num, ⟨4908, by norm_num⟩, by norm_num⟩
private theorem exists_1235 : ∃ p q : ℕ, p + q = 1235 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1230, by norm_num, by norm_num, ⟨3690, by norm_num⟩, by norm_num⟩
private theorem exists_1236 : ∃ p q : ℕ, p + q = 1236 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1233, by norm_num, by norm_num, ⟨2466, by norm_num⟩, by norm_num⟩
private theorem exists_1237 : ∃ p q : ℕ, p + q = 1237 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1232, by norm_num, by norm_num, ⟨3696, by norm_num⟩, by norm_num⟩
private theorem exists_1238 : ∃ p q : ℕ, p + q = 1238 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨71, 1167, by norm_num, by norm_num, ⟨42012, by norm_num⟩, by norm_num⟩
private theorem exists_1239 : ∃ p q : ℕ, p + q = 1239 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1236, by norm_num, by norm_num, ⟨2472, by norm_num⟩, by norm_num⟩
private theorem exists_1240 : ∃ p q : ℕ, p + q = 1240 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1233, by norm_num, by norm_num, ⟨4932, by norm_num⟩, by norm_num⟩
private theorem exists_1241 : ∃ p q : ℕ, p + q = 1241 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1238, by norm_num, by norm_num, ⟨2476, by norm_num⟩, by norm_num⟩
private theorem exists_1242 : ∃ p q : ℕ, p + q = 1242 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1240, by norm_num, by norm_num, ⟨1860, by norm_num⟩, by norm_num⟩
private theorem exists_1243 : ∃ p q : ℕ, p + q = 1243 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1232, by norm_num, by norm_num, ⟨7392, by norm_num⟩, by norm_num⟩
private theorem exists_1244 : ∃ p q : ℕ, p + q = 1244 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1225, by norm_num, by norm_num, ⟨12250, by norm_num⟩, by norm_num⟩
private theorem exists_1245 : ∃ p q : ℕ, p + q = 1245 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1198, by norm_num, by norm_num, ⟨28752, by norm_num⟩, by norm_num⟩
private theorem exists_1246 : ∃ p q : ℕ, p + q = 1246 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1244, by norm_num, by norm_num, ⟨1866, by norm_num⟩, by norm_num⟩
private theorem exists_1247 : ∃ p q : ℕ, p + q = 1247 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1242, by norm_num, by norm_num, ⟨3726, by norm_num⟩, by norm_num⟩
private theorem exists_1248 : ∃ p q : ℕ, p + q = 1248 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1189, by norm_num, by norm_num, ⟨35670, by norm_num⟩, by norm_num⟩
private theorem exists_1249 : ∃ p q : ℕ, p + q = 1249 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1244, by norm_num, by norm_num, ⟨3732, by norm_num⟩, by norm_num⟩
private theorem exists_1250 : ∃ p q : ℕ, p + q = 1250 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1248, by norm_num, by norm_num, ⟨1872, by norm_num⟩, by norm_num⟩
private theorem exists_1251 : ∃ p q : ℕ, p + q = 1251 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1246, by norm_num, by norm_num, ⟨3738, by norm_num⟩, by norm_num⟩
private theorem exists_1252 : ∃ p q : ℕ, p + q = 1252 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1205, by norm_num, by norm_num, ⟨28920, by norm_num⟩, by norm_num⟩
private theorem exists_1253 : ∃ p q : ℕ, p + q = 1253 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1240, by norm_num, by norm_num, ⟨8680, by norm_num⟩, by norm_num⟩
private theorem exists_1254 : ∃ p q : ℕ, p + q = 1254 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1252, by norm_num, by norm_num, ⟨1878, by norm_num⟩, by norm_num⟩
private theorem exists_1255 : ∃ p q : ℕ, p + q = 1255 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1248, by norm_num, by norm_num, ⟨4992, by norm_num⟩, by norm_num⟩
private theorem exists_1256 : ∃ p q : ℕ, p + q = 1256 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1233, by norm_num, by norm_num, ⟨14796, by norm_num⟩, by norm_num⟩
private theorem exists_1257 : ∃ p q : ℕ, p + q = 1257 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1246, by norm_num, by norm_num, ⟨7476, by norm_num⟩, by norm_num⟩
private theorem exists_1258 : ∃ p q : ℕ, p + q = 1258 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1239, by norm_num, by norm_num, ⟨12390, by norm_num⟩, by norm_num⟩
private theorem exists_1259 : ∃ p q : ℕ, p + q = 1259 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1252, by norm_num, by norm_num, ⟨5008, by norm_num⟩, by norm_num⟩
private theorem exists_1260 : ∃ p q : ℕ, p + q = 1260 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨167, 1093, by norm_num, by norm_num, ⟨91812, by norm_num⟩, by norm_num⟩
private theorem exists_1261 : ∃ p q : ℕ, p + q = 1261 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1256, by norm_num, by norm_num, ⟨3768, by norm_num⟩, by norm_num⟩
private theorem exists_1262 : ∃ p q : ℕ, p + q = 1262 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1255, by norm_num, by norm_num, ⟨5020, by norm_num⟩, by norm_num⟩
private theorem exists_1263 : ∃ p q : ℕ, p + q = 1263 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1260, by norm_num, by norm_num, ⟨2520, by norm_num⟩, by norm_num⟩
private theorem exists_1264 : ∃ p q : ℕ, p + q = 1264 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1245, by norm_num, by norm_num, ⟨12450, by norm_num⟩, by norm_num⟩
private theorem exists_1265 : ∃ p q : ℕ, p + q = 1265 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1236, by norm_num, by norm_num, ⟨18540, by norm_num⟩, by norm_num⟩
private theorem exists_1266 : ∃ p q : ℕ, p + q = 1266 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨167, 1099, by norm_num, by norm_num, ⟨92316, by norm_num⟩, by norm_num⟩
private theorem exists_1267 : ∃ p q : ℕ, p + q = 1267 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1256, by norm_num, by norm_num, ⟨7536, by norm_num⟩, by norm_num⟩
private theorem exists_1268 : ∃ p q : ℕ, p + q = 1268 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1265, by norm_num, by norm_num, ⟨2530, by norm_num⟩, by norm_num⟩
private theorem exists_1269 : ∃ p q : ℕ, p + q = 1269 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1264, by norm_num, by norm_num, ⟨3792, by norm_num⟩, by norm_num⟩
private theorem exists_1270 : ∃ p q : ℕ, p + q = 1270 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1251, by norm_num, by norm_num, ⟨12510, by norm_num⟩, by norm_num⟩
private theorem exists_1271 : ∃ p q : ℕ, p + q = 1271 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1260, by norm_num, by norm_num, ⟨7560, by norm_num⟩, by norm_num⟩
private theorem exists_1272 : ∃ p q : ℕ, p + q = 1272 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1269, by norm_num, by norm_num, ⟨2538, by norm_num⟩, by norm_num⟩
private theorem exists_1273 : ∃ p q : ℕ, p + q = 1273 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1262, by norm_num, by norm_num, ⟨7572, by norm_num⟩, by norm_num⟩
private theorem exists_1274 : ∃ p q : ℕ, p + q = 1274 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1271, by norm_num, by norm_num, ⟨2542, by norm_num⟩, by norm_num⟩
private theorem exists_1275 : ∃ p q : ℕ, p + q = 1275 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1246, by norm_num, by norm_num, ⟨18690, by norm_num⟩, by norm_num⟩
private theorem exists_1276 : ∃ p q : ℕ, p + q = 1276 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1269, by norm_num, by norm_num, ⟨5076, by norm_num⟩, by norm_num⟩
private theorem exists_1277 : ∃ p q : ℕ, p + q = 1277 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1274, by norm_num, by norm_num, ⟨2548, by norm_num⟩, by norm_num⟩
private theorem exists_1278 : ∃ p q : ℕ, p + q = 1278 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1275, by norm_num, by norm_num, ⟨2550, by norm_num⟩, by norm_num⟩
private theorem exists_1279 : ∃ p q : ℕ, p + q = 1279 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1274, by norm_num, by norm_num, ⟨3822, by norm_num⟩, by norm_num⟩
private theorem exists_1280 : ∃ p q : ℕ, p + q = 1280 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1261, by norm_num, by norm_num, ⟨12610, by norm_num⟩, by norm_num⟩
private theorem exists_1281 : ∃ p q : ℕ, p + q = 1281 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1278, by norm_num, by norm_num, ⟨2556, by norm_num⟩, by norm_num⟩
private theorem exists_1282 : ∃ p q : ℕ, p + q = 1282 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1275, by norm_num, by norm_num, ⟨5100, by norm_num⟩, by norm_num⟩
private theorem exists_1283 : ∃ p q : ℕ, p + q = 1283 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1264, by norm_num, by norm_num, ⟨12640, by norm_num⟩, by norm_num⟩
private theorem exists_1284 : ∃ p q : ℕ, p + q = 1284 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1273, by norm_num, by norm_num, ⟨7638, by norm_num⟩, by norm_num⟩
private theorem exists_1285 : ∃ p q : ℕ, p + q = 1285 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1278, by norm_num, by norm_num, ⟨5112, by norm_num⟩, by norm_num⟩
private theorem exists_1286 : ∃ p q : ℕ, p + q = 1286 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1267, by norm_num, by norm_num, ⟨12670, by norm_num⟩, by norm_num⟩
private theorem exists_1287 : ∃ p q : ℕ, p + q = 1287 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1282, by norm_num, by norm_num, ⟨3846, by norm_num⟩, by norm_num⟩
private theorem exists_1288 : ∃ p q : ℕ, p + q = 1288 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 1257, by norm_num, by norm_num, ⟨20112, by norm_num⟩, by norm_num⟩
private theorem exists_1289 : ∃ p q : ℕ, p + q = 1289 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1284, by norm_num, by norm_num, ⟨3852, by norm_num⟩, by norm_num⟩
private theorem exists_1290 : ∃ p q : ℕ, p + q = 1290 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1288, by norm_num, by norm_num, ⟨1932, by norm_num⟩, by norm_num⟩
private theorem exists_1291 : ∃ p q : ℕ, p + q = 1291 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1280, by norm_num, by norm_num, ⟨7680, by norm_num⟩, by norm_num⟩
private theorem exists_1292 : ∃ p q : ℕ, p + q = 1292 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1289, by norm_num, by norm_num, ⟨2578, by norm_num⟩, by norm_num⟩
private theorem exists_1293 : ∃ p q : ℕ, p + q = 1293 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1270, by norm_num, by norm_num, ⟨15240, by norm_num⟩, by norm_num⟩
private theorem exists_1294 : ∃ p q : ℕ, p + q = 1294 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1283, by norm_num, by norm_num, ⟨7698, by norm_num⟩, by norm_num⟩
private theorem exists_1295 : ∃ p q : ℕ, p + q = 1295 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1288, by norm_num, by norm_num, ⟨5152, by norm_num⟩, by norm_num⟩
private theorem exists_1296 : ∃ p q : ℕ, p + q = 1296 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1273, by norm_num, by norm_num, ⟨15276, by norm_num⟩, by norm_num⟩
private theorem exists_1297 : ∃ p q : ℕ, p + q = 1297 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1292, by norm_num, by norm_num, ⟨3876, by norm_num⟩, by norm_num⟩
private theorem exists_1298 : ∃ p q : ℕ, p + q = 1298 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1295, by norm_num, by norm_num, ⟨2590, by norm_num⟩, by norm_num⟩
private theorem exists_1299 : ∃ p q : ℕ, p + q = 1299 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1296, by norm_num, by norm_num, ⟨2592, by norm_num⟩, by norm_num⟩
private theorem exists_1300 : ∃ p q : ℕ, p + q = 1300 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨227, 1073, by norm_num, by norm_num, ⟨122322, by norm_num⟩, by norm_num⟩
private theorem exists_block_1151_1170 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1170) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
private theorem exists_block_1171_1190 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1190) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
private theorem exists_block_1191_1210 (n : ℕ) (hlo : 1191 ≤ n) (hhi : n ≤ 1210) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
private theorem exists_block_1211_1230 (n : ℕ) (hlo : 1211 ≤ n) (hhi : n ≤ 1230) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_1225
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
private theorem exists_block_1231_1250 (n : ℕ) (hlo : 1231 ≤ n) (hhi : n ≤ 1250) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
private theorem exists_block_1251_1270 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1270) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
private theorem exists_block_1271_1290 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1290) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284
  · exact exists_1285
  · exact exists_1286
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
private theorem exists_block_1291_1300 (n : ℕ) (hlo : 1291 ≤ n) (hhi : n ≤ 1300) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300

private theorem exists_of_range (n : ℕ) (hn : 1150 < n) (hN : n ≤ 1300) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  rcases Nat.lt_or_ge n 1171 with h1171 | h1171
  · exact exists_block_1151_1170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1171)
  rcases Nat.lt_or_ge n 1191 with h1191 | h1191
  · exact exists_block_1171_1190 n h1171 (Nat.lt_succ_iff.mp h1191)
  rcases Nat.lt_or_ge n 1211 with h1211 | h1211
  · exact exists_block_1191_1210 n h1191 (Nat.lt_succ_iff.mp h1211)
  rcases Nat.lt_or_ge n 1231 with h1231 | h1231
  · exact exists_block_1211_1230 n h1211 (Nat.lt_succ_iff.mp h1231)
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact exists_block_1231_1250 n h1231 (Nat.lt_succ_iff.mp h1251)
  rcases Nat.lt_or_ge n 1271 with h1271 | h1271
  · exact exists_block_1251_1270 n h1251 (Nat.lt_succ_iff.mp h1271)
  rcases Nat.lt_or_ge n 1291 with h1291 | h1291
  · exact exists_block_1271_1290 n h1271 (Nat.lt_succ_iff.mp h1291)
  exact exists_block_1291_1300 n h1291 hN

def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1300 → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a230254_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1300 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a230254_R1_H2_R1_H2_R1
