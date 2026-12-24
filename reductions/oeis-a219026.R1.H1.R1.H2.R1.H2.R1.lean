import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1
import Mathlib

/-
  Every odd n with 1151 ≤ n ≤ 1450 satisfies oeis-a219026.R1.H1.R1.H2.R1.H2.
  The leftover is every odd n > 1450.
-/

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1

private theorem exists_1151 (_ : Odd 1151) : ∃ p : ℕ, p ≤ 1151 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1151 - p) ∧ Nat.Prime (2 * 1151 + p - 2) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (ho : Odd 1152) : ∃ p : ℕ, p ≤ 1152 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1152 - p) ∧ Nat.Prime (2 * 1152 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1153 (_ : Odd 1153) : ∃ p : ℕ, p ≤ 1153 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1153 - p) ∧ Nat.Prime (2 * 1153 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (ho : Odd 1154) : ∃ p : ℕ, p ≤ 1154 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1154 - p) ∧ Nat.Prime (2 * 1154 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1155 (_ : Odd 1155) : ∃ p : ℕ, p ≤ 1155 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1155 - p) ∧ Nat.Prime (2 * 1155 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (ho : Odd 1156) : ∃ p : ℕ, p ≤ 1156 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1156 - p) ∧ Nat.Prime (2 * 1156 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1157 (_ : Odd 1157) : ∃ p : ℕ, p ≤ 1157 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1157 - p) ∧ Nat.Prime (2 * 1157 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (ho : Odd 1158) : ∃ p : ℕ, p ≤ 1158 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1158 - p) ∧ Nat.Prime (2 * 1158 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1159 (_ : Odd 1159) : ∃ p : ℕ, p ≤ 1159 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1159 - p) ∧ Nat.Prime (2 * 1159 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (ho : Odd 1160) : ∃ p : ℕ, p ≤ 1160 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1160 - p) ∧ Nat.Prime (2 * 1160 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1161 (_ : Odd 1161) : ∃ p : ℕ, p ≤ 1161 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1161 - p) ∧ Nat.Prime (2 * 1161 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (ho : Odd 1162) : ∃ p : ℕ, p ≤ 1162 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1162 - p) ∧ Nat.Prime (2 * 1162 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1163 (_ : Odd 1163) : ∃ p : ℕ, p ≤ 1163 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1163 - p) ∧ Nat.Prime (2 * 1163 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (ho : Odd 1164) : ∃ p : ℕ, p ≤ 1164 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1164 - p) ∧ Nat.Prime (2 * 1164 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1165 (_ : Odd 1165) : ∃ p : ℕ, p ≤ 1165 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1165 - p) ∧ Nat.Prime (2 * 1165 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (ho : Odd 1166) : ∃ p : ℕ, p ≤ 1166 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1166 - p) ∧ Nat.Prime (2 * 1166 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1167 (_ : Odd 1167) : ∃ p : ℕ, p ≤ 1167 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1167 - p) ∧ Nat.Prime (2 * 1167 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (ho : Odd 1168) : ∃ p : ℕ, p ≤ 1168 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1168 - p) ∧ Nat.Prime (2 * 1168 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1169 (_ : Odd 1169) : ∃ p : ℕ, p ≤ 1169 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1169 - p) ∧ Nat.Prime (2 * 1169 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (ho : Odd 1170) : ∃ p : ℕ, p ≤ 1170 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1170 - p) ∧ Nat.Prime (2 * 1170 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1171 (_ : Odd 1171) : ∃ p : ℕ, p ≤ 1171 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1171 - p) ∧ Nat.Prime (2 * 1171 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (ho : Odd 1172) : ∃ p : ℕ, p ≤ 1172 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1172 - p) ∧ Nat.Prime (2 * 1172 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1173 (_ : Odd 1173) : ∃ p : ℕ, p ≤ 1173 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1173 - p) ∧ Nat.Prime (2 * 1173 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (ho : Odd 1174) : ∃ p : ℕ, p ≤ 1174 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1174 - p) ∧ Nat.Prime (2 * 1174 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1175 (_ : Odd 1175) : ∃ p : ℕ, p ≤ 1175 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1175 - p) ∧ Nat.Prime (2 * 1175 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (ho : Odd 1176) : ∃ p : ℕ, p ≤ 1176 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1176 - p) ∧ Nat.Prime (2 * 1176 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1177 (_ : Odd 1177) : ∃ p : ℕ, p ≤ 1177 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1177 - p) ∧ Nat.Prime (2 * 1177 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 (ho : Odd 1178) : ∃ p : ℕ, p ≤ 1178 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1178 - p) ∧ Nat.Prime (2 * 1178 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1179 (_ : Odd 1179) : ∃ p : ℕ, p ≤ 1179 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1179 - p) ∧ Nat.Prime (2 * 1179 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (ho : Odd 1180) : ∃ p : ℕ, p ≤ 1180 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1180 - p) ∧ Nat.Prime (2 * 1180 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1181 (_ : Odd 1181) : ∃ p : ℕ, p ≤ 1181 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1181 - p) ∧ Nat.Prime (2 * 1181 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (ho : Odd 1182) : ∃ p : ℕ, p ≤ 1182 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1182 - p) ∧ Nat.Prime (2 * 1182 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1183 (_ : Odd 1183) : ∃ p : ℕ, p ≤ 1183 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1183 - p) ∧ Nat.Prime (2 * 1183 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (ho : Odd 1184) : ∃ p : ℕ, p ≤ 1184 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1184 - p) ∧ Nat.Prime (2 * 1184 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1185 (_ : Odd 1185) : ∃ p : ℕ, p ≤ 1185 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1185 - p) ∧ Nat.Prime (2 * 1185 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 (ho : Odd 1186) : ∃ p : ℕ, p ≤ 1186 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1186 - p) ∧ Nat.Prime (2 * 1186 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1187 (_ : Odd 1187) : ∃ p : ℕ, p ≤ 1187 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1187 - p) ∧ Nat.Prime (2 * 1187 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (ho : Odd 1188) : ∃ p : ℕ, p ≤ 1188 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1188 - p) ∧ Nat.Prime (2 * 1188 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1189 (_ : Odd 1189) : ∃ p : ℕ, p ≤ 1189 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1189 - p) ∧ Nat.Prime (2 * 1189 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (ho : Odd 1190) : ∃ p : ℕ, p ≤ 1190 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1190 - p) ∧ Nat.Prime (2 * 1190 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1191 (_ : Odd 1191) : ∃ p : ℕ, p ≤ 1191 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1191 - p) ∧ Nat.Prime (2 * 1191 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (ho : Odd 1192) : ∃ p : ℕ, p ≤ 1192 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1192 - p) ∧ Nat.Prime (2 * 1192 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1193 (_ : Odd 1193) : ∃ p : ℕ, p ≤ 1193 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1193 - p) ∧ Nat.Prime (2 * 1193 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (ho : Odd 1194) : ∃ p : ℕ, p ≤ 1194 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1194 - p) ∧ Nat.Prime (2 * 1194 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1195 (_ : Odd 1195) : ∃ p : ℕ, p ≤ 1195 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1195 - p) ∧ Nat.Prime (2 * 1195 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (ho : Odd 1196) : ∃ p : ℕ, p ≤ 1196 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1196 - p) ∧ Nat.Prime (2 * 1196 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1197 (_ : Odd 1197) : ∃ p : ℕ, p ≤ 1197 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1197 - p) ∧ Nat.Prime (2 * 1197 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (ho : Odd 1198) : ∃ p : ℕ, p ≤ 1198 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1198 - p) ∧ Nat.Prime (2 * 1198 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1199 (_ : Odd 1199) : ∃ p : ℕ, p ≤ 1199 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1199 - p) ∧ Nat.Prime (2 * 1199 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (ho : Odd 1200) : ∃ p : ℕ, p ≤ 1200 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1200 - p) ∧ Nat.Prime (2 * 1200 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1201 (_ : Odd 1201) : ∃ p : ℕ, p ≤ 1201 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1201 - p) ∧ Nat.Prime (2 * 1201 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (ho : Odd 1202) : ∃ p : ℕ, p ≤ 1202 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1202 - p) ∧ Nat.Prime (2 * 1202 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1203 (_ : Odd 1203) : ∃ p : ℕ, p ≤ 1203 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1203 - p) ∧ Nat.Prime (2 * 1203 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (ho : Odd 1204) : ∃ p : ℕ, p ≤ 1204 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1204 - p) ∧ Nat.Prime (2 * 1204 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1205 (_ : Odd 1205) : ∃ p : ℕ, p ≤ 1205 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1205 - p) ∧ Nat.Prime (2 * 1205 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 (ho : Odd 1206) : ∃ p : ℕ, p ≤ 1206 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1206 - p) ∧ Nat.Prime (2 * 1206 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1207 (_ : Odd 1207) : ∃ p : ℕ, p ≤ 1207 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1207 - p) ∧ Nat.Prime (2 * 1207 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 (ho : Odd 1208) : ∃ p : ℕ, p ≤ 1208 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1208 - p) ∧ Nat.Prime (2 * 1208 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1209 (_ : Odd 1209) : ∃ p : ℕ, p ≤ 1209 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1209 - p) ∧ Nat.Prime (2 * 1209 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 (ho : Odd 1210) : ∃ p : ℕ, p ≤ 1210 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1210 - p) ∧ Nat.Prime (2 * 1210 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1211 (_ : Odd 1211) : ∃ p : ℕ, p ≤ 1211 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1211 - p) ∧ Nat.Prime (2 * 1211 + p - 2) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (ho : Odd 1212) : ∃ p : ℕ, p ≤ 1212 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1212 - p) ∧ Nat.Prime (2 * 1212 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1213 (_ : Odd 1213) : ∃ p : ℕ, p ≤ 1213 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1213 - p) ∧ Nat.Prime (2 * 1213 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (ho : Odd 1214) : ∃ p : ℕ, p ≤ 1214 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1214 - p) ∧ Nat.Prime (2 * 1214 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1215 (_ : Odd 1215) : ∃ p : ℕ, p ≤ 1215 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1215 - p) ∧ Nat.Prime (2 * 1215 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 (ho : Odd 1216) : ∃ p : ℕ, p ≤ 1216 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1216 - p) ∧ Nat.Prime (2 * 1216 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1217 (_ : Odd 1217) : ∃ p : ℕ, p ≤ 1217 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1217 - p) ∧ Nat.Prime (2 * 1217 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (ho : Odd 1218) : ∃ p : ℕ, p ≤ 1218 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1218 - p) ∧ Nat.Prime (2 * 1218 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1219 (_ : Odd 1219) : ∃ p : ℕ, p ≤ 1219 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1219 - p) ∧ Nat.Prime (2 * 1219 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 (ho : Odd 1220) : ∃ p : ℕ, p ≤ 1220 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1220 - p) ∧ Nat.Prime (2 * 1220 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1221 (_ : Odd 1221) : ∃ p : ℕ, p ≤ 1221 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1221 - p) ∧ Nat.Prime (2 * 1221 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 (ho : Odd 1222) : ∃ p : ℕ, p ≤ 1222 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1222 - p) ∧ Nat.Prime (2 * 1222 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1223 (_ : Odd 1223) : ∃ p : ℕ, p ≤ 1223 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1223 - p) ∧ Nat.Prime (2 * 1223 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (ho : Odd 1224) : ∃ p : ℕ, p ≤ 1224 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1224 - p) ∧ Nat.Prime (2 * 1224 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1225 (_ : Odd 1225) : ∃ p : ℕ, p ≤ 1225 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1225 - p) ∧ Nat.Prime (2 * 1225 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 (ho : Odd 1226) : ∃ p : ℕ, p ≤ 1226 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1226 - p) ∧ Nat.Prime (2 * 1226 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1227 (_ : Odd 1227) : ∃ p : ℕ, p ≤ 1227 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1227 - p) ∧ Nat.Prime (2 * 1227 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 (ho : Odd 1228) : ∃ p : ℕ, p ≤ 1228 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1228 - p) ∧ Nat.Prime (2 * 1228 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1229 (_ : Odd 1229) : ∃ p : ℕ, p ≤ 1229 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1229 - p) ∧ Nat.Prime (2 * 1229 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (ho : Odd 1230) : ∃ p : ℕ, p ≤ 1230 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1230 - p) ∧ Nat.Prime (2 * 1230 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1231 (_ : Odd 1231) : ∃ p : ℕ, p ≤ 1231 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1231 - p) ∧ Nat.Prime (2 * 1231 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (ho : Odd 1232) : ∃ p : ℕ, p ≤ 1232 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1232 - p) ∧ Nat.Prime (2 * 1232 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1233 (_ : Odd 1233) : ∃ p : ℕ, p ≤ 1233 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1233 - p) ∧ Nat.Prime (2 * 1233 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 (ho : Odd 1234) : ∃ p : ℕ, p ≤ 1234 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1234 - p) ∧ Nat.Prime (2 * 1234 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1235 (_ : Odd 1235) : ∃ p : ℕ, p ≤ 1235 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1235 - p) ∧ Nat.Prime (2 * 1235 + p - 2) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 (ho : Odd 1236) : ∃ p : ℕ, p ≤ 1236 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1236 - p) ∧ Nat.Prime (2 * 1236 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1237 (_ : Odd 1237) : ∃ p : ℕ, p ≤ 1237 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1237 - p) ∧ Nat.Prime (2 * 1237 + p - 2) :=
  ⟨331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (ho : Odd 1238) : ∃ p : ℕ, p ≤ 1238 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1238 - p) ∧ Nat.Prime (2 * 1238 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1239 (_ : Odd 1239) : ∃ p : ℕ, p ≤ 1239 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1239 - p) ∧ Nat.Prime (2 * 1239 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 (ho : Odd 1240) : ∃ p : ℕ, p ≤ 1240 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1240 - p) ∧ Nat.Prime (2 * 1240 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1241 (_ : Odd 1241) : ∃ p : ℕ, p ≤ 1241 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1241 - p) ∧ Nat.Prime (2 * 1241 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (ho : Odd 1242) : ∃ p : ℕ, p ≤ 1242 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1242 - p) ∧ Nat.Prime (2 * 1242 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1243 (_ : Odd 1243) : ∃ p : ℕ, p ≤ 1243 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1243 - p) ∧ Nat.Prime (2 * 1243 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 (ho : Odd 1244) : ∃ p : ℕ, p ≤ 1244 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1244 - p) ∧ Nat.Prime (2 * 1244 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1245 (_ : Odd 1245) : ∃ p : ℕ, p ≤ 1245 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1245 - p) ∧ Nat.Prime (2 * 1245 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 (ho : Odd 1246) : ∃ p : ℕ, p ≤ 1246 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1246 - p) ∧ Nat.Prime (2 * 1246 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1247 (_ : Odd 1247) : ∃ p : ℕ, p ≤ 1247 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1247 - p) ∧ Nat.Prime (2 * 1247 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 (ho : Odd 1248) : ∃ p : ℕ, p ≤ 1248 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1248 - p) ∧ Nat.Prime (2 * 1248 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1249 (_ : Odd 1249) : ∃ p : ℕ, p ≤ 1249 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1249 - p) ∧ Nat.Prime (2 * 1249 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (ho : Odd 1250) : ∃ p : ℕ, p ≤ 1250 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1250 - p) ∧ Nat.Prime (2 * 1250 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1251 (_ : Odd 1251) : ∃ p : ℕ, p ≤ 1251 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1251 - p) ∧ Nat.Prime (2 * 1251 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (ho : Odd 1252) : ∃ p : ℕ, p ≤ 1252 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1252 - p) ∧ Nat.Prime (2 * 1252 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1253 (_ : Odd 1253) : ∃ p : ℕ, p ≤ 1253 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1253 - p) ∧ Nat.Prime (2 * 1253 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 (ho : Odd 1254) : ∃ p : ℕ, p ≤ 1254 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1254 - p) ∧ Nat.Prime (2 * 1254 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1255 (_ : Odd 1255) : ∃ p : ℕ, p ≤ 1255 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1255 - p) ∧ Nat.Prime (2 * 1255 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 (ho : Odd 1256) : ∃ p : ℕ, p ≤ 1256 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1256 - p) ∧ Nat.Prime (2 * 1256 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1257 (_ : Odd 1257) : ∃ p : ℕ, p ≤ 1257 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1257 - p) ∧ Nat.Prime (2 * 1257 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 (ho : Odd 1258) : ∃ p : ℕ, p ≤ 1258 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1258 - p) ∧ Nat.Prime (2 * 1258 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1259 (_ : Odd 1259) : ∃ p : ℕ, p ≤ 1259 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1259 - p) ∧ Nat.Prime (2 * 1259 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (ho : Odd 1260) : ∃ p : ℕ, p ≤ 1260 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1260 - p) ∧ Nat.Prime (2 * 1260 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1261 (_ : Odd 1261) : ∃ p : ℕ, p ≤ 1261 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1261 - p) ∧ Nat.Prime (2 * 1261 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (ho : Odd 1262) : ∃ p : ℕ, p ≤ 1262 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1262 - p) ∧ Nat.Prime (2 * 1262 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1263 (_ : Odd 1263) : ∃ p : ℕ, p ≤ 1263 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1263 - p) ∧ Nat.Prime (2 * 1263 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (ho : Odd 1264) : ∃ p : ℕ, p ≤ 1264 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1264 - p) ∧ Nat.Prime (2 * 1264 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1265 (_ : Odd 1265) : ∃ p : ℕ, p ≤ 1265 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1265 - p) ∧ Nat.Prime (2 * 1265 + p - 2) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 (ho : Odd 1266) : ∃ p : ℕ, p ≤ 1266 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1266 - p) ∧ Nat.Prime (2 * 1266 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1267 (_ : Odd 1267) : ∃ p : ℕ, p ≤ 1267 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1267 - p) ∧ Nat.Prime (2 * 1267 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 (ho : Odd 1268) : ∃ p : ℕ, p ≤ 1268 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1268 - p) ∧ Nat.Prime (2 * 1268 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1269 (_ : Odd 1269) : ∃ p : ℕ, p ≤ 1269 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1269 - p) ∧ Nat.Prime (2 * 1269 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (ho : Odd 1270) : ∃ p : ℕ, p ≤ 1270 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1270 - p) ∧ Nat.Prime (2 * 1270 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1271 (_ : Odd 1271) : ∃ p : ℕ, p ≤ 1271 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1271 - p) ∧ Nat.Prime (2 * 1271 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (ho : Odd 1272) : ∃ p : ℕ, p ≤ 1272 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1272 - p) ∧ Nat.Prime (2 * 1272 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1273 (_ : Odd 1273) : ∃ p : ℕ, p ≤ 1273 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1273 - p) ∧ Nat.Prime (2 * 1273 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (ho : Odd 1274) : ∃ p : ℕ, p ≤ 1274 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1274 - p) ∧ Nat.Prime (2 * 1274 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1275 (_ : Odd 1275) : ∃ p : ℕ, p ≤ 1275 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1275 - p) ∧ Nat.Prime (2 * 1275 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (ho : Odd 1276) : ∃ p : ℕ, p ≤ 1276 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1276 - p) ∧ Nat.Prime (2 * 1276 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1277 (_ : Odd 1277) : ∃ p : ℕ, p ≤ 1277 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1277 - p) ∧ Nat.Prime (2 * 1277 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (ho : Odd 1278) : ∃ p : ℕ, p ≤ 1278 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1278 - p) ∧ Nat.Prime (2 * 1278 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1279 (_ : Odd 1279) : ∃ p : ℕ, p ≤ 1279 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1279 - p) ∧ Nat.Prime (2 * 1279 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (ho : Odd 1280) : ∃ p : ℕ, p ≤ 1280 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1280 - p) ∧ Nat.Prime (2 * 1280 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1281 (_ : Odd 1281) : ∃ p : ℕ, p ≤ 1281 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1281 - p) ∧ Nat.Prime (2 * 1281 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (ho : Odd 1282) : ∃ p : ℕ, p ≤ 1282 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1282 - p) ∧ Nat.Prime (2 * 1282 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1283 (_ : Odd 1283) : ∃ p : ℕ, p ≤ 1283 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1283 - p) ∧ Nat.Prime (2 * 1283 + p - 2) :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (ho : Odd 1284) : ∃ p : ℕ, p ≤ 1284 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1284 - p) ∧ Nat.Prime (2 * 1284 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1285 (_ : Odd 1285) : ∃ p : ℕ, p ≤ 1285 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1285 - p) ∧ Nat.Prime (2 * 1285 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (ho : Odd 1286) : ∃ p : ℕ, p ≤ 1286 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1286 - p) ∧ Nat.Prime (2 * 1286 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1287 (_ : Odd 1287) : ∃ p : ℕ, p ≤ 1287 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1287 - p) ∧ Nat.Prime (2 * 1287 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (ho : Odd 1288) : ∃ p : ℕ, p ≤ 1288 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1288 - p) ∧ Nat.Prime (2 * 1288 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1289 (_ : Odd 1289) : ∃ p : ℕ, p ≤ 1289 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1289 - p) ∧ Nat.Prime (2 * 1289 + p - 2) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (ho : Odd 1290) : ∃ p : ℕ, p ≤ 1290 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1290 - p) ∧ Nat.Prime (2 * 1290 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1291 (_ : Odd 1291) : ∃ p : ℕ, p ≤ 1291 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1291 - p) ∧ Nat.Prime (2 * 1291 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (ho : Odd 1292) : ∃ p : ℕ, p ≤ 1292 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1292 - p) ∧ Nat.Prime (2 * 1292 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1293 (_ : Odd 1293) : ∃ p : ℕ, p ≤ 1293 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1293 - p) ∧ Nat.Prime (2 * 1293 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (ho : Odd 1294) : ∃ p : ℕ, p ≤ 1294 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1294 - p) ∧ Nat.Prime (2 * 1294 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1295 (_ : Odd 1295) : ∃ p : ℕ, p ≤ 1295 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1295 - p) ∧ Nat.Prime (2 * 1295 + p - 2) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (ho : Odd 1296) : ∃ p : ℕ, p ≤ 1296 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1296 - p) ∧ Nat.Prime (2 * 1296 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1297 (_ : Odd 1297) : ∃ p : ℕ, p ≤ 1297 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1297 - p) ∧ Nat.Prime (2 * 1297 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (ho : Odd 1298) : ∃ p : ℕ, p ≤ 1298 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1298 - p) ∧ Nat.Prime (2 * 1298 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1299 (_ : Odd 1299) : ∃ p : ℕ, p ≤ 1299 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1299 - p) ∧ Nat.Prime (2 * 1299 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (ho : Odd 1300) : ∃ p : ℕ, p ≤ 1300 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1300 - p) ∧ Nat.Prime (2 * 1300 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1301 (_ : Odd 1301) : ∃ p : ℕ, p ≤ 1301 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1301 - p) ∧ Nat.Prime (2 * 1301 + p - 2) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (ho : Odd 1302) : ∃ p : ℕ, p ≤ 1302 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1302 - p) ∧ Nat.Prime (2 * 1302 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1303 (_ : Odd 1303) : ∃ p : ℕ, p ≤ 1303 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1303 - p) ∧ Nat.Prime (2 * 1303 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (ho : Odd 1304) : ∃ p : ℕ, p ≤ 1304 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1304 - p) ∧ Nat.Prime (2 * 1304 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1305 (_ : Odd 1305) : ∃ p : ℕ, p ≤ 1305 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1305 - p) ∧ Nat.Prime (2 * 1305 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 (ho : Odd 1306) : ∃ p : ℕ, p ≤ 1306 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1306 - p) ∧ Nat.Prime (2 * 1306 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1307 (_ : Odd 1307) : ∃ p : ℕ, p ≤ 1307 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1307 - p) ∧ Nat.Prime (2 * 1307 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (ho : Odd 1308) : ∃ p : ℕ, p ≤ 1308 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1308 - p) ∧ Nat.Prime (2 * 1308 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1309 (_ : Odd 1309) : ∃ p : ℕ, p ≤ 1309 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1309 - p) ∧ Nat.Prime (2 * 1309 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 (ho : Odd 1310) : ∃ p : ℕ, p ≤ 1310 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1310 - p) ∧ Nat.Prime (2 * 1310 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1311 (_ : Odd 1311) : ∃ p : ℕ, p ≤ 1311 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1311 - p) ∧ Nat.Prime (2 * 1311 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (ho : Odd 1312) : ∃ p : ℕ, p ≤ 1312 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1312 - p) ∧ Nat.Prime (2 * 1312 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1313 (_ : Odd 1313) : ∃ p : ℕ, p ≤ 1313 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1313 - p) ∧ Nat.Prime (2 * 1313 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (ho : Odd 1314) : ∃ p : ℕ, p ≤ 1314 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1314 - p) ∧ Nat.Prime (2 * 1314 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1315 (_ : Odd 1315) : ∃ p : ℕ, p ≤ 1315 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1315 - p) ∧ Nat.Prime (2 * 1315 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (ho : Odd 1316) : ∃ p : ℕ, p ≤ 1316 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1316 - p) ∧ Nat.Prime (2 * 1316 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1317 (_ : Odd 1317) : ∃ p : ℕ, p ≤ 1317 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1317 - p) ∧ Nat.Prime (2 * 1317 + p - 2) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (ho : Odd 1318) : ∃ p : ℕ, p ≤ 1318 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1318 - p) ∧ Nat.Prime (2 * 1318 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1319 (_ : Odd 1319) : ∃ p : ℕ, p ≤ 1319 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1319 - p) ∧ Nat.Prime (2 * 1319 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (ho : Odd 1320) : ∃ p : ℕ, p ≤ 1320 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1320 - p) ∧ Nat.Prime (2 * 1320 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1321 (_ : Odd 1321) : ∃ p : ℕ, p ≤ 1321 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1321 - p) ∧ Nat.Prime (2 * 1321 + p - 2) :=
  ⟨331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (ho : Odd 1322) : ∃ p : ℕ, p ≤ 1322 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1322 - p) ∧ Nat.Prime (2 * 1322 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1323 (_ : Odd 1323) : ∃ p : ℕ, p ≤ 1323 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1323 - p) ∧ Nat.Prime (2 * 1323 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 (ho : Odd 1324) : ∃ p : ℕ, p ≤ 1324 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1324 - p) ∧ Nat.Prime (2 * 1324 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1325 (_ : Odd 1325) : ∃ p : ℕ, p ≤ 1325 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1325 - p) ∧ Nat.Prime (2 * 1325 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (ho : Odd 1326) : ∃ p : ℕ, p ≤ 1326 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1326 - p) ∧ Nat.Prime (2 * 1326 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1327 (_ : Odd 1327) : ∃ p : ℕ, p ≤ 1327 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1327 - p) ∧ Nat.Prime (2 * 1327 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (ho : Odd 1328) : ∃ p : ℕ, p ≤ 1328 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1328 - p) ∧ Nat.Prime (2 * 1328 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1329 (_ : Odd 1329) : ∃ p : ℕ, p ≤ 1329 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1329 - p) ∧ Nat.Prime (2 * 1329 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (ho : Odd 1330) : ∃ p : ℕ, p ≤ 1330 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1330 - p) ∧ Nat.Prime (2 * 1330 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1331 (_ : Odd 1331) : ∃ p : ℕ, p ≤ 1331 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1331 - p) ∧ Nat.Prime (2 * 1331 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (ho : Odd 1332) : ∃ p : ℕ, p ≤ 1332 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1332 - p) ∧ Nat.Prime (2 * 1332 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1333 (_ : Odd 1333) : ∃ p : ℕ, p ≤ 1333 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1333 - p) ∧ Nat.Prime (2 * 1333 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (ho : Odd 1334) : ∃ p : ℕ, p ≤ 1334 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1334 - p) ∧ Nat.Prime (2 * 1334 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1335 (_ : Odd 1335) : ∃ p : ℕ, p ≤ 1335 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1335 - p) ∧ Nat.Prime (2 * 1335 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 (ho : Odd 1336) : ∃ p : ℕ, p ≤ 1336 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1336 - p) ∧ Nat.Prime (2 * 1336 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1337 (_ : Odd 1337) : ∃ p : ℕ, p ≤ 1337 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1337 - p) ∧ Nat.Prime (2 * 1337 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (ho : Odd 1338) : ∃ p : ℕ, p ≤ 1338 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1338 - p) ∧ Nat.Prime (2 * 1338 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1339 (_ : Odd 1339) : ∃ p : ℕ, p ≤ 1339 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1339 - p) ∧ Nat.Prime (2 * 1339 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (ho : Odd 1340) : ∃ p : ℕ, p ≤ 1340 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1340 - p) ∧ Nat.Prime (2 * 1340 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1341 (_ : Odd 1341) : ∃ p : ℕ, p ≤ 1341 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1341 - p) ∧ Nat.Prime (2 * 1341 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (ho : Odd 1342) : ∃ p : ℕ, p ≤ 1342 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1342 - p) ∧ Nat.Prime (2 * 1342 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1343 (_ : Odd 1343) : ∃ p : ℕ, p ≤ 1343 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1343 - p) ∧ Nat.Prime (2 * 1343 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (ho : Odd 1344) : ∃ p : ℕ, p ≤ 1344 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1344 - p) ∧ Nat.Prime (2 * 1344 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1345 (_ : Odd 1345) : ∃ p : ℕ, p ≤ 1345 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1345 - p) ∧ Nat.Prime (2 * 1345 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (ho : Odd 1346) : ∃ p : ℕ, p ≤ 1346 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1346 - p) ∧ Nat.Prime (2 * 1346 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1347 (_ : Odd 1347) : ∃ p : ℕ, p ≤ 1347 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1347 - p) ∧ Nat.Prime (2 * 1347 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (ho : Odd 1348) : ∃ p : ℕ, p ≤ 1348 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1348 - p) ∧ Nat.Prime (2 * 1348 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1349 (_ : Odd 1349) : ∃ p : ℕ, p ≤ 1349 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1349 - p) ∧ Nat.Prime (2 * 1349 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 (ho : Odd 1350) : ∃ p : ℕ, p ≤ 1350 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1350 - p) ∧ Nat.Prime (2 * 1350 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1351 (_ : Odd 1351) : ∃ p : ℕ, p ≤ 1351 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1351 - p) ∧ Nat.Prime (2 * 1351 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (ho : Odd 1352) : ∃ p : ℕ, p ≤ 1352 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1352 - p) ∧ Nat.Prime (2 * 1352 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1353 (_ : Odd 1353) : ∃ p : ℕ, p ≤ 1353 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1353 - p) ∧ Nat.Prime (2 * 1353 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (ho : Odd 1354) : ∃ p : ℕ, p ≤ 1354 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1354 - p) ∧ Nat.Prime (2 * 1354 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1355 (_ : Odd 1355) : ∃ p : ℕ, p ≤ 1355 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1355 - p) ∧ Nat.Prime (2 * 1355 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (ho : Odd 1356) : ∃ p : ℕ, p ≤ 1356 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1356 - p) ∧ Nat.Prime (2 * 1356 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1357 (_ : Odd 1357) : ∃ p : ℕ, p ≤ 1357 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1357 - p) ∧ Nat.Prime (2 * 1357 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (ho : Odd 1358) : ∃ p : ℕ, p ≤ 1358 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1358 - p) ∧ Nat.Prime (2 * 1358 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1359 (_ : Odd 1359) : ∃ p : ℕ, p ≤ 1359 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1359 - p) ∧ Nat.Prime (2 * 1359 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (ho : Odd 1360) : ∃ p : ℕ, p ≤ 1360 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1360 - p) ∧ Nat.Prime (2 * 1360 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1361 (_ : Odd 1361) : ∃ p : ℕ, p ≤ 1361 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1361 - p) ∧ Nat.Prime (2 * 1361 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (ho : Odd 1362) : ∃ p : ℕ, p ≤ 1362 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1362 - p) ∧ Nat.Prime (2 * 1362 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1363 (_ : Odd 1363) : ∃ p : ℕ, p ≤ 1363 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1363 - p) ∧ Nat.Prime (2 * 1363 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (ho : Odd 1364) : ∃ p : ℕ, p ≤ 1364 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1364 - p) ∧ Nat.Prime (2 * 1364 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1365 (_ : Odd 1365) : ∃ p : ℕ, p ≤ 1365 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1365 - p) ∧ Nat.Prime (2 * 1365 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (ho : Odd 1366) : ∃ p : ℕ, p ≤ 1366 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1366 - p) ∧ Nat.Prime (2 * 1366 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1367 (_ : Odd 1367) : ∃ p : ℕ, p ≤ 1367 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1367 - p) ∧ Nat.Prime (2 * 1367 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (ho : Odd 1368) : ∃ p : ℕ, p ≤ 1368 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1368 - p) ∧ Nat.Prime (2 * 1368 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1369 (_ : Odd 1369) : ∃ p : ℕ, p ≤ 1369 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1369 - p) ∧ Nat.Prime (2 * 1369 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (ho : Odd 1370) : ∃ p : ℕ, p ≤ 1370 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1370 - p) ∧ Nat.Prime (2 * 1370 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1371 (_ : Odd 1371) : ∃ p : ℕ, p ≤ 1371 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1371 - p) ∧ Nat.Prime (2 * 1371 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (ho : Odd 1372) : ∃ p : ℕ, p ≤ 1372 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1372 - p) ∧ Nat.Prime (2 * 1372 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1373 (_ : Odd 1373) : ∃ p : ℕ, p ≤ 1373 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1373 - p) ∧ Nat.Prime (2 * 1373 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (ho : Odd 1374) : ∃ p : ℕ, p ≤ 1374 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1374 - p) ∧ Nat.Prime (2 * 1374 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1375 (_ : Odd 1375) : ∃ p : ℕ, p ≤ 1375 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1375 - p) ∧ Nat.Prime (2 * 1375 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (ho : Odd 1376) : ∃ p : ℕ, p ≤ 1376 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1376 - p) ∧ Nat.Prime (2 * 1376 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1377 (_ : Odd 1377) : ∃ p : ℕ, p ≤ 1377 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1377 - p) ∧ Nat.Prime (2 * 1377 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (ho : Odd 1378) : ∃ p : ℕ, p ≤ 1378 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1378 - p) ∧ Nat.Prime (2 * 1378 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1379 (_ : Odd 1379) : ∃ p : ℕ, p ≤ 1379 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1379 - p) ∧ Nat.Prime (2 * 1379 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (ho : Odd 1380) : ∃ p : ℕ, p ≤ 1380 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1380 - p) ∧ Nat.Prime (2 * 1380 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1381 (_ : Odd 1381) : ∃ p : ℕ, p ≤ 1381 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1381 - p) ∧ Nat.Prime (2 * 1381 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (ho : Odd 1382) : ∃ p : ℕ, p ≤ 1382 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1382 - p) ∧ Nat.Prime (2 * 1382 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1383 (_ : Odd 1383) : ∃ p : ℕ, p ≤ 1383 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1383 - p) ∧ Nat.Prime (2 * 1383 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (ho : Odd 1384) : ∃ p : ℕ, p ≤ 1384 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1384 - p) ∧ Nat.Prime (2 * 1384 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1385 (_ : Odd 1385) : ∃ p : ℕ, p ≤ 1385 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1385 - p) ∧ Nat.Prime (2 * 1385 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (ho : Odd 1386) : ∃ p : ℕ, p ≤ 1386 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1386 - p) ∧ Nat.Prime (2 * 1386 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1387 (_ : Odd 1387) : ∃ p : ℕ, p ≤ 1387 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1387 - p) ∧ Nat.Prime (2 * 1387 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (ho : Odd 1388) : ∃ p : ℕ, p ≤ 1388 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1388 - p) ∧ Nat.Prime (2 * 1388 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1389 (_ : Odd 1389) : ∃ p : ℕ, p ≤ 1389 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1389 - p) ∧ Nat.Prime (2 * 1389 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (ho : Odd 1390) : ∃ p : ℕ, p ≤ 1390 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1390 - p) ∧ Nat.Prime (2 * 1390 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1391 (_ : Odd 1391) : ∃ p : ℕ, p ≤ 1391 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1391 - p) ∧ Nat.Prime (2 * 1391 + p - 2) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (ho : Odd 1392) : ∃ p : ℕ, p ≤ 1392 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1392 - p) ∧ Nat.Prime (2 * 1392 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1393 (_ : Odd 1393) : ∃ p : ℕ, p ≤ 1393 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1393 - p) ∧ Nat.Prime (2 * 1393 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (ho : Odd 1394) : ∃ p : ℕ, p ≤ 1394 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1394 - p) ∧ Nat.Prime (2 * 1394 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1395 (_ : Odd 1395) : ∃ p : ℕ, p ≤ 1395 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1395 - p) ∧ Nat.Prime (2 * 1395 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (ho : Odd 1396) : ∃ p : ℕ, p ≤ 1396 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1396 - p) ∧ Nat.Prime (2 * 1396 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1397 (_ : Odd 1397) : ∃ p : ℕ, p ≤ 1397 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1397 - p) ∧ Nat.Prime (2 * 1397 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (ho : Odd 1398) : ∃ p : ℕ, p ≤ 1398 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1398 - p) ∧ Nat.Prime (2 * 1398 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1399 (_ : Odd 1399) : ∃ p : ℕ, p ≤ 1399 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1399 - p) ∧ Nat.Prime (2 * 1399 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (ho : Odd 1400) : ∃ p : ℕ, p ≤ 1400 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1400 - p) ∧ Nat.Prime (2 * 1400 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1401 (_ : Odd 1401) : ∃ p : ℕ, p ≤ 1401 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1401 - p) ∧ Nat.Prime (2 * 1401 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (ho : Odd 1402) : ∃ p : ℕ, p ≤ 1402 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1402 - p) ∧ Nat.Prime (2 * 1402 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1403 (_ : Odd 1403) : ∃ p : ℕ, p ≤ 1403 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1403 - p) ∧ Nat.Prime (2 * 1403 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (ho : Odd 1404) : ∃ p : ℕ, p ≤ 1404 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1404 - p) ∧ Nat.Prime (2 * 1404 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1405 (_ : Odd 1405) : ∃ p : ℕ, p ≤ 1405 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1405 - p) ∧ Nat.Prime (2 * 1405 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 (ho : Odd 1406) : ∃ p : ℕ, p ≤ 1406 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1406 - p) ∧ Nat.Prime (2 * 1406 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1407 (_ : Odd 1407) : ∃ p : ℕ, p ≤ 1407 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1407 - p) ∧ Nat.Prime (2 * 1407 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (ho : Odd 1408) : ∃ p : ℕ, p ≤ 1408 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1408 - p) ∧ Nat.Prime (2 * 1408 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1409 (_ : Odd 1409) : ∃ p : ℕ, p ≤ 1409 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1409 - p) ∧ Nat.Prime (2 * 1409 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (ho : Odd 1410) : ∃ p : ℕ, p ≤ 1410 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1410 - p) ∧ Nat.Prime (2 * 1410 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1411 (_ : Odd 1411) : ∃ p : ℕ, p ≤ 1411 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1411 - p) ∧ Nat.Prime (2 * 1411 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (ho : Odd 1412) : ∃ p : ℕ, p ≤ 1412 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1412 - p) ∧ Nat.Prime (2 * 1412 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1413 (_ : Odd 1413) : ∃ p : ℕ, p ≤ 1413 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1413 - p) ∧ Nat.Prime (2 * 1413 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (ho : Odd 1414) : ∃ p : ℕ, p ≤ 1414 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1414 - p) ∧ Nat.Prime (2 * 1414 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1415 (_ : Odd 1415) : ∃ p : ℕ, p ≤ 1415 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1415 - p) ∧ Nat.Prime (2 * 1415 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (ho : Odd 1416) : ∃ p : ℕ, p ≤ 1416 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1416 - p) ∧ Nat.Prime (2 * 1416 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1417 (_ : Odd 1417) : ∃ p : ℕ, p ≤ 1417 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1417 - p) ∧ Nat.Prime (2 * 1417 + p - 2) :=
  ⟨277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 (ho : Odd 1418) : ∃ p : ℕ, p ≤ 1418 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1418 - p) ∧ Nat.Prime (2 * 1418 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1419 (_ : Odd 1419) : ∃ p : ℕ, p ≤ 1419 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1419 - p) ∧ Nat.Prime (2 * 1419 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 (ho : Odd 1420) : ∃ p : ℕ, p ≤ 1420 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1420 - p) ∧ Nat.Prime (2 * 1420 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1421 (_ : Odd 1421) : ∃ p : ℕ, p ≤ 1421 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1421 - p) ∧ Nat.Prime (2 * 1421 + p - 2) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (ho : Odd 1422) : ∃ p : ℕ, p ≤ 1422 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1422 - p) ∧ Nat.Prime (2 * 1422 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1423 (_ : Odd 1423) : ∃ p : ℕ, p ≤ 1423 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1423 - p) ∧ Nat.Prime (2 * 1423 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (ho : Odd 1424) : ∃ p : ℕ, p ≤ 1424 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1424 - p) ∧ Nat.Prime (2 * 1424 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1425 (_ : Odd 1425) : ∃ p : ℕ, p ≤ 1425 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1425 - p) ∧ Nat.Prime (2 * 1425 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (ho : Odd 1426) : ∃ p : ℕ, p ≤ 1426 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1426 - p) ∧ Nat.Prime (2 * 1426 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1427 (_ : Odd 1427) : ∃ p : ℕ, p ≤ 1427 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1427 - p) ∧ Nat.Prime (2 * 1427 + p - 2) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (ho : Odd 1428) : ∃ p : ℕ, p ≤ 1428 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1428 - p) ∧ Nat.Prime (2 * 1428 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1429 (_ : Odd 1429) : ∃ p : ℕ, p ≤ 1429 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1429 - p) ∧ Nat.Prime (2 * 1429 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 (ho : Odd 1430) : ∃ p : ℕ, p ≤ 1430 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1430 - p) ∧ Nat.Prime (2 * 1430 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1431 (_ : Odd 1431) : ∃ p : ℕ, p ≤ 1431 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1431 - p) ∧ Nat.Prime (2 * 1431 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (ho : Odd 1432) : ∃ p : ℕ, p ≤ 1432 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1432 - p) ∧ Nat.Prime (2 * 1432 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1433 (_ : Odd 1433) : ∃ p : ℕ, p ≤ 1433 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1433 - p) ∧ Nat.Prime (2 * 1433 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (ho : Odd 1434) : ∃ p : ℕ, p ≤ 1434 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1434 - p) ∧ Nat.Prime (2 * 1434 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1435 (_ : Odd 1435) : ∃ p : ℕ, p ≤ 1435 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1435 - p) ∧ Nat.Prime (2 * 1435 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 (ho : Odd 1436) : ∃ p : ℕ, p ≤ 1436 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1436 - p) ∧ Nat.Prime (2 * 1436 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1437 (_ : Odd 1437) : ∃ p : ℕ, p ≤ 1437 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1437 - p) ∧ Nat.Prime (2 * 1437 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (ho : Odd 1438) : ∃ p : ℕ, p ≤ 1438 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1438 - p) ∧ Nat.Prime (2 * 1438 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1439 (_ : Odd 1439) : ∃ p : ℕ, p ≤ 1439 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1439 - p) ∧ Nat.Prime (2 * 1439 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (ho : Odd 1440) : ∃ p : ℕ, p ≤ 1440 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1440 - p) ∧ Nat.Prime (2 * 1440 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1441 (_ : Odd 1441) : ∃ p : ℕ, p ≤ 1441 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1441 - p) ∧ Nat.Prime (2 * 1441 + p - 2) :=
  ⟨199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (ho : Odd 1442) : ∃ p : ℕ, p ≤ 1442 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1442 - p) ∧ Nat.Prime (2 * 1442 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1443 (_ : Odd 1443) : ∃ p : ℕ, p ≤ 1443 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1443 - p) ∧ Nat.Prime (2 * 1443 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (ho : Odd 1444) : ∃ p : ℕ, p ≤ 1444 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1444 - p) ∧ Nat.Prime (2 * 1444 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1445 (_ : Odd 1445) : ∃ p : ℕ, p ≤ 1445 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1445 - p) ∧ Nat.Prime (2 * 1445 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 (ho : Odd 1446) : ∃ p : ℕ, p ≤ 1446 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1446 - p) ∧ Nat.Prime (2 * 1446 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1447 (_ : Odd 1447) : ∃ p : ℕ, p ≤ 1447 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1447 - p) ∧ Nat.Prime (2 * 1447 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (ho : Odd 1448) : ∃ p : ℕ, p ≤ 1448 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1448 - p) ∧ Nat.Prime (2 * 1448 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1449 (_ : Odd 1449) : ∃ p : ℕ, p ≤ 1449 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1449 - p) ∧ Nat.Prime (2 * 1449 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 (ho : Odd 1450) : ∃ p : ℕ, p ≤ 1450 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1450 - p) ∧ Nat.Prime (2 * 1450 + p - 2) :=
  absurd ho (by decide)
private theorem exists_block_1151_1170 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1170) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1151 ho
  · exact exists_1152 ho
  · exact exists_1153 ho
  · exact exists_1154 ho
  · exact exists_1155 ho
  · exact exists_1156 ho
  · exact exists_1157 ho
  · exact exists_1158 ho
  · exact exists_1159 ho
  · exact exists_1160 ho
  · exact exists_1161 ho
  · exact exists_1162 ho
  · exact exists_1163 ho
  · exact exists_1164 ho
  · exact exists_1165 ho
  · exact exists_1166 ho
  · exact exists_1167 ho
  · exact exists_1168 ho
  · exact exists_1169 ho
  · exact exists_1170 ho
private theorem exists_block_1171_1190 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1190) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1171 ho
  · exact exists_1172 ho
  · exact exists_1173 ho
  · exact exists_1174 ho
  · exact exists_1175 ho
  · exact exists_1176 ho
  · exact exists_1177 ho
  · exact exists_1178 ho
  · exact exists_1179 ho
  · exact exists_1180 ho
  · exact exists_1181 ho
  · exact exists_1182 ho
  · exact exists_1183 ho
  · exact exists_1184 ho
  · exact exists_1185 ho
  · exact exists_1186 ho
  · exact exists_1187 ho
  · exact exists_1188 ho
  · exact exists_1189 ho
  · exact exists_1190 ho
private theorem exists_block_1191_1210 (n : ℕ) (hlo : 1191 ≤ n) (hhi : n ≤ 1210) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1191 ho
  · exact exists_1192 ho
  · exact exists_1193 ho
  · exact exists_1194 ho
  · exact exists_1195 ho
  · exact exists_1196 ho
  · exact exists_1197 ho
  · exact exists_1198 ho
  · exact exists_1199 ho
  · exact exists_1200 ho
  · exact exists_1201 ho
  · exact exists_1202 ho
  · exact exists_1203 ho
  · exact exists_1204 ho
  · exact exists_1205 ho
  · exact exists_1206 ho
  · exact exists_1207 ho
  · exact exists_1208 ho
  · exact exists_1209 ho
  · exact exists_1210 ho
private theorem exists_block_1211_1230 (n : ℕ) (hlo : 1211 ≤ n) (hhi : n ≤ 1230) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1211 ho
  · exact exists_1212 ho
  · exact exists_1213 ho
  · exact exists_1214 ho
  · exact exists_1215 ho
  · exact exists_1216 ho
  · exact exists_1217 ho
  · exact exists_1218 ho
  · exact exists_1219 ho
  · exact exists_1220 ho
  · exact exists_1221 ho
  · exact exists_1222 ho
  · exact exists_1223 ho
  · exact exists_1224 ho
  · exact exists_1225 ho
  · exact exists_1226 ho
  · exact exists_1227 ho
  · exact exists_1228 ho
  · exact exists_1229 ho
  · exact exists_1230 ho
private theorem exists_block_1231_1250 (n : ℕ) (hlo : 1231 ≤ n) (hhi : n ≤ 1250) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1231 ho
  · exact exists_1232 ho
  · exact exists_1233 ho
  · exact exists_1234 ho
  · exact exists_1235 ho
  · exact exists_1236 ho
  · exact exists_1237 ho
  · exact exists_1238 ho
  · exact exists_1239 ho
  · exact exists_1240 ho
  · exact exists_1241 ho
  · exact exists_1242 ho
  · exact exists_1243 ho
  · exact exists_1244 ho
  · exact exists_1245 ho
  · exact exists_1246 ho
  · exact exists_1247 ho
  · exact exists_1248 ho
  · exact exists_1249 ho
  · exact exists_1250 ho
private theorem exists_block_1251_1270 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1270) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1251 ho
  · exact exists_1252 ho
  · exact exists_1253 ho
  · exact exists_1254 ho
  · exact exists_1255 ho
  · exact exists_1256 ho
  · exact exists_1257 ho
  · exact exists_1258 ho
  · exact exists_1259 ho
  · exact exists_1260 ho
  · exact exists_1261 ho
  · exact exists_1262 ho
  · exact exists_1263 ho
  · exact exists_1264 ho
  · exact exists_1265 ho
  · exact exists_1266 ho
  · exact exists_1267 ho
  · exact exists_1268 ho
  · exact exists_1269 ho
  · exact exists_1270 ho
private theorem exists_block_1271_1290 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1290) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1271 ho
  · exact exists_1272 ho
  · exact exists_1273 ho
  · exact exists_1274 ho
  · exact exists_1275 ho
  · exact exists_1276 ho
  · exact exists_1277 ho
  · exact exists_1278 ho
  · exact exists_1279 ho
  · exact exists_1280 ho
  · exact exists_1281 ho
  · exact exists_1282 ho
  · exact exists_1283 ho
  · exact exists_1284 ho
  · exact exists_1285 ho
  · exact exists_1286 ho
  · exact exists_1287 ho
  · exact exists_1288 ho
  · exact exists_1289 ho
  · exact exists_1290 ho
private theorem exists_block_1291_1310 (n : ℕ) (hlo : 1291 ≤ n) (hhi : n ≤ 1310) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1291 ho
  · exact exists_1292 ho
  · exact exists_1293 ho
  · exact exists_1294 ho
  · exact exists_1295 ho
  · exact exists_1296 ho
  · exact exists_1297 ho
  · exact exists_1298 ho
  · exact exists_1299 ho
  · exact exists_1300 ho
  · exact exists_1301 ho
  · exact exists_1302 ho
  · exact exists_1303 ho
  · exact exists_1304 ho
  · exact exists_1305 ho
  · exact exists_1306 ho
  · exact exists_1307 ho
  · exact exists_1308 ho
  · exact exists_1309 ho
  · exact exists_1310 ho
private theorem exists_block_1311_1330 (n : ℕ) (hlo : 1311 ≤ n) (hhi : n ≤ 1330) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1311 ho
  · exact exists_1312 ho
  · exact exists_1313 ho
  · exact exists_1314 ho
  · exact exists_1315 ho
  · exact exists_1316 ho
  · exact exists_1317 ho
  · exact exists_1318 ho
  · exact exists_1319 ho
  · exact exists_1320 ho
  · exact exists_1321 ho
  · exact exists_1322 ho
  · exact exists_1323 ho
  · exact exists_1324 ho
  · exact exists_1325 ho
  · exact exists_1326 ho
  · exact exists_1327 ho
  · exact exists_1328 ho
  · exact exists_1329 ho
  · exact exists_1330 ho
private theorem exists_block_1331_1350 (n : ℕ) (hlo : 1331 ≤ n) (hhi : n ≤ 1350) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1331 ho
  · exact exists_1332 ho
  · exact exists_1333 ho
  · exact exists_1334 ho
  · exact exists_1335 ho
  · exact exists_1336 ho
  · exact exists_1337 ho
  · exact exists_1338 ho
  · exact exists_1339 ho
  · exact exists_1340 ho
  · exact exists_1341 ho
  · exact exists_1342 ho
  · exact exists_1343 ho
  · exact exists_1344 ho
  · exact exists_1345 ho
  · exact exists_1346 ho
  · exact exists_1347 ho
  · exact exists_1348 ho
  · exact exists_1349 ho
  · exact exists_1350 ho
private theorem exists_block_1351_1370 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1370) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1351 ho
  · exact exists_1352 ho
  · exact exists_1353 ho
  · exact exists_1354 ho
  · exact exists_1355 ho
  · exact exists_1356 ho
  · exact exists_1357 ho
  · exact exists_1358 ho
  · exact exists_1359 ho
  · exact exists_1360 ho
  · exact exists_1361 ho
  · exact exists_1362 ho
  · exact exists_1363 ho
  · exact exists_1364 ho
  · exact exists_1365 ho
  · exact exists_1366 ho
  · exact exists_1367 ho
  · exact exists_1368 ho
  · exact exists_1369 ho
  · exact exists_1370 ho
private theorem exists_block_1371_1390 (n : ℕ) (hlo : 1371 ≤ n) (hhi : n ≤ 1390) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1371 ho
  · exact exists_1372 ho
  · exact exists_1373 ho
  · exact exists_1374 ho
  · exact exists_1375 ho
  · exact exists_1376 ho
  · exact exists_1377 ho
  · exact exists_1378 ho
  · exact exists_1379 ho
  · exact exists_1380 ho
  · exact exists_1381 ho
  · exact exists_1382 ho
  · exact exists_1383 ho
  · exact exists_1384 ho
  · exact exists_1385 ho
  · exact exists_1386 ho
  · exact exists_1387 ho
  · exact exists_1388 ho
  · exact exists_1389 ho
  · exact exists_1390 ho
private theorem exists_block_1391_1410 (n : ℕ) (hlo : 1391 ≤ n) (hhi : n ≤ 1410) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1391 ho
  · exact exists_1392 ho
  · exact exists_1393 ho
  · exact exists_1394 ho
  · exact exists_1395 ho
  · exact exists_1396 ho
  · exact exists_1397 ho
  · exact exists_1398 ho
  · exact exists_1399 ho
  · exact exists_1400 ho
  · exact exists_1401 ho
  · exact exists_1402 ho
  · exact exists_1403 ho
  · exact exists_1404 ho
  · exact exists_1405 ho
  · exact exists_1406 ho
  · exact exists_1407 ho
  · exact exists_1408 ho
  · exact exists_1409 ho
  · exact exists_1410 ho
private theorem exists_block_1411_1430 (n : ℕ) (hlo : 1411 ≤ n) (hhi : n ≤ 1430) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1411 ho
  · exact exists_1412 ho
  · exact exists_1413 ho
  · exact exists_1414 ho
  · exact exists_1415 ho
  · exact exists_1416 ho
  · exact exists_1417 ho
  · exact exists_1418 ho
  · exact exists_1419 ho
  · exact exists_1420 ho
  · exact exists_1421 ho
  · exact exists_1422 ho
  · exact exists_1423 ho
  · exact exists_1424 ho
  · exact exists_1425 ho
  · exact exists_1426 ho
  · exact exists_1427 ho
  · exact exists_1428 ho
  · exact exists_1429 ho
  · exact exists_1430 ho
private theorem exists_block_1431_1450 (n : ℕ) (hlo : 1431 ≤ n) (hhi : n ≤ 1450) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1431 ho
  · exact exists_1432 ho
  · exact exists_1433 ho
  · exact exists_1434 ho
  · exact exists_1435 ho
  · exact exists_1436 ho
  · exact exists_1437 ho
  · exact exists_1438 ho
  · exact exists_1439 ho
  · exact exists_1440 ho
  · exact exists_1441 ho
  · exact exists_1442 ho
  · exact exists_1443 ho
  · exact exists_1444 ho
  · exact exists_1445 ho
  · exact exists_1446 ho
  · exact exists_1447 ho
  · exact exists_1448 ho
  · exact exists_1449 ho
  · exact exists_1450 ho

private theorem exists_of_range (n : ℕ) (hn : 1150 < n) (hN : n ≤ 1450) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  rcases Nat.lt_or_ge n 1171 with h1171 | h1171
  · exact exists_block_1151_1170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1171) ho
  rcases Nat.lt_or_ge n 1191 with h1191 | h1191
  · exact exists_block_1171_1190 n h1171 (Nat.lt_succ_iff.mp h1191) ho
  rcases Nat.lt_or_ge n 1211 with h1211 | h1211
  · exact exists_block_1191_1210 n h1191 (Nat.lt_succ_iff.mp h1211) ho
  rcases Nat.lt_or_ge n 1231 with h1231 | h1231
  · exact exists_block_1211_1230 n h1211 (Nat.lt_succ_iff.mp h1231) ho
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact exists_block_1231_1250 n h1231 (Nat.lt_succ_iff.mp h1251) ho
  rcases Nat.lt_or_ge n 1271 with h1271 | h1271
  · exact exists_block_1251_1270 n h1251 (Nat.lt_succ_iff.mp h1271) ho
  rcases Nat.lt_or_ge n 1291 with h1291 | h1291
  · exact exists_block_1271_1290 n h1271 (Nat.lt_succ_iff.mp h1291) ho
  rcases Nat.lt_or_ge n 1311 with h1311 | h1311
  · exact exists_block_1291_1310 n h1291 (Nat.lt_succ_iff.mp h1311) ho
  rcases Nat.lt_or_ge n 1331 with h1331 | h1331
  · exact exists_block_1311_1330 n h1311 (Nat.lt_succ_iff.mp h1331) ho
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact exists_block_1331_1350 n h1331 (Nat.lt_succ_iff.mp h1351) ho
  rcases Nat.lt_or_ge n 1371 with h1371 | h1371
  · exact exists_block_1351_1370 n h1351 (Nat.lt_succ_iff.mp h1371) ho
  rcases Nat.lt_or_ge n 1391 with h1391 | h1391
  · exact exists_block_1371_1390 n h1371 (Nat.lt_succ_iff.mp h1391) ho
  rcases Nat.lt_or_ge n 1411 with h1411 | h1411
  · exact exists_block_1391_1410 n h1391 (Nat.lt_succ_iff.mp h1411) ho
  rcases Nat.lt_or_ge n 1431 with h1431 | h1431
  · exact exists_block_1411_1430 n h1411 (Nat.lt_succ_iff.mp h1431) ho
  exact exists_block_1431_1450 n h1431 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1450 → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

def H2 : Prop :=
  ∀ n : ℕ, 1450 < n → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn h150 ho
  rcases Nat.lt_or_ge 1450 n with h | h
  · exact h2 n h h150 ho
  · exact h1 n hn h ho

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1
