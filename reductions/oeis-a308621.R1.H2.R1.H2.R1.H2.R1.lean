import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1171 ≤ n ≤ 1320 satisfies oeis-a308621.
  The leftover is every n > 1320.
-/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1171 : ∃ a b c d : ℕ, 1171 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 45, 4, 0, by norm_num⟩
private theorem exists_1172 : ∃ a b c d : ℕ, 1172 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 45, 0, 0, by norm_num⟩
private theorem exists_1173 : ∃ a b c d : ℕ, 1173 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 46, 0, 0, by norm_num⟩
private theorem exists_1174 : ∃ a b c d : ℕ, 1174 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 47, 0, 0, by norm_num⟩
private theorem exists_1175 : ∃ a b c d : ℕ, 1175 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 47, 1, 0, by norm_num⟩
private theorem exists_1176 : ∃ a b c d : ℕ, 1176 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 46, 2, 0, by norm_num⟩
private theorem exists_1177 : ∃ a b c d : ℕ, 1177 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 48, 0, 0, by norm_num⟩
private theorem exists_1178 : ∃ a b c d : ℕ, 1178 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 48, 0, 0, by norm_num⟩
private theorem exists_1179 : ∃ a b c d : ℕ, 1179 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 48, 1, 0, by norm_num⟩
private theorem exists_1180 : ∃ a b c d : ℕ, 1180 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 48, 0, 0, by norm_num⟩
private theorem exists_1181 : ∃ a b c d : ℕ, 1181 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 44, 0, 0, by norm_num⟩
private theorem exists_1182 : ∃ a b c d : ℕ, 1182 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 44, 1, 0, by norm_num⟩
private theorem exists_1183 : ∃ a b c d : ℕ, 1183 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 48, 0, 0, by norm_num⟩
private theorem exists_1184 : ∃ a b c d : ℕ, 1184 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 47, 0, 0, by norm_num⟩
private theorem exists_1185 : ∃ a b c d : ℕ, 1185 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 47, 1, 0, by norm_num⟩
private theorem exists_1186 : ∃ a b c d : ℕ, 1186 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 48, 2, 0, by norm_num⟩
private theorem exists_1187 : ∃ a b c d : ℕ, 1187 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 48, 0, 0, by norm_num⟩
private theorem exists_1188 : ∃ a b c d : ℕ, 1188 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 48, 1, 0, by norm_num⟩
private theorem exists_1189 : ∃ a b c d : ℕ, 1189 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 45, 0, 0, by norm_num⟩
private theorem exists_1190 : ∃ a b c d : ℕ, 1190 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 45, 1, 0, by norm_num⟩
private theorem exists_1191 : ∃ a b c d : ℕ, 1191 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 34, 0, 0, by norm_num⟩
private theorem exists_1192 : ∃ a b c d : ℕ, 1192 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 48, 0, 0, by norm_num⟩
private theorem exists_1193 : ∃ a b c d : ℕ, 1193 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 48, 1, 0, by norm_num⟩
private theorem exists_1194 : ∃ a b c d : ℕ, 1194 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 34, 2, 0, by norm_num⟩
private theorem exists_1195 : ∃ a b c d : ℕ, 1195 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 47, 0, 0, by norm_num⟩
private theorem exists_1196 : ∃ a b c d : ℕ, 1196 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 47, 1, 0, by norm_num⟩
private theorem exists_1197 : ∃ a b c d : ℕ, 1197 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 35, 9, 0, by norm_num⟩
private theorem exists_1198 : ∃ a b c d : ℕ, 1198 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 48, 0, 0, by norm_num⟩
private theorem exists_1199 : ∃ a b c d : ℕ, 1199 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 40, 0, 0, by norm_num⟩
private theorem exists_1200 : ∃ a b c d : ℕ, 1200 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 43, 0, 0, by norm_num⟩
private theorem exists_1201 : ∃ a b c d : ℕ, 1201 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 44, 0, 0, by norm_num⟩
private theorem exists_1202 : ∃ a b c d : ℕ, 1202 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 46, 0, 0, by norm_num⟩
private theorem exists_1203 : ∃ a b c d : ℕ, 1203 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 46, 1, 0, by norm_num⟩
private theorem exists_1204 : ∃ a b c d : ℕ, 1204 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 42, 0, 0, by norm_num⟩
private theorem exists_1205 : ∃ a b c d : ℕ, 1205 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 48, 0, 0, by norm_num⟩
private theorem exists_1206 : ∃ a b c d : ℕ, 1206 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 48, 1, 0, by norm_num⟩
private theorem exists_1207 : ∃ a b c d : ℕ, 1207 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 47, 0, 0, by norm_num⟩
private theorem exists_1208 : ∃ a b c d : ℕ, 1208 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 47, 1, 0, by norm_num⟩
private theorem exists_1209 : ∃ a b c d : ℕ, 1209 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 46, 3, 0, by norm_num⟩
private theorem exists_1210 : ∃ a b c d : ℕ, 1210 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 47, 2, 0, by norm_num⟩
private theorem exists_1211 : ∃ a b c d : ℕ, 1211 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 42, 3, 0, by norm_num⟩
private theorem exists_1212 : ∃ a b c d : ℕ, 1212 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 48, 3, 0, by norm_num⟩
private theorem exists_1213 : ∃ a b c d : ℕ, 1213 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 48, 0, 0, by norm_num⟩
private theorem exists_1214 : ∃ a b c d : ℕ, 1214 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 48, 1, 0, by norm_num⟩
private theorem exists_1215 : ∃ a b c d : ℕ, 1215 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 43, 4, 0, by norm_num⟩
private theorem exists_1216 : ∃ a b c d : ℕ, 1216 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 39, 0, 0, by norm_num⟩
private theorem exists_1217 : ∃ a b c d : ℕ, 1217 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 39, 1, 0, by norm_num⟩
private theorem exists_1218 : ∃ a b c d : ℕ, 1218 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 46, 0, 0, by norm_num⟩
private theorem exists_1219 : ∃ a b c d : ℕ, 1219 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 46, 1, 0, by norm_num⟩
private theorem exists_1220 : ∃ a b c d : ℕ, 1220 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 47, 0, 0, by norm_num⟩
private theorem exists_1221 : ∃ a b c d : ℕ, 1221 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 47, 1, 0, by norm_num⟩
private theorem exists_1222 : ∃ a b c d : ℕ, 1222 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 48, 0, 0, by norm_num⟩
private theorem exists_1223 : ∃ a b c d : ℕ, 1223 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 43, 0, 0, by norm_num⟩
private theorem exists_1224 : ∃ a b c d : ℕ, 1224 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 43, 1, 0, by norm_num⟩
private theorem exists_1225 : ∃ a b c d : ℕ, 1225 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 48, 2, 0, by norm_num⟩
private theorem exists_1226 : ∃ a b c d : ℕ, 1226 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 49, 0, 0, by norm_num⟩
private theorem exists_1227 : ∃ a b c d : ℕ, 1227 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 49, 0, 0, by norm_num⟩
private theorem exists_1228 : ∃ a b c d : ℕ, 1228 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 36, 0, 0, by norm_num⟩
private theorem exists_1229 : ∃ a b c d : ℕ, 1229 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 49, 0, 0, by norm_num⟩
private theorem exists_1230 : ∃ a b c d : ℕ, 1230 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 49, 1, 0, by norm_num⟩
private theorem exists_1231 : ∃ a b c d : ℕ, 1231 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 36, 2, 0, by norm_num⟩
private theorem exists_1232 : ∃ a b c d : ℕ, 1232 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 49, 0, 0, by norm_num⟩
private theorem exists_1233 : ∃ a b c d : ℕ, 1233 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 49, 1, 0, by norm_num⟩
private theorem exists_1234 : ∃ a b c d : ℕ, 1234 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 47, 0, 0, by norm_num⟩
private theorem exists_1235 : ∃ a b c d : ℕ, 1235 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 46, 0, 0, by norm_num⟩
private theorem exists_1236 : ∃ a b c d : ℕ, 1236 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 49, 0, 0, by norm_num⟩
private theorem exists_1237 : ∃ a b c d : ℕ, 1237 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 49, 1, 0, by norm_num⟩
private theorem exists_1238 : ∃ a b c d : ℕ, 1238 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 38, 0, 0, by norm_num⟩
private theorem exists_1239 : ∃ a b c d : ℕ, 1239 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 38, 1, 0, by norm_num⟩
private theorem exists_1240 : ∃ a b c d : ℕ, 1240 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 41, 0, 0, by norm_num⟩
private theorem exists_1241 : ∃ a b c d : ℕ, 1241 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 49, 0, 0, by norm_num⟩
private theorem exists_1242 : ∃ a b c d : ℕ, 1242 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 49, 1, 0, by norm_num⟩
private theorem exists_1243 : ∃ a b c d : ℕ, 1243 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 48, 0, 0, by norm_num⟩
private theorem exists_1244 : ∃ a b c d : ℕ, 1244 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 44, 0, 0, by norm_num⟩
private theorem exists_1245 : ∃ a b c d : ℕ, 1245 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 44, 1, 0, by norm_num⟩
private theorem exists_1246 : ∃ a b c d : ℕ, 1246 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 45, 0, 0, by norm_num⟩
private theorem exists_1247 : ∃ a b c d : ℕ, 1247 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 49, 0, 0, by norm_num⟩
private theorem exists_1248 : ∃ a b c d : ℕ, 1248 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 49, 1, 0, by norm_num⟩
private theorem exists_1249 : ∃ a b c d : ℕ, 1249 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 47, 0, 0, by norm_num⟩
private theorem exists_1250 : ∃ a b c d : ℕ, 1250 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 47, 1, 0, by norm_num⟩
private theorem exists_1251 : ∃ a b c d : ℕ, 1251 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 44, 3, 0, by norm_num⟩
private theorem exists_1252 : ∃ a b c d : ℕ, 1252 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 47, 2, 0, by norm_num⟩
private theorem exists_1253 : ∃ a b c d : ℕ, 1253 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 46, 0, 0, by norm_num⟩
private theorem exists_1254 : ∃ a b c d : ℕ, 1254 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 49, 0, 0, by norm_num⟩
private theorem exists_1255 : ∃ a b c d : ℕ, 1255 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 48, 0, 0, by norm_num⟩
private theorem exists_1256 : ∃ a b c d : ℕ, 1256 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 40, 0, 0, by norm_num⟩
private theorem exists_1257 : ∃ a b c d : ℕ, 1257 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 40, 1, 0, by norm_num⟩
private theorem exists_1258 : ∃ a b c d : ℕ, 1258 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 48, 2, 0, by norm_num⟩
private theorem exists_1259 : ∃ a b c d : ℕ, 1259 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 40, 2, 0, by norm_num⟩
private theorem exists_1260 : ∃ a b c d : ℕ, 1260 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 46, 3, 0, by norm_num⟩
private theorem exists_1261 : ∃ a b c d : ℕ, 1261 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 35, 0, 0, by norm_num⟩
private theorem exists_1262 : ∃ a b c d : ℕ, 1262 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 49, 0, 0, by norm_num⟩
private theorem exists_1263 : ∃ a b c d : ℕ, 1263 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 49, 1, 0, by norm_num⟩
private theorem exists_1264 : ∃ a b c d : ℕ, 1264 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 35, 2, 0, by norm_num⟩
private theorem exists_1265 : ∃ a b c d : ℕ, 1265 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 47, 0, 0, by norm_num⟩
private theorem exists_1266 : ∃ a b c d : ℕ, 1266 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 47, 1, 0, by norm_num⟩
private theorem exists_1267 : ∃ a b c d : ℕ, 1267 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 45, 0, 0, by norm_num⟩
private theorem exists_1268 : ∃ a b c d : ℕ, 1268 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 48, 0, 0, by norm_num⟩
private theorem exists_1269 : ∃ a b c d : ℕ, 1269 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 48, 1, 0, by norm_num⟩
private theorem exists_1270 : ∃ a b c d : ℕ, 1270 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 38, 0, 0, by norm_num⟩
private theorem exists_1271 : ∃ a b c d : ℕ, 1271 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 49, 0, 0, by norm_num⟩
private theorem exists_1272 : ∃ a b c d : ℕ, 1272 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 46, 0, 0, by norm_num⟩
private theorem exists_1273 : ∃ a b c d : ℕ, 1273 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 46, 1, 0, by norm_num⟩
private theorem exists_1274 : ∃ a b c d : ℕ, 1274 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 49, 2, 0, by norm_num⟩
private theorem exists_1275 : ∃ a b c d : ℕ, 1275 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 46, 2, 0, by norm_num⟩
private theorem exists_1276 : ∃ a b c d : ℕ, 1276 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 50, 0, 0, by norm_num⟩
private theorem exists_1277 : ∃ a b c d : ℕ, 1277 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 50, 0, 0, by norm_num⟩
private theorem exists_1278 : ∃ a b c d : ℕ, 1278 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 50, 1, 0, by norm_num⟩
private theorem exists_1279 : ∃ a b c d : ℕ, 1279 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 50, 0, 0, by norm_num⟩
private theorem exists_1280 : ∃ a b c d : ℕ, 1280 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 50, 1, 0, by norm_num⟩
private theorem exists_1281 : ∃ a b c d : ℕ, 1281 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 49, 0, 0, by norm_num⟩
private theorem exists_1282 : ∃ a b c d : ℕ, 1282 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 50, 0, 0, by norm_num⟩
private theorem exists_1283 : ∃ a b c d : ℕ, 1283 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 50, 1, 0, by norm_num⟩
private theorem exists_1284 : ∃ a b c d : ℕ, 1284 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 49, 2, 0, by norm_num⟩
private theorem exists_1285 : ∃ a b c d : ℕ, 1285 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 50, 2, 0, by norm_num⟩
private theorem exists_1286 : ∃ a b c d : ℕ, 1286 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 50, 0, 0, by norm_num⟩
private theorem exists_1287 : ∃ a b c d : ℕ, 1287 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 50, 1, 0, by norm_num⟩
private theorem exists_1288 : ∃ a b c d : ℕ, 1288 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 49, 3, 0, by norm_num⟩
private theorem exists_1289 : ∃ a b c d : ℕ, 1289 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 45, 0, 0, by norm_num⟩
private theorem exists_1290 : ∃ a b c d : ℕ, 1290 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 45, 1, 0, by norm_num⟩
private theorem exists_1291 : ∃ a b c d : ℕ, 1291 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 50, 0, 0, by norm_num⟩
private theorem exists_1292 : ∃ a b c d : ℕ, 1292 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 49, 0, 0, by norm_num⟩
private theorem exists_1293 : ∃ a b c d : ℕ, 1293 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 49, 1, 0, by norm_num⟩
private theorem exists_1294 : ∃ a b c d : ℕ, 1294 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 50, 2, 0, by norm_num⟩
private theorem exists_1295 : ∃ a b c d : ℕ, 1295 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 49, 2, 0, by norm_num⟩
private theorem exists_1296 : ∃ a b c d : ℕ, 1296 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 45, 3, 0, by norm_num⟩
private theorem exists_1297 : ∃ a b c d : ℕ, 1297 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 50, 0, 0, by norm_num⟩
private theorem exists_1298 : ∃ a b c d : ℕ, 1298 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 43, 0, 0, by norm_num⟩
private theorem exists_1299 : ∃ a b c d : ℕ, 1299 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 37, 0, 0, by norm_num⟩
private theorem exists_1300 : ∃ a b c d : ℕ, 1300 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 47, 0, 0, by norm_num⟩
private theorem exists_1301 : ∃ a b c d : ℕ, 1301 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 47, 1, 0, by norm_num⟩
private theorem exists_1302 : ∃ a b c d : ℕ, 1302 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 37, 2, 0, by norm_num⟩
private theorem exists_1303 : ∃ a b c d : ℕ, 1303 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 38, 0, 0, by norm_num⟩
private theorem exists_1304 : ∃ a b c d : ℕ, 1304 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 50, 0, 0, by norm_num⟩
private theorem exists_1305 : ∃ a b c d : ℕ, 1305 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 50, 1, 0, by norm_num⟩
private theorem exists_1306 : ∃ a b c d : ℕ, 1306 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 38, 2, 0, by norm_num⟩
private theorem exists_1307 : ∃ a b c d : ℕ, 1307 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 50, 2, 0, by norm_num⟩
private theorem exists_1308 : ∃ a b c d : ℕ, 1308 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 50, 5, 0, by norm_num⟩
private theorem exists_1309 : ∃ a b c d : ℕ, 1309 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 39, 0, 0, by norm_num⟩
private theorem exists_1310 : ∃ a b c d : ℕ, 1310 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 42, 0, 0, by norm_num⟩
private theorem exists_1311 : ∃ a b c d : ℕ, 1311 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 42, 1, 0, by norm_num⟩
private theorem exists_1312 : ∃ a b c d : ℕ, 1312 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 50, 0, 0, by norm_num⟩
private theorem exists_1313 : ∃ a b c d : ℕ, 1313 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 48, 0, 0, by norm_num⟩
private theorem exists_1314 : ∃ a b c d : ℕ, 1314 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 48, 1, 0, by norm_num⟩
private theorem exists_1315 : ∃ a b c d : ℕ, 1315 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 50, 2, 0, by norm_num⟩
private theorem exists_1316 : ∃ a b c d : ℕ, 1316 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 44, 0, 0, by norm_num⟩
private theorem exists_1317 : ∃ a b c d : ℕ, 1317 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 49, 0, 0, by norm_num⟩
private theorem exists_1318 : ∃ a b c d : ℕ, 1318 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 49, 1, 0, by norm_num⟩
private theorem exists_1319 : ∃ a b c d : ℕ, 1319 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 47, 0, 0, by norm_num⟩
private theorem exists_1320 : ∃ a b c d : ℕ, 1320 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 47, 1, 0, by norm_num⟩
private theorem exists_block_1171_1190 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1190) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
private theorem exists_block_1291_1310 (n : ℕ) (hlo : 1291 ≤ n) (hhi : n ≤ 1310) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304
  · exact exists_1305
  · exact exists_1306
  · exact exists_1307
  · exact exists_1308
  · exact exists_1309
  · exact exists_1310
private theorem exists_block_1311_1320 (n : ℕ) (hlo : 1311 ≤ n) (hhi : n ≤ 1320) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1311
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320

private theorem exists_of_range (n : ℕ) (hn : 1170 < n) (hN : n ≤ 1320) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 1191 with h1191 | h1191
  · exact exists_block_1171_1190 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1191)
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
  rcases Nat.lt_or_ge n 1311 with h1311 | h1311
  · exact exists_block_1291_1310 n h1291 (Nat.lt_succ_iff.mp h1311)
  exact exists_block_1311_1320 n h1311 hN

def H1 : Prop :=
  ∀ n : ℕ, 1170 < n → n ≤ 1320 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop :=
  ∀ n : ℕ, 1320 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1320 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1
