import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1172 ≤ n ≤ 1321 satisfies oeis-a303702.
  The leftover is every n > 1321.
-/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1172 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1172 :=
  ⟨2341, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1173 :=
  ⟨2341, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1174 :=
  ⟨2341, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1175 :=
  ⟨2347, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1176 :=
  ⟨2347, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1177 :=
  ⟨2351, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1178 :=
  ⟨2351, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1179 :=
  ⟨2347, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1180 :=
  ⟨2357, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1181 :=
  ⟨2357, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1182 :=
  ⟨2281, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1183 :=
  ⟨2281, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1184 :=
  ⟨2357, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1185 :=
  ⟨2341, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1186 :=
  ⟨2341, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1187 :=
  ⟨2371, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1188 :=
  ⟨2371, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1189 :=
  ⟨2371, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1190 :=
  ⟨2377, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1191 :=
  ⟨2377, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1192 :=
  ⟨2381, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1193 :=
  ⟨2383, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1194 :=
  ⟨2383, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1195 :=
  ⟨2383, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1196 :=
  ⟨2389, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1197 :=
  ⟨2389, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1198 :=
  ⟨2393, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1199 :=
  ⟨2393, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1200 :=
  ⟨2389, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1201 :=
  ⟨2399, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1202 :=
  ⟨2399, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1203 :=
  ⟨2377, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1204 :=
  ⟨2377, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1205 :=
  ⟨2399, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1206 :=
  ⟨2383, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1207 :=
  ⟨2411, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1208 :=
  ⟨2411, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1209 :=
  ⟨2389, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1210 :=
  ⟨2417, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1211 :=
  ⟨2417, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1212 :=
  ⟨2341, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1213 :=
  ⟨2423, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1214 :=
  ⟨2423, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1215 :=
  ⟨2347, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1216 :=
  ⟨2347, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1217 :=
  ⟨2423, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1218 :=
  ⟨2423, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1219 :=
  ⟨2341, 4, 4, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1220 :=
  ⟨2437, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1221 :=
  ⟨2437, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1222 :=
  ⟨2441, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1223 :=
  ⟨2441, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1224 :=
  ⟨2437, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1225 :=
  ⟨2447, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1226 :=
  ⟨2447, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1227 :=
  ⟨2371, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1228 :=
  ⟨2371, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1229 :=
  ⟨2447, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1230 :=
  ⟨2377, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1231 :=
  ⟨2459, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1232 :=
  ⟨2459, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1233 :=
  ⟨2437, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1234 :=
  ⟨2437, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1235 :=
  ⟨2467, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1236 :=
  ⟨2467, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1237 :=
  ⟨2467, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1238 :=
  ⟨2473, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1239 :=
  ⟨2473, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1240 :=
  ⟨2477, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1241 :=
  ⟨2477, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1242 :=
  ⟨2473, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1243 :=
  ⟨2473, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1244 :=
  ⟨2477, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1245 :=
  ⟨1759, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1246 :=
  ⟨1759, 2, 6, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1247 :=
  ⟨2411, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1248 :=
  ⟨2467, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1249 :=
  ⟨2467, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1250 :=
  ⟨2417, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1251 :=
  ⟨2473, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1252 :=
  ⟨2473, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1253 :=
  ⟨2503, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1254 :=
  ⟨2503, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1255 :=
  ⟨2503, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1256 :=
  ⟨2267, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1257 :=
  ⟨2503, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1258 :=
  ⟨2503, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1259 :=
  ⟨2273, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1260 :=
  ⟨2437, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1261 :=
  ⟨2437, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1262 :=
  ⟨2521, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1263 :=
  ⟨2521, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1264 :=
  ⟨2521, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1265 :=
  ⟨2447, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1266 :=
  ⟨2521, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1267 :=
  ⟨2531, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1268 :=
  ⟨2531, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1269 :=
  ⟨2293, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1270 :=
  ⟨2293, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1271 :=
  ⟨2539, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1272 :=
  ⟨2539, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1273 :=
  ⟨2543, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1274 :=
  ⟨2543, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1275 :=
  ⟨2539, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1276 :=
  ⟨2549, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1277 :=
  ⟨2551, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1278 :=
  ⟨2551, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1279 :=
  ⟨2551, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1280 :=
  ⟨2557, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1281 :=
  ⟨2557, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1282 :=
  ⟨2557, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1283 :=
  ⟨2557, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1284 :=
  ⟨2557, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1285 :=
  ⟨2557, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1286 :=
  ⟨2543, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1287 :=
  ⟨2543, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1288 :=
  ⟨2557, 4, 1, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1289 :=
  ⟨2549, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1290 :=
  ⟨2551, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1291 :=
  ⟨2579, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1292 :=
  ⟨2579, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1293 :=
  ⟨2557, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1294 :=
  ⟨2557, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1295 :=
  ⟨2579, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1296 :=
  ⟨2347, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1297 :=
  ⟨2591, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1298 :=
  ⟨2593, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1299 :=
  ⟨2593, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1300 :=
  ⟨2593, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1301 :=
  ⟨2591, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1302 :=
  ⟨2593, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1303 :=
  ⟨2593, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1304 :=
  ⟨2579, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1305 :=
  ⟨1879, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1306 :=
  ⟨2609, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1307 :=
  ⟨2609, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1308 :=
  ⟨2371, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1309 :=
  ⟨2371, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1310 :=
  ⟨2617, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1311 :=
  ⟨2617, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1312 :=
  ⟨2621, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1313 :=
  ⟨2621, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1314 :=
  ⟨2617, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1315 :=
  ⟨2617, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1316 :=
  ⟨2621, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1317 :=
  ⟨2551, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1318 :=
  ⟨2633, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1319 :=
  ⟨2633, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1320 :=
  ⟨2557, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1321 :=
  ⟨2557, 2, 4, by norm_num, by norm_num⟩
private theorem exists_block_1172_1191 (n : ℕ) (hlo : 1172 ≤ n) (hhi : n ≤ 1191) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1191
private theorem exists_block_1192_1211 (n : ℕ) (hlo : 1192 ≤ n) (hhi : n ≤ 1211) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1211
private theorem exists_block_1212_1231 (n : ℕ) (hlo : 1212 ≤ n) (hhi : n ≤ 1231) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1231
private theorem exists_block_1232_1251 (n : ℕ) (hlo : 1232 ≤ n) (hhi : n ≤ 1251) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1251
private theorem exists_block_1252_1271 (n : ℕ) (hlo : 1252 ≤ n) (hhi : n ≤ 1271) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1271
private theorem exists_block_1272_1291 (n : ℕ) (hlo : 1272 ≤ n) (hhi : n ≤ 1291) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1291
private theorem exists_block_1292_1311 (n : ℕ) (hlo : 1292 ≤ n) (hhi : n ≤ 1311) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1311
private theorem exists_block_1312_1321 (n : ℕ) (hlo : 1312 ≤ n) (hhi : n ≤ 1321) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320
  · exact exists_1321

private theorem exists_of_range (n : ℕ) (hn : 1171 < n) (hN : n ≤ 1321) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  rcases Nat.lt_or_ge n 1192 with h1192 | h1192
  · exact exists_block_1172_1191 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1192)
  rcases Nat.lt_or_ge n 1212 with h1212 | h1212
  · exact exists_block_1192_1211 n h1192 (Nat.lt_succ_iff.mp h1212)
  rcases Nat.lt_or_ge n 1232 with h1232 | h1232
  · exact exists_block_1212_1231 n h1212 (Nat.lt_succ_iff.mp h1232)
  rcases Nat.lt_or_ge n 1252 with h1252 | h1252
  · exact exists_block_1232_1251 n h1232 (Nat.lt_succ_iff.mp h1252)
  rcases Nat.lt_or_ge n 1272 with h1272 | h1272
  · exact exists_block_1252_1271 n h1252 (Nat.lt_succ_iff.mp h1272)
  rcases Nat.lt_or_ge n 1292 with h1292 | h1292
  · exact exists_block_1272_1291 n h1272 (Nat.lt_succ_iff.mp h1292)
  rcases Nat.lt_or_ge n 1312 with h1312 | h1312
  · exact exists_block_1292_1311 n h1292 (Nat.lt_succ_iff.mp h1312)
  exact exists_block_1312_1321 n h1312 hN

def H1 : Prop :=
  ∀ n : ℕ, 1171 < n → n ≤ 1321 → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 1321 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 1321 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1
