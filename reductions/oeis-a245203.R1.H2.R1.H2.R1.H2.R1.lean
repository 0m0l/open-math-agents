import OMAReductions.R_oeis_a245203_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1170 < n ≤ 1320: there is k ≤ n with 4(n - k) + 3 and 4(n + k) + 3 prime.
  The leftover is every n > 1320.
-/

namespace OMA.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1171 : ∃ k : ℕ, k ≤ 1171 ∧ (4 * (1171 - k) + 3).Prime ∧ (4 * (1171 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ k : ℕ, k ≤ 1172 ∧ (4 * (1172 - k) + 3).Prime ∧ (4 * (1172 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ k : ℕ, k ≤ 1173 ∧ (4 * (1173 - k) + 3).Prime ∧ (4 * (1173 + k) + 3).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ k : ℕ, k ≤ 1174 ∧ (4 * (1174 - k) + 3).Prime ∧ (4 * (1174 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ k : ℕ, k ≤ 1175 ∧ (4 * (1175 - k) + 3).Prime ∧ (4 * (1175 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ k : ℕ, k ≤ 1176 ∧ (4 * (1176 - k) + 3).Prime ∧ (4 * (1176 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ k : ℕ, k ≤ 1177 ∧ (4 * (1177 - k) + 3).Prime ∧ (4 * (1177 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ k : ℕ, k ≤ 1178 ∧ (4 * (1178 - k) + 3).Prime ∧ (4 * (1178 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ k : ℕ, k ≤ 1179 ∧ (4 * (1179 - k) + 3).Prime ∧ (4 * (1179 + k) + 3).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ k : ℕ, k ≤ 1180 ∧ (4 * (1180 - k) + 3).Prime ∧ (4 * (1180 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ k : ℕ, k ≤ 1181 ∧ (4 * (1181 - k) + 3).Prime ∧ (4 * (1181 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ k : ℕ, k ≤ 1182 ∧ (4 * (1182 - k) + 3).Prime ∧ (4 * (1182 + k) + 3).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ k : ℕ, k ≤ 1183 ∧ (4 * (1183 - k) + 3).Prime ∧ (4 * (1183 + k) + 3).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ k : ℕ, k ≤ 1184 ∧ (4 * (1184 - k) + 3).Prime ∧ (4 * (1184 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ k : ℕ, k ≤ 1185 ∧ (4 * (1185 - k) + 3).Prime ∧ (4 * (1185 + k) + 3).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ k : ℕ, k ≤ 1186 ∧ (4 * (1186 - k) + 3).Prime ∧ (4 * (1186 + k) + 3).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ k : ℕ, k ≤ 1187 ∧ (4 * (1187 - k) + 3).Prime ∧ (4 * (1187 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ k : ℕ, k ≤ 1188 ∧ (4 * (1188 - k) + 3).Prime ∧ (4 * (1188 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ k : ℕ, k ≤ 1189 ∧ (4 * (1189 - k) + 3).Prime ∧ (4 * (1189 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ k : ℕ, k ≤ 1190 ∧ (4 * (1190 - k) + 3).Prime ∧ (4 * (1190 + k) + 3).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ k : ℕ, k ≤ 1191 ∧ (4 * (1191 - k) + 3).Prime ∧ (4 * (1191 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ k : ℕ, k ≤ 1192 ∧ (4 * (1192 - k) + 3).Prime ∧ (4 * (1192 + k) + 3).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ k : ℕ, k ≤ 1193 ∧ (4 * (1193 - k) + 3).Prime ∧ (4 * (1193 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ k : ℕ, k ≤ 1194 ∧ (4 * (1194 - k) + 3).Prime ∧ (4 * (1194 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ k : ℕ, k ≤ 1195 ∧ (4 * (1195 - k) + 3).Prime ∧ (4 * (1195 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ k : ℕ, k ≤ 1196 ∧ (4 * (1196 - k) + 3).Prime ∧ (4 * (1196 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ k : ℕ, k ≤ 1197 ∧ (4 * (1197 - k) + 3).Prime ∧ (4 * (1197 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ k : ℕ, k ≤ 1198 ∧ (4 * (1198 - k) + 3).Prime ∧ (4 * (1198 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ k : ℕ, k ≤ 1199 ∧ (4 * (1199 - k) + 3).Prime ∧ (4 * (1199 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ k : ℕ, k ≤ 1200 ∧ (4 * (1200 - k) + 3).Prime ∧ (4 * (1200 + k) + 3).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ k : ℕ, k ≤ 1201 ∧ (4 * (1201 - k) + 3).Prime ∧ (4 * (1201 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ k : ℕ, k ≤ 1202 ∧ (4 * (1202 - k) + 3).Prime ∧ (4 * (1202 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ k : ℕ, k ≤ 1203 ∧ (4 * (1203 - k) + 3).Prime ∧ (4 * (1203 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ k : ℕ, k ≤ 1204 ∧ (4 * (1204 - k) + 3).Prime ∧ (4 * (1204 + k) + 3).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ k : ℕ, k ≤ 1205 ∧ (4 * (1205 - k) + 3).Prime ∧ (4 * (1205 + k) + 3).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ k : ℕ, k ≤ 1206 ∧ (4 * (1206 - k) + 3).Prime ∧ (4 * (1206 + k) + 3).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ k : ℕ, k ≤ 1207 ∧ (4 * (1207 - k) + 3).Prime ∧ (4 * (1207 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ k : ℕ, k ≤ 1208 ∧ (4 * (1208 - k) + 3).Prime ∧ (4 * (1208 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ k : ℕ, k ≤ 1209 ∧ (4 * (1209 - k) + 3).Prime ∧ (4 * (1209 + k) + 3).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ k : ℕ, k ≤ 1210 ∧ (4 * (1210 - k) + 3).Prime ∧ (4 * (1210 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ k : ℕ, k ≤ 1211 ∧ (4 * (1211 - k) + 3).Prime ∧ (4 * (1211 + k) + 3).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ k : ℕ, k ≤ 1212 ∧ (4 * (1212 - k) + 3).Prime ∧ (4 * (1212 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ k : ℕ, k ≤ 1213 ∧ (4 * (1213 - k) + 3).Prime ∧ (4 * (1213 + k) + 3).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ k : ℕ, k ≤ 1214 ∧ (4 * (1214 - k) + 3).Prime ∧ (4 * (1214 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ k : ℕ, k ≤ 1215 ∧ (4 * (1215 - k) + 3).Prime ∧ (4 * (1215 + k) + 3).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ k : ℕ, k ≤ 1216 ∧ (4 * (1216 - k) + 3).Prime ∧ (4 * (1216 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ k : ℕ, k ≤ 1217 ∧ (4 * (1217 - k) + 3).Prime ∧ (4 * (1217 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ k : ℕ, k ≤ 1218 ∧ (4 * (1218 - k) + 3).Prime ∧ (4 * (1218 + k) + 3).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ k : ℕ, k ≤ 1219 ∧ (4 * (1219 - k) + 3).Prime ∧ (4 * (1219 + k) + 3).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ k : ℕ, k ≤ 1220 ∧ (4 * (1220 - k) + 3).Prime ∧ (4 * (1220 + k) + 3).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ k : ℕ, k ≤ 1221 ∧ (4 * (1221 - k) + 3).Prime ∧ (4 * (1221 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ k : ℕ, k ≤ 1222 ∧ (4 * (1222 - k) + 3).Prime ∧ (4 * (1222 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ k : ℕ, k ≤ 1223 ∧ (4 * (1223 - k) + 3).Prime ∧ (4 * (1223 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ k : ℕ, k ≤ 1224 ∧ (4 * (1224 - k) + 3).Prime ∧ (4 * (1224 + k) + 3).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ k : ℕ, k ≤ 1225 ∧ (4 * (1225 - k) + 3).Prime ∧ (4 * (1225 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ k : ℕ, k ≤ 1226 ∧ (4 * (1226 - k) + 3).Prime ∧ (4 * (1226 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ k : ℕ, k ≤ 1227 ∧ (4 * (1227 - k) + 3).Prime ∧ (4 * (1227 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ k : ℕ, k ≤ 1228 ∧ (4 * (1228 - k) + 3).Prime ∧ (4 * (1228 + k) + 3).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ k : ℕ, k ≤ 1229 ∧ (4 * (1229 - k) + 3).Prime ∧ (4 * (1229 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ k : ℕ, k ≤ 1230 ∧ (4 * (1230 - k) + 3).Prime ∧ (4 * (1230 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ k : ℕ, k ≤ 1231 ∧ (4 * (1231 - k) + 3).Prime ∧ (4 * (1231 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ k : ℕ, k ≤ 1232 ∧ (4 * (1232 - k) + 3).Prime ∧ (4 * (1232 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ k : ℕ, k ≤ 1233 ∧ (4 * (1233 - k) + 3).Prime ∧ (4 * (1233 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ k : ℕ, k ≤ 1234 ∧ (4 * (1234 - k) + 3).Prime ∧ (4 * (1234 + k) + 3).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ k : ℕ, k ≤ 1235 ∧ (4 * (1235 - k) + 3).Prime ∧ (4 * (1235 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ k : ℕ, k ≤ 1236 ∧ (4 * (1236 - k) + 3).Prime ∧ (4 * (1236 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ k : ℕ, k ≤ 1237 ∧ (4 * (1237 - k) + 3).Prime ∧ (4 * (1237 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ k : ℕ, k ≤ 1238 ∧ (4 * (1238 - k) + 3).Prime ∧ (4 * (1238 + k) + 3).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ k : ℕ, k ≤ 1239 ∧ (4 * (1239 - k) + 3).Prime ∧ (4 * (1239 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ k : ℕ, k ≤ 1240 ∧ (4 * (1240 - k) + 3).Prime ∧ (4 * (1240 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ k : ℕ, k ≤ 1241 ∧ (4 * (1241 - k) + 3).Prime ∧ (4 * (1241 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ k : ℕ, k ≤ 1242 ∧ (4 * (1242 - k) + 3).Prime ∧ (4 * (1242 + k) + 3).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ k : ℕ, k ≤ 1243 ∧ (4 * (1243 - k) + 3).Prime ∧ (4 * (1243 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ k : ℕ, k ≤ 1244 ∧ (4 * (1244 - k) + 3).Prime ∧ (4 * (1244 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ k : ℕ, k ≤ 1245 ∧ (4 * (1245 - k) + 3).Prime ∧ (4 * (1245 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ k : ℕ, k ≤ 1246 ∧ (4 * (1246 - k) + 3).Prime ∧ (4 * (1246 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ k : ℕ, k ≤ 1247 ∧ (4 * (1247 - k) + 3).Prime ∧ (4 * (1247 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ k : ℕ, k ≤ 1248 ∧ (4 * (1248 - k) + 3).Prime ∧ (4 * (1248 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ k : ℕ, k ≤ 1249 ∧ (4 * (1249 - k) + 3).Prime ∧ (4 * (1249 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ k : ℕ, k ≤ 1250 ∧ (4 * (1250 - k) + 3).Prime ∧ (4 * (1250 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ k : ℕ, k ≤ 1251 ∧ (4 * (1251 - k) + 3).Prime ∧ (4 * (1251 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ k : ℕ, k ≤ 1252 ∧ (4 * (1252 - k) + 3).Prime ∧ (4 * (1252 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ k : ℕ, k ≤ 1253 ∧ (4 * (1253 - k) + 3).Prime ∧ (4 * (1253 + k) + 3).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ k : ℕ, k ≤ 1254 ∧ (4 * (1254 - k) + 3).Prime ∧ (4 * (1254 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ k : ℕ, k ≤ 1255 ∧ (4 * (1255 - k) + 3).Prime ∧ (4 * (1255 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ k : ℕ, k ≤ 1256 ∧ (4 * (1256 - k) + 3).Prime ∧ (4 * (1256 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ k : ℕ, k ≤ 1257 ∧ (4 * (1257 - k) + 3).Prime ∧ (4 * (1257 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ k : ℕ, k ≤ 1258 ∧ (4 * (1258 - k) + 3).Prime ∧ (4 * (1258 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ k : ℕ, k ≤ 1259 ∧ (4 * (1259 - k) + 3).Prime ∧ (4 * (1259 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ k : ℕ, k ≤ 1260 ∧ (4 * (1260 - k) + 3).Prime ∧ (4 * (1260 + k) + 3).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ k : ℕ, k ≤ 1261 ∧ (4 * (1261 - k) + 3).Prime ∧ (4 * (1261 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ k : ℕ, k ≤ 1262 ∧ (4 * (1262 - k) + 3).Prime ∧ (4 * (1262 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ k : ℕ, k ≤ 1263 ∧ (4 * (1263 - k) + 3).Prime ∧ (4 * (1263 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ k : ℕ, k ≤ 1264 ∧ (4 * (1264 - k) + 3).Prime ∧ (4 * (1264 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ k : ℕ, k ≤ 1265 ∧ (4 * (1265 - k) + 3).Prime ∧ (4 * (1265 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ k : ℕ, k ≤ 1266 ∧ (4 * (1266 - k) + 3).Prime ∧ (4 * (1266 + k) + 3).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ k : ℕ, k ≤ 1267 ∧ (4 * (1267 - k) + 3).Prime ∧ (4 * (1267 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ k : ℕ, k ≤ 1268 ∧ (4 * (1268 - k) + 3).Prime ∧ (4 * (1268 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ k : ℕ, k ≤ 1269 ∧ (4 * (1269 - k) + 3).Prime ∧ (4 * (1269 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ k : ℕ, k ≤ 1270 ∧ (4 * (1270 - k) + 3).Prime ∧ (4 * (1270 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ k : ℕ, k ≤ 1271 ∧ (4 * (1271 - k) + 3).Prime ∧ (4 * (1271 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ k : ℕ, k ≤ 1272 ∧ (4 * (1272 - k) + 3).Prime ∧ (4 * (1272 + k) + 3).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ k : ℕ, k ≤ 1273 ∧ (4 * (1273 - k) + 3).Prime ∧ (4 * (1273 + k) + 3).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ k : ℕ, k ≤ 1274 ∧ (4 * (1274 - k) + 3).Prime ∧ (4 * (1274 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ k : ℕ, k ≤ 1275 ∧ (4 * (1275 - k) + 3).Prime ∧ (4 * (1275 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ k : ℕ, k ≤ 1276 ∧ (4 * (1276 - k) + 3).Prime ∧ (4 * (1276 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ k : ℕ, k ≤ 1277 ∧ (4 * (1277 - k) + 3).Prime ∧ (4 * (1277 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ k : ℕ, k ≤ 1278 ∧ (4 * (1278 - k) + 3).Prime ∧ (4 * (1278 + k) + 3).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ k : ℕ, k ≤ 1279 ∧ (4 * (1279 - k) + 3).Prime ∧ (4 * (1279 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ k : ℕ, k ≤ 1280 ∧ (4 * (1280 - k) + 3).Prime ∧ (4 * (1280 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ k : ℕ, k ≤ 1281 ∧ (4 * (1281 - k) + 3).Prime ∧ (4 * (1281 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ k : ℕ, k ≤ 1282 ∧ (4 * (1282 - k) + 3).Prime ∧ (4 * (1282 + k) + 3).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ k : ℕ, k ≤ 1283 ∧ (4 * (1283 - k) + 3).Prime ∧ (4 * (1283 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ k : ℕ, k ≤ 1284 ∧ (4 * (1284 - k) + 3).Prime ∧ (4 * (1284 + k) + 3).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ k : ℕ, k ≤ 1285 ∧ (4 * (1285 - k) + 3).Prime ∧ (4 * (1285 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ k : ℕ, k ≤ 1286 ∧ (4 * (1286 - k) + 3).Prime ∧ (4 * (1286 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ k : ℕ, k ≤ 1287 ∧ (4 * (1287 - k) + 3).Prime ∧ (4 * (1287 + k) + 3).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ k : ℕ, k ≤ 1288 ∧ (4 * (1288 - k) + 3).Prime ∧ (4 * (1288 + k) + 3).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ k : ℕ, k ≤ 1289 ∧ (4 * (1289 - k) + 3).Prime ∧ (4 * (1289 + k) + 3).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ k : ℕ, k ≤ 1290 ∧ (4 * (1290 - k) + 3).Prime ∧ (4 * (1290 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ k : ℕ, k ≤ 1291 ∧ (4 * (1291 - k) + 3).Prime ∧ (4 * (1291 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ k : ℕ, k ≤ 1292 ∧ (4 * (1292 - k) + 3).Prime ∧ (4 * (1292 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ k : ℕ, k ≤ 1293 ∧ (4 * (1293 - k) + 3).Prime ∧ (4 * (1293 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ k : ℕ, k ≤ 1294 ∧ (4 * (1294 - k) + 3).Prime ∧ (4 * (1294 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ k : ℕ, k ≤ 1295 ∧ (4 * (1295 - k) + 3).Prime ∧ (4 * (1295 + k) + 3).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ k : ℕ, k ≤ 1296 ∧ (4 * (1296 - k) + 3).Prime ∧ (4 * (1296 + k) + 3).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ k : ℕ, k ≤ 1297 ∧ (4 * (1297 - k) + 3).Prime ∧ (4 * (1297 + k) + 3).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ k : ℕ, k ≤ 1298 ∧ (4 * (1298 - k) + 3).Prime ∧ (4 * (1298 + k) + 3).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ k : ℕ, k ≤ 1299 ∧ (4 * (1299 - k) + 3).Prime ∧ (4 * (1299 + k) + 3).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ k : ℕ, k ≤ 1300 ∧ (4 * (1300 - k) + 3).Prime ∧ (4 * (1300 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ k : ℕ, k ≤ 1301 ∧ (4 * (1301 - k) + 3).Prime ∧ (4 * (1301 + k) + 3).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ k : ℕ, k ≤ 1302 ∧ (4 * (1302 - k) + 3).Prime ∧ (4 * (1302 + k) + 3).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ k : ℕ, k ≤ 1303 ∧ (4 * (1303 - k) + 3).Prime ∧ (4 * (1303 + k) + 3).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ k : ℕ, k ≤ 1304 ∧ (4 * (1304 - k) + 3).Prime ∧ (4 * (1304 + k) + 3).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ k : ℕ, k ≤ 1305 ∧ (4 * (1305 - k) + 3).Prime ∧ (4 * (1305 + k) + 3).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ k : ℕ, k ≤ 1306 ∧ (4 * (1306 - k) + 3).Prime ∧ (4 * (1306 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ k : ℕ, k ≤ 1307 ∧ (4 * (1307 - k) + 3).Prime ∧ (4 * (1307 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ k : ℕ, k ≤ 1308 ∧ (4 * (1308 - k) + 3).Prime ∧ (4 * (1308 + k) + 3).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ k : ℕ, k ≤ 1309 ∧ (4 * (1309 - k) + 3).Prime ∧ (4 * (1309 + k) + 3).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ k : ℕ, k ≤ 1310 ∧ (4 * (1310 - k) + 3).Prime ∧ (4 * (1310 + k) + 3).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ k : ℕ, k ≤ 1311 ∧ (4 * (1311 - k) + 3).Prime ∧ (4 * (1311 + k) + 3).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ k : ℕ, k ≤ 1312 ∧ (4 * (1312 - k) + 3).Prime ∧ (4 * (1312 + k) + 3).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ k : ℕ, k ≤ 1313 ∧ (4 * (1313 - k) + 3).Prime ∧ (4 * (1313 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ k : ℕ, k ≤ 1314 ∧ (4 * (1314 - k) + 3).Prime ∧ (4 * (1314 + k) + 3).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ k : ℕ, k ≤ 1315 ∧ (4 * (1315 - k) + 3).Prime ∧ (4 * (1315 + k) + 3).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ k : ℕ, k ≤ 1316 ∧ (4 * (1316 - k) + 3).Prime ∧ (4 * (1316 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ k : ℕ, k ≤ 1317 ∧ (4 * (1317 - k) + 3).Prime ∧ (4 * (1317 + k) + 3).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ k : ℕ, k ≤ 1318 ∧ (4 * (1318 - k) + 3).Prime ∧ (4 * (1318 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ k : ℕ, k ≤ 1319 ∧ (4 * (1319 - k) + 3).Prime ∧ (4 * (1319 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ k : ℕ, k ≤ 1320 ∧ (4 * (1320 - k) + 3).Prime ∧ (4 * (1320 + k) + 3).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1171_1190 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1190) :
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
  ∀ n : ℕ, 1170 < n → n ≤ 1320 → ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1320 < n → ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a245203_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1320 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1
