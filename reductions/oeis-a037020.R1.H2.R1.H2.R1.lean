import OMAReductions.R_oeis_a037020_R1_H2_R1
import Mathlib

/-
  Every n with 1151 ≤ n ≤ 1300: if n is even, n = q + r with distinct primes q, r.
  The leftover is every n > 1300.
-/

namespace OMA.R_oeis_a037020_R1_H2_R1_H2_R1

private theorem exists_1151 (he : Even 1151) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1151 = q + r :=
  absurd he (by decide)
private theorem exists_1152 (he : Even 1152) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1152 = q + r :=
  ⟨23, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (he : Even 1153) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1153 = q + r :=
  absurd he (by decide)
private theorem exists_1154 (he : Even 1154) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1154 = q + r :=
  ⟨3, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (he : Even 1155) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1155 = q + r :=
  absurd he (by decide)
private theorem exists_1156 (he : Even 1156) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1156 = q + r :=
  ⟨3, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (he : Even 1157) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1157 = q + r :=
  absurd he (by decide)
private theorem exists_1158 (he : Even 1158) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1158 = q + r :=
  ⟨5, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (he : Even 1159) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1159 = q + r :=
  absurd he (by decide)
private theorem exists_1160 (he : Even 1160) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1160 = q + r :=
  ⟨7, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (he : Even 1161) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1161 = q + r :=
  absurd he (by decide)
private theorem exists_1162 (he : Even 1162) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1162 = q + r :=
  ⟨11, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (he : Even 1163) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1163 = q + r :=
  absurd he (by decide)
private theorem exists_1164 (he : Even 1164) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1164 = q + r :=
  ⟨11, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (he : Even 1165) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1165 = q + r :=
  absurd he (by decide)
private theorem exists_1166 (he : Even 1166) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1166 = q + r :=
  ⟨3, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (he : Even 1167) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1167 = q + r :=
  absurd he (by decide)
private theorem exists_1168 (he : Even 1168) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1168 = q + r :=
  ⟨5, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (he : Even 1169) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1169 = q + r :=
  absurd he (by decide)
private theorem exists_1170 (he : Even 1170) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1170 = q + r :=
  ⟨7, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (he : Even 1171) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1171 = q + r :=
  absurd he (by decide)
private theorem exists_1172 (he : Even 1172) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1172 = q + r :=
  ⟨19, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (he : Even 1173) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1173 = q + r :=
  absurd he (by decide)
private theorem exists_1174 (he : Even 1174) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1174 = q + r :=
  ⟨3, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (he : Even 1175) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1175 = q + r :=
  absurd he (by decide)
private theorem exists_1176 (he : Even 1176) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1176 = q + r :=
  ⟨5, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (he : Even 1177) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1177 = q + r :=
  absurd he (by decide)
private theorem exists_1178 (he : Even 1178) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1178 = q + r :=
  ⟨7, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (he : Even 1179) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1179 = q + r :=
  absurd he (by decide)
private theorem exists_1180 (he : Even 1180) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1180 = q + r :=
  ⟨17, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (he : Even 1181) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1181 = q + r :=
  absurd he (by decide)
private theorem exists_1182 (he : Even 1182) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1182 = q + r :=
  ⟨11, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (he : Even 1183) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1183 = q + r :=
  absurd he (by decide)
private theorem exists_1184 (he : Even 1184) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1184 = q + r :=
  ⟨3, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (he : Even 1185) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1185 = q + r :=
  absurd he (by decide)
private theorem exists_1186 (he : Even 1186) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1186 = q + r :=
  ⟨5, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (he : Even 1187) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1187 = q + r :=
  absurd he (by decide)
private theorem exists_1188 (he : Even 1188) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1188 = q + r :=
  ⟨7, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (he : Even 1189) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1189 = q + r :=
  absurd he (by decide)
private theorem exists_1190 (he : Even 1190) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1190 = q + r :=
  ⟨3, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (he : Even 1191) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1191 = q + r :=
  absurd he (by decide)
private theorem exists_1192 (he : Even 1192) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1192 = q + r :=
  ⟨5, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 (he : Even 1193) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1193 = q + r :=
  absurd he (by decide)
private theorem exists_1194 (he : Even 1194) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1194 = q + r :=
  ⟨7, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (he : Even 1195) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1195 = q + r :=
  absurd he (by decide)
private theorem exists_1196 (he : Even 1196) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1196 = q + r :=
  ⟨3, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (he : Even 1197) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1197 = q + r :=
  absurd he (by decide)
private theorem exists_1198 (he : Even 1198) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1198 = q + r :=
  ⟨5, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (he : Even 1199) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1199 = q + r :=
  absurd he (by decide)
private theorem exists_1200 (he : Even 1200) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1200 = q + r :=
  ⟨7, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 (he : Even 1201) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1201 = q + r :=
  absurd he (by decide)
private theorem exists_1202 (he : Even 1202) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1202 = q + r :=
  ⟨31, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (he : Even 1203) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1203 = q + r :=
  absurd he (by decide)
private theorem exists_1204 (he : Even 1204) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1204 = q + r :=
  ⟨3, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (he : Even 1205) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1205 = q + r :=
  absurd he (by decide)
private theorem exists_1206 (he : Even 1206) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1206 = q + r :=
  ⟨5, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (he : Even 1207) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1207 = q + r :=
  absurd he (by decide)
private theorem exists_1208 (he : Even 1208) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1208 = q + r :=
  ⟨7, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (he : Even 1209) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1209 = q + r :=
  absurd he (by decide)
private theorem exists_1210 (he : Even 1210) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1210 = q + r :=
  ⟨17, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (he : Even 1211) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1211 = q + r :=
  absurd he (by decide)
private theorem exists_1212 (he : Even 1212) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1212 = q + r :=
  ⟨11, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (he : Even 1213) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1213 = q + r :=
  absurd he (by decide)
private theorem exists_1214 (he : Even 1214) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1214 = q + r :=
  ⟨13, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (he : Even 1215) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1215 = q + r :=
  absurd he (by decide)
private theorem exists_1216 (he : Even 1216) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1216 = q + r :=
  ⟨3, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (he : Even 1217) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1217 = q + r :=
  absurd he (by decide)
private theorem exists_1218 (he : Even 1218) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1218 = q + r :=
  ⟨5, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (he : Even 1219) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1219 = q + r :=
  absurd he (by decide)
private theorem exists_1220 (he : Even 1220) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1220 = q + r :=
  ⟨3, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (he : Even 1221) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1221 = q + r :=
  absurd he (by decide)
private theorem exists_1222 (he : Even 1222) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1222 = q + r :=
  ⟨5, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (he : Even 1223) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1223 = q + r :=
  absurd he (by decide)
private theorem exists_1224 (he : Even 1224) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1224 = q + r :=
  ⟨7, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (he : Even 1225) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1225 = q + r :=
  absurd he (by decide)
private theorem exists_1226 (he : Even 1226) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1226 = q + r :=
  ⟨3, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (he : Even 1227) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1227 = q + r :=
  absurd he (by decide)
private theorem exists_1228 (he : Even 1228) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1228 = q + r :=
  ⟨5, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (he : Even 1229) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1229 = q + r :=
  absurd he (by decide)
private theorem exists_1230 (he : Even 1230) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1230 = q + r :=
  ⟨7, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (he : Even 1231) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1231 = q + r :=
  absurd he (by decide)
private theorem exists_1232 (he : Even 1232) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1232 = q + r :=
  ⟨3, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (he : Even 1233) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1233 = q + r :=
  absurd he (by decide)
private theorem exists_1234 (he : Even 1234) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1234 = q + r :=
  ⟨3, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (he : Even 1235) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1235 = q + r :=
  absurd he (by decide)
private theorem exists_1236 (he : Even 1236) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1236 = q + r :=
  ⟨5, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (he : Even 1237) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1237 = q + r :=
  absurd he (by decide)
private theorem exists_1238 (he : Even 1238) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1238 = q + r :=
  ⟨7, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (he : Even 1239) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1239 = q + r :=
  absurd he (by decide)
private theorem exists_1240 (he : Even 1240) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1240 = q + r :=
  ⟨3, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (he : Even 1241) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1241 = q + r :=
  absurd he (by decide)
private theorem exists_1242 (he : Even 1242) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1242 = q + r :=
  ⟨5, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (he : Even 1243) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1243 = q + r :=
  absurd he (by decide)
private theorem exists_1244 (he : Even 1244) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1244 = q + r :=
  ⟨7, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (he : Even 1245) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1245 = q + r :=
  absurd he (by decide)
private theorem exists_1246 (he : Even 1246) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1246 = q + r :=
  ⟨17, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (he : Even 1247) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1247 = q + r :=
  absurd he (by decide)
private theorem exists_1248 (he : Even 1248) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1248 = q + r :=
  ⟨11, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (he : Even 1249) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1249 = q + r :=
  absurd he (by decide)
private theorem exists_1250 (he : Even 1250) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1250 = q + r :=
  ⟨13, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 (he : Even 1251) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1251 = q + r :=
  absurd he (by decide)
private theorem exists_1252 (he : Even 1252) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1252 = q + r :=
  ⟨3, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (he : Even 1253) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1253 = q + r :=
  absurd he (by decide)
private theorem exists_1254 (he : Even 1254) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1254 = q + r :=
  ⟨5, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (he : Even 1255) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1255 = q + r :=
  absurd he (by decide)
private theorem exists_1256 (he : Even 1256) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1256 = q + r :=
  ⟨7, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (he : Even 1257) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1257 = q + r :=
  absurd he (by decide)
private theorem exists_1258 (he : Even 1258) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1258 = q + r :=
  ⟨29, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (he : Even 1259) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1259 = q + r :=
  absurd he (by decide)
private theorem exists_1260 (he : Even 1260) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1260 = q + r :=
  ⟨11, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (he : Even 1261) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1261 = q + r :=
  absurd he (by decide)
private theorem exists_1262 (he : Even 1262) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1262 = q + r :=
  ⟨3, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (he : Even 1263) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1263 = q + r :=
  absurd he (by decide)
private theorem exists_1264 (he : Even 1264) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1264 = q + r :=
  ⟨5, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 (he : Even 1265) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1265 = q + r :=
  absurd he (by decide)
private theorem exists_1266 (he : Even 1266) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1266 = q + r :=
  ⟨7, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (he : Even 1267) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1267 = q + r :=
  absurd he (by decide)
private theorem exists_1268 (he : Even 1268) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1268 = q + r :=
  ⟨19, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (he : Even 1269) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1269 = q + r :=
  absurd he (by decide)
private theorem exists_1270 (he : Even 1270) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1270 = q + r :=
  ⟨11, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (he : Even 1271) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1271 = q + r :=
  absurd he (by decide)
private theorem exists_1272 (he : Even 1272) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1272 = q + r :=
  ⟨13, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (he : Even 1273) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1273 = q + r :=
  absurd he (by decide)
private theorem exists_1274 (he : Even 1274) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1274 = q + r :=
  ⟨37, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (he : Even 1275) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1275 = q + r :=
  absurd he (by decide)
private theorem exists_1276 (he : Even 1276) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1276 = q + r :=
  ⟨17, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (he : Even 1277) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1277 = q + r :=
  absurd he (by decide)
private theorem exists_1278 (he : Even 1278) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1278 = q + r :=
  ⟨19, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (he : Even 1279) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1279 = q + r :=
  absurd he (by decide)
private theorem exists_1280 (he : Even 1280) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1280 = q + r :=
  ⟨3, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (he : Even 1281) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1281 = q + r :=
  absurd he (by decide)
private theorem exists_1282 (he : Even 1282) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1282 = q + r :=
  ⟨3, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 (he : Even 1283) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1283 = q + r :=
  absurd he (by decide)
private theorem exists_1284 (he : Even 1284) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1284 = q + r :=
  ⟨5, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (he : Even 1285) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1285 = q + r :=
  absurd he (by decide)
private theorem exists_1286 (he : Even 1286) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1286 = q + r :=
  ⟨3, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (he : Even 1287) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1287 = q + r :=
  absurd he (by decide)
private theorem exists_1288 (he : Even 1288) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1288 = q + r :=
  ⟨5, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (he : Even 1289) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1289 = q + r :=
  absurd he (by decide)
private theorem exists_1290 (he : Even 1290) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1290 = q + r :=
  ⟨7, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (he : Even 1291) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1291 = q + r :=
  absurd he (by decide)
private theorem exists_1292 (he : Even 1292) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1292 = q + r :=
  ⟨3, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (he : Even 1293) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1293 = q + r :=
  absurd he (by decide)
private theorem exists_1294 (he : Even 1294) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1294 = q + r :=
  ⟨3, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (he : Even 1295) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1295 = q + r :=
  absurd he (by decide)
private theorem exists_1296 (he : Even 1296) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1296 = q + r :=
  ⟨5, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (he : Even 1297) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1297 = q + r :=
  absurd he (by decide)
private theorem exists_1298 (he : Even 1298) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1298 = q + r :=
  ⟨7, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (he : Even 1299) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1299 = q + r :=
  absurd he (by decide)
private theorem exists_1300 (he : Even 1300) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1300 = q + r :=
  ⟨3, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1151_1170 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1170) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1151 he
  · exact exists_1152 he
  · exact exists_1153 he
  · exact exists_1154 he
  · exact exists_1155 he
  · exact exists_1156 he
  · exact exists_1157 he
  · exact exists_1158 he
  · exact exists_1159 he
  · exact exists_1160 he
  · exact exists_1161 he
  · exact exists_1162 he
  · exact exists_1163 he
  · exact exists_1164 he
  · exact exists_1165 he
  · exact exists_1166 he
  · exact exists_1167 he
  · exact exists_1168 he
  · exact exists_1169 he
  · exact exists_1170 he
private theorem exists_block_1171_1190 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1190) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1171 he
  · exact exists_1172 he
  · exact exists_1173 he
  · exact exists_1174 he
  · exact exists_1175 he
  · exact exists_1176 he
  · exact exists_1177 he
  · exact exists_1178 he
  · exact exists_1179 he
  · exact exists_1180 he
  · exact exists_1181 he
  · exact exists_1182 he
  · exact exists_1183 he
  · exact exists_1184 he
  · exact exists_1185 he
  · exact exists_1186 he
  · exact exists_1187 he
  · exact exists_1188 he
  · exact exists_1189 he
  · exact exists_1190 he
private theorem exists_block_1191_1210 (n : ℕ) (hlo : 1191 ≤ n) (hhi : n ≤ 1210) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1191 he
  · exact exists_1192 he
  · exact exists_1193 he
  · exact exists_1194 he
  · exact exists_1195 he
  · exact exists_1196 he
  · exact exists_1197 he
  · exact exists_1198 he
  · exact exists_1199 he
  · exact exists_1200 he
  · exact exists_1201 he
  · exact exists_1202 he
  · exact exists_1203 he
  · exact exists_1204 he
  · exact exists_1205 he
  · exact exists_1206 he
  · exact exists_1207 he
  · exact exists_1208 he
  · exact exists_1209 he
  · exact exists_1210 he
private theorem exists_block_1211_1230 (n : ℕ) (hlo : 1211 ≤ n) (hhi : n ≤ 1230) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1211 he
  · exact exists_1212 he
  · exact exists_1213 he
  · exact exists_1214 he
  · exact exists_1215 he
  · exact exists_1216 he
  · exact exists_1217 he
  · exact exists_1218 he
  · exact exists_1219 he
  · exact exists_1220 he
  · exact exists_1221 he
  · exact exists_1222 he
  · exact exists_1223 he
  · exact exists_1224 he
  · exact exists_1225 he
  · exact exists_1226 he
  · exact exists_1227 he
  · exact exists_1228 he
  · exact exists_1229 he
  · exact exists_1230 he
private theorem exists_block_1231_1250 (n : ℕ) (hlo : 1231 ≤ n) (hhi : n ≤ 1250) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1231 he
  · exact exists_1232 he
  · exact exists_1233 he
  · exact exists_1234 he
  · exact exists_1235 he
  · exact exists_1236 he
  · exact exists_1237 he
  · exact exists_1238 he
  · exact exists_1239 he
  · exact exists_1240 he
  · exact exists_1241 he
  · exact exists_1242 he
  · exact exists_1243 he
  · exact exists_1244 he
  · exact exists_1245 he
  · exact exists_1246 he
  · exact exists_1247 he
  · exact exists_1248 he
  · exact exists_1249 he
  · exact exists_1250 he
private theorem exists_block_1251_1270 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1270) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1251 he
  · exact exists_1252 he
  · exact exists_1253 he
  · exact exists_1254 he
  · exact exists_1255 he
  · exact exists_1256 he
  · exact exists_1257 he
  · exact exists_1258 he
  · exact exists_1259 he
  · exact exists_1260 he
  · exact exists_1261 he
  · exact exists_1262 he
  · exact exists_1263 he
  · exact exists_1264 he
  · exact exists_1265 he
  · exact exists_1266 he
  · exact exists_1267 he
  · exact exists_1268 he
  · exact exists_1269 he
  · exact exists_1270 he
private theorem exists_block_1271_1290 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1290) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1271 he
  · exact exists_1272 he
  · exact exists_1273 he
  · exact exists_1274 he
  · exact exists_1275 he
  · exact exists_1276 he
  · exact exists_1277 he
  · exact exists_1278 he
  · exact exists_1279 he
  · exact exists_1280 he
  · exact exists_1281 he
  · exact exists_1282 he
  · exact exists_1283 he
  · exact exists_1284 he
  · exact exists_1285 he
  · exact exists_1286 he
  · exact exists_1287 he
  · exact exists_1288 he
  · exact exists_1289 he
  · exact exists_1290 he
private theorem exists_block_1291_1300 (n : ℕ) (hlo : 1291 ≤ n) (hhi : n ≤ 1300) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1291 he
  · exact exists_1292 he
  · exact exists_1293 he
  · exact exists_1294 he
  · exact exists_1295 he
  · exact exists_1296 he
  · exact exists_1297 he
  · exact exists_1298 he
  · exact exists_1299 he
  · exact exists_1300 he

private theorem exists_of_range (n : ℕ) (hn : 1150 < n) (hN : n ≤ 1300) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  rcases Nat.lt_or_ge n 1171 with h1171 | h1171
  · exact exists_block_1151_1170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1171) he
  rcases Nat.lt_or_ge n 1191 with h1191 | h1191
  · exact exists_block_1171_1190 n h1171 (Nat.lt_succ_iff.mp h1191) he
  rcases Nat.lt_or_ge n 1211 with h1211 | h1211
  · exact exists_block_1191_1210 n h1191 (Nat.lt_succ_iff.mp h1211) he
  rcases Nat.lt_or_ge n 1231 with h1231 | h1231
  · exact exists_block_1211_1230 n h1211 (Nat.lt_succ_iff.mp h1231) he
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact exists_block_1231_1250 n h1231 (Nat.lt_succ_iff.mp h1251) he
  rcases Nat.lt_or_ge n 1271 with h1271 | h1271
  · exact exists_block_1251_1270 n h1251 (Nat.lt_succ_iff.mp h1271) he
  rcases Nat.lt_or_ge n 1291 with h1291 | h1291
  · exact exists_block_1271_1290 n h1271 (Nat.lt_succ_iff.mp h1291) he
  exact exists_block_1291_1300 n h1291 hN he

def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1300 → Even n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → Even n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a037020_R1_H2_R1.H2 := by
  intro h1 h2 n hl he
  rcases Nat.lt_or_ge 1300 n with h | h
  · exact h2 n h he
  · exact h1 n hl h he

end OMA.R_oeis_a037020_R1_H2_R1_H2_R1
