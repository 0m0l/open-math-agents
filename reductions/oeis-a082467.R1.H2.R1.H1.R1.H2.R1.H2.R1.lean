import OMAReductions.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
  Every n with 1173 < n ≤ 1323 satisfies the leftover claim H2 of oeis-a082467.R1.H2.R1.H1.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 1323.
-/

namespace OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_1174 (hp1 : ¬ Nat.Prime 1174) (hp2 : ¬ Nat.Prime (2 * 1174 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1174 :=
  ⟨7, 2341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (hp1 : ¬ Nat.Prime 1175) (hp2 : ¬ Nat.Prime (2 * 1175 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1175 :=
  absurd (by norm_num) hp2
private theorem exists_1176 (hp1 : ¬ Nat.Prime 1176) (hp2 : ¬ Nat.Prime (2 * 1176 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1176 :=
  ⟨5, 2347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (hp1 : ¬ Nat.Prime 1177) (hp2 : ¬ Nat.Prime (2 * 1177 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1177 :=
  absurd (by norm_num) hp2
private theorem exists_1178 (hp1 : ¬ Nat.Prime 1178) (hp2 : ¬ Nat.Prime (2 * 1178 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1178 :=
  ⟨5, 2351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (hp1 : ¬ Nat.Prime 1179) (hp2 : ¬ Nat.Prime (2 * 1179 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1179 :=
  ⟨7, 2351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (hp1 : ¬ Nat.Prime 1180) (hp2 : ¬ Nat.Prime (2 * 1180 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1180 :=
  absurd (by norm_num) hp2
private theorem exists_1181 (hp1 : ¬ Nat.Prime 1181) (hp2 : ¬ Nat.Prime (2 * 1181 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1181 :=
  absurd (by norm_num) hp1
private theorem exists_1182 (hp1 : ¬ Nat.Prime 1182) (hp2 : ¬ Nat.Prime (2 * 1182 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1182 :=
  ⟨7, 2357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (hp1 : ¬ Nat.Prime 1183) (hp2 : ¬ Nat.Prime (2 * 1183 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1183 :=
  ⟨19, 2347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (hp1 : ¬ Nat.Prime 1184) (hp2 : ¬ Nat.Prime (2 * 1184 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1184 :=
  ⟨11, 2357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (hp1 : ¬ Nat.Prime 1185) (hp2 : ¬ Nat.Prime (2 * 1185 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1185 :=
  ⟨13, 2357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 (hp1 : ¬ Nat.Prime 1186) (hp2 : ¬ Nat.Prime (2 * 1186 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1186 :=
  ⟨31, 2341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (hp1 : ¬ Nat.Prime 1187) (hp2 : ¬ Nat.Prime (2 * 1187 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1187 :=
  absurd (by norm_num) hp1
private theorem exists_1188 (hp1 : ¬ Nat.Prime 1188) (hp2 : ¬ Nat.Prime (2 * 1188 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1188 :=
  ⟨5, 2371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (hp1 : ¬ Nat.Prime 1189) (hp2 : ¬ Nat.Prime (2 * 1189 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1189 :=
  ⟨7, 2371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (hp1 : ¬ Nat.Prime 1190) (hp2 : ¬ Nat.Prime (2 * 1190 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1190 :=
  absurd (by norm_num) hp2
private theorem exists_1191 (hp1 : ¬ Nat.Prime 1191) (hp2 : ¬ Nat.Prime (2 * 1191 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1191 :=
  ⟨5, 2377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (hp1 : ¬ Nat.Prime 1192) (hp2 : ¬ Nat.Prime (2 * 1192 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1192 :=
  absurd (by norm_num) hp2
private theorem exists_1193 (hp1 : ¬ Nat.Prime 1193) (hp2 : ¬ Nat.Prime (2 * 1193 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1193 :=
  absurd (by norm_num) hp1
private theorem exists_1194 (hp1 : ¬ Nat.Prime 1194) (hp2 : ¬ Nat.Prime (2 * 1194 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1194 :=
  ⟨5, 2383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (hp1 : ¬ Nat.Prime 1195) (hp2 : ¬ Nat.Prime (2 * 1195 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1195 :=
  ⟨7, 2383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (hp1 : ¬ Nat.Prime 1196) (hp2 : ¬ Nat.Prime (2 * 1196 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1196 :=
  absurd (by norm_num) hp2
private theorem exists_1197 (hp1 : ¬ Nat.Prime 1197) (hp2 : ¬ Nat.Prime (2 * 1197 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1197 :=
  ⟨5, 2389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (hp1 : ¬ Nat.Prime 1198) (hp2 : ¬ Nat.Prime (2 * 1198 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1198 :=
  absurd (by norm_num) hp2
private theorem exists_1199 (hp1 : ¬ Nat.Prime 1199) (hp2 : ¬ Nat.Prime (2 * 1199 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1199 :=
  ⟨5, 2393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (hp1 : ¬ Nat.Prime 1200) (hp2 : ¬ Nat.Prime (2 * 1200 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1200 :=
  ⟨7, 2393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 (hp1 : ¬ Nat.Prime 1201) (hp2 : ¬ Nat.Prime (2 * 1201 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1201 :=
  absurd (by norm_num) hp1
private theorem exists_1202 (hp1 : ¬ Nat.Prime 1202) (hp2 : ¬ Nat.Prime (2 * 1202 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1202 :=
  ⟨5, 2399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (hp1 : ¬ Nat.Prime 1203) (hp2 : ¬ Nat.Prime (2 * 1203 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1203 :=
  ⟨7, 2399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (hp1 : ¬ Nat.Prime 1204) (hp2 : ¬ Nat.Prime (2 * 1204 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1204 :=
  ⟨19, 2389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (hp1 : ¬ Nat.Prime 1205) (hp2 : ¬ Nat.Prime (2 * 1205 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1205 :=
  ⟨11, 2399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 (hp1 : ¬ Nat.Prime 1206) (hp2 : ¬ Nat.Prime (2 * 1206 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1206 :=
  ⟨13, 2399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (hp1 : ¬ Nat.Prime 1207) (hp2 : ¬ Nat.Prime (2 * 1207 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1207 :=
  absurd (by norm_num) hp2
private theorem exists_1208 (hp1 : ¬ Nat.Prime 1208) (hp2 : ¬ Nat.Prime (2 * 1208 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1208 :=
  ⟨5, 2411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (hp1 : ¬ Nat.Prime 1209) (hp2 : ¬ Nat.Prime (2 * 1209 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1209 :=
  ⟨7, 2411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 (hp1 : ¬ Nat.Prime 1210) (hp2 : ¬ Nat.Prime (2 * 1210 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1210 :=
  absurd (by norm_num) hp2
private theorem exists_1211 (hp1 : ¬ Nat.Prime 1211) (hp2 : ¬ Nat.Prime (2 * 1211 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1211 :=
  ⟨5, 2417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (hp1 : ¬ Nat.Prime 1212) (hp2 : ¬ Nat.Prime (2 * 1212 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1212 :=
  ⟨7, 2417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (hp1 : ¬ Nat.Prime 1213) (hp2 : ¬ Nat.Prime (2 * 1213 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1213 :=
  absurd (by norm_num) hp1
private theorem exists_1214 (hp1 : ¬ Nat.Prime 1214) (hp2 : ¬ Nat.Prime (2 * 1214 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1214 :=
  ⟨5, 2423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (hp1 : ¬ Nat.Prime 1215) (hp2 : ¬ Nat.Prime (2 * 1215 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1215 :=
  ⟨7, 2423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 (hp1 : ¬ Nat.Prime 1216) (hp2 : ¬ Nat.Prime (2 * 1216 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1216 :=
  ⟨43, 2389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (hp1 : ¬ Nat.Prime 1217) (hp2 : ¬ Nat.Prime (2 * 1217 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1217 :=
  absurd (by norm_num) hp1
private theorem exists_1218 (hp1 : ¬ Nat.Prime 1218) (hp2 : ¬ Nat.Prime (2 * 1218 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1218 :=
  ⟨13, 2423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (hp1 : ¬ Nat.Prime 1219) (hp2 : ¬ Nat.Prime (2 * 1219 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1219 :=
  ⟨61, 2377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 (hp1 : ¬ Nat.Prime 1220) (hp2 : ¬ Nat.Prime (2 * 1220 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1220 :=
  absurd (by norm_num) hp2
private theorem exists_1221 (hp1 : ¬ Nat.Prime 1221) (hp2 : ¬ Nat.Prime (2 * 1221 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1221 :=
  ⟨5, 2437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 (hp1 : ¬ Nat.Prime 1222) (hp2 : ¬ Nat.Prime (2 * 1222 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1222 :=
  absurd (by norm_num) hp2
private theorem exists_1223 (hp1 : ¬ Nat.Prime 1223) (hp2 : ¬ Nat.Prime (2 * 1223 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1223 :=
  absurd (by norm_num) hp1
private theorem exists_1224 (hp1 : ¬ Nat.Prime 1224) (hp2 : ¬ Nat.Prime (2 * 1224 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1224 :=
  ⟨7, 2441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (hp1 : ¬ Nat.Prime 1225) (hp2 : ¬ Nat.Prime (2 * 1225 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1225 :=
  absurd (by norm_num) hp2
private theorem exists_1226 (hp1 : ¬ Nat.Prime 1226) (hp2 : ¬ Nat.Prime (2 * 1226 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1226 :=
  ⟨5, 2447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (hp1 : ¬ Nat.Prime 1227) (hp2 : ¬ Nat.Prime (2 * 1227 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1227 :=
  ⟨7, 2447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 (hp1 : ¬ Nat.Prime 1228) (hp2 : ¬ Nat.Prime (2 * 1228 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1228 :=
  ⟨19, 2437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (hp1 : ¬ Nat.Prime 1229) (hp2 : ¬ Nat.Prime (2 * 1229 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1229 :=
  absurd (by norm_num) hp1
private theorem exists_1230 (hp1 : ¬ Nat.Prime 1230) (hp2 : ¬ Nat.Prime (2 * 1230 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1230 :=
  ⟨13, 2447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (hp1 : ¬ Nat.Prime 1231) (hp2 : ¬ Nat.Prime (2 * 1231 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1231 :=
  absurd (by norm_num) hp1
private theorem exists_1232 (hp1 : ¬ Nat.Prime 1232) (hp2 : ¬ Nat.Prime (2 * 1232 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1232 :=
  ⟨5, 2459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (hp1 : ¬ Nat.Prime 1233) (hp2 : ¬ Nat.Prime (2 * 1233 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1233 :=
  ⟨7, 2459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 (hp1 : ¬ Nat.Prime 1234) (hp2 : ¬ Nat.Prime (2 * 1234 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1234 :=
  ⟨31, 2437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (hp1 : ¬ Nat.Prime 1235) (hp2 : ¬ Nat.Prime (2 * 1235 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1235 :=
  absurd (by norm_num) hp2
private theorem exists_1236 (hp1 : ¬ Nat.Prime 1236) (hp2 : ¬ Nat.Prime (2 * 1236 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1236 :=
  ⟨5, 2467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (hp1 : ¬ Nat.Prime 1237) (hp2 : ¬ Nat.Prime (2 * 1237 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1237 :=
  absurd (by norm_num) hp1
private theorem exists_1238 (hp1 : ¬ Nat.Prime 1238) (hp2 : ¬ Nat.Prime (2 * 1238 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1238 :=
  absurd (by norm_num) hp2
private theorem exists_1239 (hp1 : ¬ Nat.Prime 1239) (hp2 : ¬ Nat.Prime (2 * 1239 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1239 :=
  ⟨5, 2473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 (hp1 : ¬ Nat.Prime 1240) (hp2 : ¬ Nat.Prime (2 * 1240 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1240 :=
  absurd (by norm_num) hp2
private theorem exists_1241 (hp1 : ¬ Nat.Prime 1241) (hp2 : ¬ Nat.Prime (2 * 1241 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1241 :=
  ⟨5, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (hp1 : ¬ Nat.Prime 1242) (hp2 : ¬ Nat.Prime (2 * 1242 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1242 :=
  ⟨7, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (hp1 : ¬ Nat.Prime 1243) (hp2 : ¬ Nat.Prime (2 * 1243 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1243 :=
  ⟨13, 2473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 (hp1 : ¬ Nat.Prime 1244) (hp2 : ¬ Nat.Prime (2 * 1244 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1244 :=
  ⟨11, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (hp1 : ¬ Nat.Prime 1245) (hp2 : ¬ Nat.Prime (2 * 1245 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1245 :=
  ⟨13, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 (hp1 : ¬ Nat.Prime 1246) (hp2 : ¬ Nat.Prime (2 * 1246 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1246 :=
  ⟨19, 2473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (hp1 : ¬ Nat.Prime 1247) (hp2 : ¬ Nat.Prime (2 * 1247 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1247 :=
  ⟨17, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 (hp1 : ¬ Nat.Prime 1248) (hp2 : ¬ Nat.Prime (2 * 1248 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1248 :=
  ⟨19, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (hp1 : ¬ Nat.Prime 1249) (hp2 : ¬ Nat.Prime (2 * 1249 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1249 :=
  absurd (by norm_num) hp1
private theorem exists_1250 (hp1 : ¬ Nat.Prime 1250) (hp2 : ¬ Nat.Prime (2 * 1250 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1250 :=
  ⟨23, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 (hp1 : ¬ Nat.Prime 1251) (hp2 : ¬ Nat.Prime (2 * 1251 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1251 :=
  ⟨29, 2473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (hp1 : ¬ Nat.Prime 1252) (hp2 : ¬ Nat.Prime (2 * 1252 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1252 :=
  ⟨31, 2473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (hp1 : ¬ Nat.Prime 1253) (hp2 : ¬ Nat.Prime (2 * 1253 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1253 :=
  absurd (by norm_num) hp2
private theorem exists_1254 (hp1 : ¬ Nat.Prime 1254) (hp2 : ¬ Nat.Prime (2 * 1254 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1254 :=
  ⟨5, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (hp1 : ¬ Nat.Prime 1255) (hp2 : ¬ Nat.Prime (2 * 1255 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1255 :=
  ⟨7, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 (hp1 : ¬ Nat.Prime 1256) (hp2 : ¬ Nat.Prime (2 * 1256 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1256 :=
  ⟨53, 2459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (hp1 : ¬ Nat.Prime 1257) (hp2 : ¬ Nat.Prime (2 * 1257 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1257 :=
  ⟨11, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 (hp1 : ¬ Nat.Prime 1258) (hp2 : ¬ Nat.Prime (2 * 1258 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1258 :=
  ⟨13, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (hp1 : ¬ Nat.Prime 1259) (hp2 : ¬ Nat.Prime (2 * 1259 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1259 :=
  absurd (by norm_num) hp1
private theorem exists_1260 (hp1 : ¬ Nat.Prime 1260) (hp2 : ¬ Nat.Prime (2 * 1260 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1260 :=
  ⟨17, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (hp1 : ¬ Nat.Prime 1261) (hp2 : ¬ Nat.Prime (2 * 1261 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1261 :=
  ⟨19, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (hp1 : ¬ Nat.Prime 1262) (hp2 : ¬ Nat.Prime (2 * 1262 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1262 :=
  absurd (by norm_num) hp2
private theorem exists_1263 (hp1 : ¬ Nat.Prime 1263) (hp2 : ¬ Nat.Prime (2 * 1263 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1263 :=
  ⟨5, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (hp1 : ¬ Nat.Prime 1264) (hp2 : ¬ Nat.Prime (2 * 1264 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1264 :=
  ⟨7, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 (hp1 : ¬ Nat.Prime 1265) (hp2 : ¬ Nat.Prime (2 * 1265 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1265 :=
  ⟨53, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 (hp1 : ¬ Nat.Prime 1266) (hp2 : ¬ Nat.Prime (2 * 1266 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1266 :=
  ⟨11, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (hp1 : ¬ Nat.Prime 1267) (hp2 : ¬ Nat.Prime (2 * 1267 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1267 :=
  absurd (by norm_num) hp2
private theorem exists_1268 (hp1 : ¬ Nat.Prime 1268) (hp2 : ¬ Nat.Prime (2 * 1268 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1268 :=
  ⟨5, 2531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (hp1 : ¬ Nat.Prime 1269) (hp2 : ¬ Nat.Prime (2 * 1269 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1269 :=
  ⟨7, 2531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (hp1 : ¬ Nat.Prime 1270) (hp2 : ¬ Nat.Prime (2 * 1270 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1270 :=
  ⟨19, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (hp1 : ¬ Nat.Prime 1271) (hp2 : ¬ Nat.Prime (2 * 1271 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1271 :=
  absurd (by norm_num) hp2
private theorem exists_1272 (hp1 : ¬ Nat.Prime 1272) (hp2 : ¬ Nat.Prime (2 * 1272 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1272 :=
  ⟨5, 2539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (hp1 : ¬ Nat.Prime 1273) (hp2 : ¬ Nat.Prime (2 * 1273 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1273 :=
  absurd (by norm_num) hp2
private theorem exists_1274 (hp1 : ¬ Nat.Prime 1274) (hp2 : ¬ Nat.Prime (2 * 1274 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1274 :=
  ⟨5, 2543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (hp1 : ¬ Nat.Prime 1275) (hp2 : ¬ Nat.Prime (2 * 1275 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1275 :=
  ⟨7, 2543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (hp1 : ¬ Nat.Prime 1276) (hp2 : ¬ Nat.Prime (2 * 1276 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1276 :=
  absurd (by norm_num) hp2
private theorem exists_1277 (hp1 : ¬ Nat.Prime 1277) (hp2 : ¬ Nat.Prime (2 * 1277 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1277 :=
  absurd (by norm_num) hp1
private theorem exists_1278 (hp1 : ¬ Nat.Prime 1278) (hp2 : ¬ Nat.Prime (2 * 1278 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1278 :=
  ⟨5, 2551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (hp1 : ¬ Nat.Prime 1279) (hp2 : ¬ Nat.Prime (2 * 1279 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1279 :=
  absurd (by norm_num) hp1
private theorem exists_1280 (hp1 : ¬ Nat.Prime 1280) (hp2 : ¬ Nat.Prime (2 * 1280 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1280 :=
  absurd (by norm_num) hp2
private theorem exists_1281 (hp1 : ¬ Nat.Prime 1281) (hp2 : ¬ Nat.Prime (2 * 1281 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1281 :=
  ⟨5, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (hp1 : ¬ Nat.Prime 1282) (hp2 : ¬ Nat.Prime (2 * 1282 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1282 :=
  ⟨7, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 (hp1 : ¬ Nat.Prime 1283) (hp2 : ¬ Nat.Prime (2 * 1283 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1283 :=
  absurd (by norm_num) hp1
private theorem exists_1284 (hp1 : ¬ Nat.Prime 1284) (hp2 : ¬ Nat.Prime (2 * 1284 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1284 :=
  ⟨11, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (hp1 : ¬ Nat.Prime 1285) (hp2 : ¬ Nat.Prime (2 * 1285 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1285 :=
  ⟨13, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (hp1 : ¬ Nat.Prime 1286) (hp2 : ¬ Nat.Prime (2 * 1286 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1286 :=
  ⟨23, 2549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (hp1 : ¬ Nat.Prime 1287) (hp2 : ¬ Nat.Prime (2 * 1287 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1287 :=
  ⟨17, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (hp1 : ¬ Nat.Prime 1288) (hp2 : ¬ Nat.Prime (2 * 1288 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1288 :=
  ⟨19, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (hp1 : ¬ Nat.Prime 1289) (hp2 : ¬ Nat.Prime (2 * 1289 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1289 :=
  absurd (by norm_num) hp1
private theorem exists_1290 (hp1 : ¬ Nat.Prime 1290) (hp2 : ¬ Nat.Prime (2 * 1290 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1290 :=
  ⟨23, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (hp1 : ¬ Nat.Prime 1291) (hp2 : ¬ Nat.Prime (2 * 1291 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1291 :=
  absurd (by norm_num) hp1
private theorem exists_1292 (hp1 : ¬ Nat.Prime 1292) (hp2 : ¬ Nat.Prime (2 * 1292 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1292 :=
  ⟨5, 2579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (hp1 : ¬ Nat.Prime 1293) (hp2 : ¬ Nat.Prime (2 * 1293 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1293 :=
  ⟨7, 2579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (hp1 : ¬ Nat.Prime 1294) (hp2 : ¬ Nat.Prime (2 * 1294 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1294 :=
  ⟨31, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (hp1 : ¬ Nat.Prime 1295) (hp2 : ¬ Nat.Prime (2 * 1295 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1295 :=
  ⟨11, 2579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (hp1 : ¬ Nat.Prime 1296) (hp2 : ¬ Nat.Prime (2 * 1296 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1296 :=
  ⟨13, 2579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (hp1 : ¬ Nat.Prime 1297) (hp2 : ¬ Nat.Prime (2 * 1297 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1297 :=
  absurd (by norm_num) hp1
private theorem exists_1298 (hp1 : ¬ Nat.Prime 1298) (hp2 : ¬ Nat.Prime (2 * 1298 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1298 :=
  absurd (by norm_num) hp2
private theorem exists_1299 (hp1 : ¬ Nat.Prime 1299) (hp2 : ¬ Nat.Prime (2 * 1299 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1299 :=
  ⟨5, 2593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (hp1 : ¬ Nat.Prime 1300) (hp2 : ¬ Nat.Prime (2 * 1300 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1300 :=
  ⟨7, 2593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (hp1 : ¬ Nat.Prime 1301) (hp2 : ¬ Nat.Prime (2 * 1301 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1301 :=
  absurd (by norm_num) hp1
private theorem exists_1302 (hp1 : ¬ Nat.Prime 1302) (hp2 : ¬ Nat.Prime (2 * 1302 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1302 :=
  ⟨11, 2593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 (hp1 : ¬ Nat.Prime 1303) (hp2 : ¬ Nat.Prime (2 * 1303 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1303 :=
  absurd (by norm_num) hp1
private theorem exists_1304 (hp1 : ¬ Nat.Prime 1304) (hp2 : ¬ Nat.Prime (2 * 1304 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1304 :=
  ⟨17, 2591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (hp1 : ¬ Nat.Prime 1305) (hp2 : ¬ Nat.Prime (2 * 1305 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1305 :=
  ⟨17, 2593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 (hp1 : ¬ Nat.Prime 1306) (hp2 : ¬ Nat.Prime (2 * 1306 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1306 :=
  absurd (by norm_num) hp2
private theorem exists_1307 (hp1 : ¬ Nat.Prime 1307) (hp2 : ¬ Nat.Prime (2 * 1307 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1307 :=
  absurd (by norm_num) hp1
private theorem exists_1308 (hp1 : ¬ Nat.Prime 1308) (hp2 : ¬ Nat.Prime (2 * 1308 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1308 :=
  ⟨7, 2609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (hp1 : ¬ Nat.Prime 1309) (hp2 : ¬ Nat.Prime (2 * 1309 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1309 :=
  ⟨61, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 (hp1 : ¬ Nat.Prime 1310) (hp2 : ¬ Nat.Prime (2 * 1310 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1310 :=
  absurd (by norm_num) hp2
private theorem exists_1311 (hp1 : ¬ Nat.Prime 1311) (hp2 : ¬ Nat.Prime (2 * 1311 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1311 :=
  ⟨5, 2617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (hp1 : ¬ Nat.Prime 1312) (hp2 : ¬ Nat.Prime (2 * 1312 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1312 :=
  absurd (by norm_num) hp2
private theorem exists_1313 (hp1 : ¬ Nat.Prime 1313) (hp2 : ¬ Nat.Prime (2 * 1313 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1313 :=
  ⟨5, 2621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (hp1 : ¬ Nat.Prime 1314) (hp2 : ¬ Nat.Prime (2 * 1314 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1314 :=
  ⟨7, 2621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (hp1 : ¬ Nat.Prime 1315) (hp2 : ¬ Nat.Prime (2 * 1315 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1315 :=
  ⟨13, 2617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (hp1 : ¬ Nat.Prime 1316) (hp2 : ¬ Nat.Prime (2 * 1316 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1316 :=
  ⟨11, 2621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (hp1 : ¬ Nat.Prime 1317) (hp2 : ¬ Nat.Prime (2 * 1317 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1317 :=
  ⟨13, 2621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (hp1 : ¬ Nat.Prime 1318) (hp2 : ¬ Nat.Prime (2 * 1318 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1318 :=
  absurd (by norm_num) hp2
private theorem exists_1319 (hp1 : ¬ Nat.Prime 1319) (hp2 : ¬ Nat.Prime (2 * 1319 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1319 :=
  absurd (by norm_num) hp1
private theorem exists_1320 (hp1 : ¬ Nat.Prime 1320) (hp2 : ¬ Nat.Prime (2 * 1320 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1320 :=
  ⟨7, 2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (hp1 : ¬ Nat.Prime 1321) (hp2 : ¬ Nat.Prime (2 * 1321 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1321 :=
  absurd (by norm_num) hp1
private theorem exists_1322 (hp1 : ¬ Nat.Prime 1322) (hp2 : ¬ Nat.Prime (2 * 1322 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1322 :=
  ⟨11, 2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (hp1 : ¬ Nat.Prime 1323) (hp2 : ¬ Nat.Prime (2 * 1323 - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1323 :=
  ⟨13, 2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1174_1193 (n : ℕ) (hlo : 1174 ≤ n) (hhi : n ≤ 1193) (hp1 : ¬ Nat.Prime n) (hp2 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1174 hp1 hp2
  · exact exists_1175 hp1 hp2
  · exact exists_1176 hp1 hp2
  · exact exists_1177 hp1 hp2
  · exact exists_1178 hp1 hp2
  · exact exists_1179 hp1 hp2
  · exact exists_1180 hp1 hp2
  · exact exists_1181 hp1 hp2
  · exact exists_1182 hp1 hp2
  · exact exists_1183 hp1 hp2
  · exact exists_1184 hp1 hp2
  · exact exists_1185 hp1 hp2
  · exact exists_1186 hp1 hp2
  · exact exists_1187 hp1 hp2
  · exact exists_1188 hp1 hp2
  · exact exists_1189 hp1 hp2
  · exact exists_1190 hp1 hp2
  · exact exists_1191 hp1 hp2
  · exact exists_1192 hp1 hp2
  · exact exists_1193 hp1 hp2
private theorem exists_block_1194_1213 (n : ℕ) (hlo : 1194 ≤ n) (hhi : n ≤ 1213) (hp1 : ¬ Nat.Prime n) (hp2 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1194 hp1 hp2
  · exact exists_1195 hp1 hp2
  · exact exists_1196 hp1 hp2
  · exact exists_1197 hp1 hp2
  · exact exists_1198 hp1 hp2
  · exact exists_1199 hp1 hp2
  · exact exists_1200 hp1 hp2
  · exact exists_1201 hp1 hp2
  · exact exists_1202 hp1 hp2
  · exact exists_1203 hp1 hp2
  · exact exists_1204 hp1 hp2
  · exact exists_1205 hp1 hp2
  · exact exists_1206 hp1 hp2
  · exact exists_1207 hp1 hp2
  · exact exists_1208 hp1 hp2
  · exact exists_1209 hp1 hp2
  · exact exists_1210 hp1 hp2
  · exact exists_1211 hp1 hp2
  · exact exists_1212 hp1 hp2
  · exact exists_1213 hp1 hp2
private theorem exists_block_1214_1233 (n : ℕ) (hlo : 1214 ≤ n) (hhi : n ≤ 1233) (hp1 : ¬ Nat.Prime n) (hp2 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1214 hp1 hp2
  · exact exists_1215 hp1 hp2
  · exact exists_1216 hp1 hp2
  · exact exists_1217 hp1 hp2
  · exact exists_1218 hp1 hp2
  · exact exists_1219 hp1 hp2
  · exact exists_1220 hp1 hp2
  · exact exists_1221 hp1 hp2
  · exact exists_1222 hp1 hp2
  · exact exists_1223 hp1 hp2
  · exact exists_1224 hp1 hp2
  · exact exists_1225 hp1 hp2
  · exact exists_1226 hp1 hp2
  · exact exists_1227 hp1 hp2
  · exact exists_1228 hp1 hp2
  · exact exists_1229 hp1 hp2
  · exact exists_1230 hp1 hp2
  · exact exists_1231 hp1 hp2
  · exact exists_1232 hp1 hp2
  · exact exists_1233 hp1 hp2
private theorem exists_block_1234_1253 (n : ℕ) (hlo : 1234 ≤ n) (hhi : n ≤ 1253) (hp1 : ¬ Nat.Prime n) (hp2 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1234 hp1 hp2
  · exact exists_1235 hp1 hp2
  · exact exists_1236 hp1 hp2
  · exact exists_1237 hp1 hp2
  · exact exists_1238 hp1 hp2
  · exact exists_1239 hp1 hp2
  · exact exists_1240 hp1 hp2
  · exact exists_1241 hp1 hp2
  · exact exists_1242 hp1 hp2
  · exact exists_1243 hp1 hp2
  · exact exists_1244 hp1 hp2
  · exact exists_1245 hp1 hp2
  · exact exists_1246 hp1 hp2
  · exact exists_1247 hp1 hp2
  · exact exists_1248 hp1 hp2
  · exact exists_1249 hp1 hp2
  · exact exists_1250 hp1 hp2
  · exact exists_1251 hp1 hp2
  · exact exists_1252 hp1 hp2
  · exact exists_1253 hp1 hp2
private theorem exists_block_1254_1273 (n : ℕ) (hlo : 1254 ≤ n) (hhi : n ≤ 1273) (hp1 : ¬ Nat.Prime n) (hp2 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1254 hp1 hp2
  · exact exists_1255 hp1 hp2
  · exact exists_1256 hp1 hp2
  · exact exists_1257 hp1 hp2
  · exact exists_1258 hp1 hp2
  · exact exists_1259 hp1 hp2
  · exact exists_1260 hp1 hp2
  · exact exists_1261 hp1 hp2
  · exact exists_1262 hp1 hp2
  · exact exists_1263 hp1 hp2
  · exact exists_1264 hp1 hp2
  · exact exists_1265 hp1 hp2
  · exact exists_1266 hp1 hp2
  · exact exists_1267 hp1 hp2
  · exact exists_1268 hp1 hp2
  · exact exists_1269 hp1 hp2
  · exact exists_1270 hp1 hp2
  · exact exists_1271 hp1 hp2
  · exact exists_1272 hp1 hp2
  · exact exists_1273 hp1 hp2
private theorem exists_block_1274_1293 (n : ℕ) (hlo : 1274 ≤ n) (hhi : n ≤ 1293) (hp1 : ¬ Nat.Prime n) (hp2 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1274 hp1 hp2
  · exact exists_1275 hp1 hp2
  · exact exists_1276 hp1 hp2
  · exact exists_1277 hp1 hp2
  · exact exists_1278 hp1 hp2
  · exact exists_1279 hp1 hp2
  · exact exists_1280 hp1 hp2
  · exact exists_1281 hp1 hp2
  · exact exists_1282 hp1 hp2
  · exact exists_1283 hp1 hp2
  · exact exists_1284 hp1 hp2
  · exact exists_1285 hp1 hp2
  · exact exists_1286 hp1 hp2
  · exact exists_1287 hp1 hp2
  · exact exists_1288 hp1 hp2
  · exact exists_1289 hp1 hp2
  · exact exists_1290 hp1 hp2
  · exact exists_1291 hp1 hp2
  · exact exists_1292 hp1 hp2
  · exact exists_1293 hp1 hp2
private theorem exists_block_1294_1313 (n : ℕ) (hlo : 1294 ≤ n) (hhi : n ≤ 1313) (hp1 : ¬ Nat.Prime n) (hp2 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1294 hp1 hp2
  · exact exists_1295 hp1 hp2
  · exact exists_1296 hp1 hp2
  · exact exists_1297 hp1 hp2
  · exact exists_1298 hp1 hp2
  · exact exists_1299 hp1 hp2
  · exact exists_1300 hp1 hp2
  · exact exists_1301 hp1 hp2
  · exact exists_1302 hp1 hp2
  · exact exists_1303 hp1 hp2
  · exact exists_1304 hp1 hp2
  · exact exists_1305 hp1 hp2
  · exact exists_1306 hp1 hp2
  · exact exists_1307 hp1 hp2
  · exact exists_1308 hp1 hp2
  · exact exists_1309 hp1 hp2
  · exact exists_1310 hp1 hp2
  · exact exists_1311 hp1 hp2
  · exact exists_1312 hp1 hp2
  · exact exists_1313 hp1 hp2
private theorem exists_block_1314_1323 (n : ℕ) (hlo : 1314 ≤ n) (hhi : n ≤ 1323) (hp1 : ¬ Nat.Prime n) (hp2 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1314 hp1 hp2
  · exact exists_1315 hp1 hp2
  · exact exists_1316 hp1 hp2
  · exact exists_1317 hp1 hp2
  · exact exists_1318 hp1 hp2
  · exact exists_1319 hp1 hp2
  · exact exists_1320 hp1 hp2
  · exact exists_1321 hp1 hp2
  · exact exists_1322 hp1 hp2
  · exact exists_1323 hp1 hp2

private theorem exists_of_range (n : ℕ) (hn : 1173 < n) (hN : n ≤ 1323) (hp1 : ¬ Nat.Prime n) (hp2 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  rcases Nat.lt_or_ge n 1194 with h1194 | h1194
  · exact exists_block_1174_1193 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1194) hp1 hp2
  rcases Nat.lt_or_ge n 1214 with h1214 | h1214
  · exact exists_block_1194_1213 n h1194 (Nat.lt_succ_iff.mp h1214) hp1 hp2
  rcases Nat.lt_or_ge n 1234 with h1234 | h1234
  · exact exists_block_1214_1233 n h1214 (Nat.lt_succ_iff.mp h1234) hp1 hp2
  rcases Nat.lt_or_ge n 1254 with h1254 | h1254
  · exact exists_block_1234_1253 n h1234 (Nat.lt_succ_iff.mp h1254) hp1 hp2
  rcases Nat.lt_or_ge n 1274 with h1274 | h1274
  · exact exists_block_1254_1273 n h1254 (Nat.lt_succ_iff.mp h1274) hp1 hp2
  rcases Nat.lt_or_ge n 1294 with h1294 | h1294
  · exact exists_block_1274_1293 n h1274 (Nat.lt_succ_iff.mp h1294) hp1 hp2
  rcases Nat.lt_or_ge n 1314 with h1314 | h1314
  · exact exists_block_1294_1313 n h1294 (Nat.lt_succ_iff.mp h1314) hp1 hp2
  exact exists_block_1314_1323 n h1314 hN hp1 hp2

def H1 : Prop :=
  ∀ n : ℕ, 1173 < n → n ≤ 1323 → ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 1323 < n → ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp2
  exact exists_of_range n hn hN hp1 hp2

theorem main : H1 → H2 → OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp1 hp2
  rcases Nat.lt_or_ge 1323 n with h | h
  · exact h2 n h hp1 hp2
  · exact h1 n hn h hp1 hp2

end OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1_H2_R1
