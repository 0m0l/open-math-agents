import OMAReductions.R_oeis_a306400_R1_H2_R1
import Mathlib

/-
  Every p with 1150 < p ≤ 1300 satisfies the leftover claim of oeis-a306400.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (1000 < p ≤ 1150).
  The leftover is every p > 1300.
-/

namespace OMA.R_oeis_a306400_R1_H2_R1_H2_R1

private theorem exists_1151 (hp : Nat.Prime 1151) (hm : 1151 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1151 + q ^ 2 - 1) ∧ Nat.Prime (1151 + q ^ 2 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hp : Nat.Prime 1152) (hm : 1152 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1152 + q ^ 2 - 1) ∧ Nat.Prime (1152 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1153 (hp : Nat.Prime 1153) (hm : 1153 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1153 + q ^ 2 - 1) ∧ Nat.Prime (1153 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1154 (hp : Nat.Prime 1154) (hm : 1154 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1154 + q ^ 2 - 1) ∧ Nat.Prime (1154 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1155 (hp : Nat.Prime 1155) (hm : 1155 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1155 + q ^ 2 - 1) ∧ Nat.Prime (1155 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1156 (hp : Nat.Prime 1156) (hm : 1156 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1156 + q ^ 2 - 1) ∧ Nat.Prime (1156 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1157 (hp : Nat.Prime 1157) (hm : 1157 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1157 + q ^ 2 - 1) ∧ Nat.Prime (1157 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1158 (hp : Nat.Prime 1158) (hm : 1158 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1158 + q ^ 2 - 1) ∧ Nat.Prime (1158 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1159 (hp : Nat.Prime 1159) (hm : 1159 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1159 + q ^ 2 - 1) ∧ Nat.Prime (1159 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1160 (hp : Nat.Prime 1160) (hm : 1160 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1160 + q ^ 2 - 1) ∧ Nat.Prime (1160 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1161 (hp : Nat.Prime 1161) (hm : 1161 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1161 + q ^ 2 - 1) ∧ Nat.Prime (1161 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1162 (hp : Nat.Prime 1162) (hm : 1162 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1162 + q ^ 2 - 1) ∧ Nat.Prime (1162 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1163 (hp : Nat.Prime 1163) (hm : 1163 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1163 + q ^ 2 - 1) ∧ Nat.Prime (1163 + q ^ 2 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hp : Nat.Prime 1164) (hm : 1164 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1164 + q ^ 2 - 1) ∧ Nat.Prime (1164 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1165 (hp : Nat.Prime 1165) (hm : 1165 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1165 + q ^ 2 - 1) ∧ Nat.Prime (1165 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1166 (hp : Nat.Prime 1166) (hm : 1166 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1166 + q ^ 2 - 1) ∧ Nat.Prime (1166 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1167 (hp : Nat.Prime 1167) (hm : 1167 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1167 + q ^ 2 - 1) ∧ Nat.Prime (1167 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1168 (hp : Nat.Prime 1168) (hm : 1168 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1168 + q ^ 2 - 1) ∧ Nat.Prime (1168 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1169 (hp : Nat.Prime 1169) (hm : 1169 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1169 + q ^ 2 - 1) ∧ Nat.Prime (1169 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1170 (hp : Nat.Prime 1170) (hm : 1170 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1170 + q ^ 2 - 1) ∧ Nat.Prime (1170 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1171 (hp : Nat.Prime 1171) (hm : 1171 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1171 + q ^ 2 - 1) ∧ Nat.Prime (1171 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1172 (hp : Nat.Prime 1172) (hm : 1172 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1172 + q ^ 2 - 1) ∧ Nat.Prime (1172 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1173 (hp : Nat.Prime 1173) (hm : 1173 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1173 + q ^ 2 - 1) ∧ Nat.Prime (1173 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1174 (hp : Nat.Prime 1174) (hm : 1174 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1174 + q ^ 2 - 1) ∧ Nat.Prime (1174 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1175 (hp : Nat.Prime 1175) (hm : 1175 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1175 + q ^ 2 - 1) ∧ Nat.Prime (1175 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1176 (hp : Nat.Prime 1176) (hm : 1176 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1176 + q ^ 2 - 1) ∧ Nat.Prime (1176 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1177 (hp : Nat.Prime 1177) (hm : 1177 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1177 + q ^ 2 - 1) ∧ Nat.Prime (1177 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1178 (hp : Nat.Prime 1178) (hm : 1178 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1178 + q ^ 2 - 1) ∧ Nat.Prime (1178 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1179 (hp : Nat.Prime 1179) (hm : 1179 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1179 + q ^ 2 - 1) ∧ Nat.Prime (1179 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1180 (hp : Nat.Prime 1180) (hm : 1180 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1180 + q ^ 2 - 1) ∧ Nat.Prime (1180 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1181 (hp : Nat.Prime 1181) (hm : 1181 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1181 + q ^ 2 - 1) ∧ Nat.Prime (1181 + q ^ 2 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hp : Nat.Prime 1182) (hm : 1182 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1182 + q ^ 2 - 1) ∧ Nat.Prime (1182 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1183 (hp : Nat.Prime 1183) (hm : 1183 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1183 + q ^ 2 - 1) ∧ Nat.Prime (1183 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1184 (hp : Nat.Prime 1184) (hm : 1184 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1184 + q ^ 2 - 1) ∧ Nat.Prime (1184 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1185 (hp : Nat.Prime 1185) (hm : 1185 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1185 + q ^ 2 - 1) ∧ Nat.Prime (1185 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1186 (hp : Nat.Prime 1186) (hm : 1186 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1186 + q ^ 2 - 1) ∧ Nat.Prime (1186 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1187 (hp : Nat.Prime 1187) (hm : 1187 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1187 + q ^ 2 - 1) ∧ Nat.Prime (1187 + q ^ 2 + 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (hp : Nat.Prime 1188) (hm : 1188 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1188 + q ^ 2 - 1) ∧ Nat.Prime (1188 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1189 (hp : Nat.Prime 1189) (hm : 1189 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1189 + q ^ 2 - 1) ∧ Nat.Prime (1189 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1190 (hp : Nat.Prime 1190) (hm : 1190 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1190 + q ^ 2 - 1) ∧ Nat.Prime (1190 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1191 (hp : Nat.Prime 1191) (hm : 1191 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1191 + q ^ 2 - 1) ∧ Nat.Prime (1191 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1192 (hp : Nat.Prime 1192) (hm : 1192 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1192 + q ^ 2 - 1) ∧ Nat.Prime (1192 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1193 (hp : Nat.Prime 1193) (hm : 1193 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1193 + q ^ 2 - 1) ∧ Nat.Prime (1193 + q ^ 2 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hp : Nat.Prime 1194) (hm : 1194 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1194 + q ^ 2 - 1) ∧ Nat.Prime (1194 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1195 (hp : Nat.Prime 1195) (hm : 1195 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1195 + q ^ 2 - 1) ∧ Nat.Prime (1195 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1196 (hp : Nat.Prime 1196) (hm : 1196 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1196 + q ^ 2 - 1) ∧ Nat.Prime (1196 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1197 (hp : Nat.Prime 1197) (hm : 1197 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1197 + q ^ 2 - 1) ∧ Nat.Prime (1197 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1198 (hp : Nat.Prime 1198) (hm : 1198 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1198 + q ^ 2 - 1) ∧ Nat.Prime (1198 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1199 (hp : Nat.Prime 1199) (hm : 1199 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1199 + q ^ 2 - 1) ∧ Nat.Prime (1199 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1200 (hp : Nat.Prime 1200) (hm : 1200 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1200 + q ^ 2 - 1) ∧ Nat.Prime (1200 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1201 (hp : Nat.Prime 1201) (hm : 1201 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1201 + q ^ 2 - 1) ∧ Nat.Prime (1201 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1202 (hp : Nat.Prime 1202) (hm : 1202 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1202 + q ^ 2 - 1) ∧ Nat.Prime (1202 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1203 (hp : Nat.Prime 1203) (hm : 1203 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1203 + q ^ 2 - 1) ∧ Nat.Prime (1203 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1204 (hp : Nat.Prime 1204) (hm : 1204 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1204 + q ^ 2 - 1) ∧ Nat.Prime (1204 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1205 (hp : Nat.Prime 1205) (hm : 1205 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1205 + q ^ 2 - 1) ∧ Nat.Prime (1205 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1206 (hp : Nat.Prime 1206) (hm : 1206 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1206 + q ^ 2 - 1) ∧ Nat.Prime (1206 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1207 (hp : Nat.Prime 1207) (hm : 1207 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1207 + q ^ 2 - 1) ∧ Nat.Prime (1207 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1208 (hp : Nat.Prime 1208) (hm : 1208 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1208 + q ^ 2 - 1) ∧ Nat.Prime (1208 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1209 (hp : Nat.Prime 1209) (hm : 1209 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1209 + q ^ 2 - 1) ∧ Nat.Prime (1209 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1210 (hp : Nat.Prime 1210) (hm : 1210 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1210 + q ^ 2 - 1) ∧ Nat.Prime (1210 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1211 (hp : Nat.Prime 1211) (hm : 1211 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1211 + q ^ 2 - 1) ∧ Nat.Prime (1211 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1212 (hp : Nat.Prime 1212) (hm : 1212 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1212 + q ^ 2 - 1) ∧ Nat.Prime (1212 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1213 (hp : Nat.Prime 1213) (hm : 1213 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1213 + q ^ 2 - 1) ∧ Nat.Prime (1213 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1214 (hp : Nat.Prime 1214) (hm : 1214 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1214 + q ^ 2 - 1) ∧ Nat.Prime (1214 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1215 (hp : Nat.Prime 1215) (hm : 1215 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1215 + q ^ 2 - 1) ∧ Nat.Prime (1215 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1216 (hp : Nat.Prime 1216) (hm : 1216 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1216 + q ^ 2 - 1) ∧ Nat.Prime (1216 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1217 (hp : Nat.Prime 1217) (hm : 1217 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1217 + q ^ 2 - 1) ∧ Nat.Prime (1217 + q ^ 2 + 1) :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (hp : Nat.Prime 1218) (hm : 1218 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1218 + q ^ 2 - 1) ∧ Nat.Prime (1218 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1219 (hp : Nat.Prime 1219) (hm : 1219 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1219 + q ^ 2 - 1) ∧ Nat.Prime (1219 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1220 (hp : Nat.Prime 1220) (hm : 1220 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1220 + q ^ 2 - 1) ∧ Nat.Prime (1220 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1221 (hp : Nat.Prime 1221) (hm : 1221 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1221 + q ^ 2 - 1) ∧ Nat.Prime (1221 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1222 (hp : Nat.Prime 1222) (hm : 1222 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1222 + q ^ 2 - 1) ∧ Nat.Prime (1222 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1223 (hp : Nat.Prime 1223) (hm : 1223 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1223 + q ^ 2 - 1) ∧ Nat.Prime (1223 + q ^ 2 + 1) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hp : Nat.Prime 1224) (hm : 1224 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1224 + q ^ 2 - 1) ∧ Nat.Prime (1224 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1225 (hp : Nat.Prime 1225) (hm : 1225 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1225 + q ^ 2 - 1) ∧ Nat.Prime (1225 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1226 (hp : Nat.Prime 1226) (hm : 1226 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1226 + q ^ 2 - 1) ∧ Nat.Prime (1226 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1227 (hp : Nat.Prime 1227) (hm : 1227 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1227 + q ^ 2 - 1) ∧ Nat.Prime (1227 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1228 (hp : Nat.Prime 1228) (hm : 1228 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1228 + q ^ 2 - 1) ∧ Nat.Prime (1228 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1229 (hp : Nat.Prime 1229) (hm : 1229 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1229 + q ^ 2 - 1) ∧ Nat.Prime (1229 + q ^ 2 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hp : Nat.Prime 1230) (hm : 1230 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1230 + q ^ 2 - 1) ∧ Nat.Prime (1230 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1231 (hp : Nat.Prime 1231) (hm : 1231 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1231 + q ^ 2 - 1) ∧ Nat.Prime (1231 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1232 (hp : Nat.Prime 1232) (hm : 1232 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1232 + q ^ 2 - 1) ∧ Nat.Prime (1232 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1233 (hp : Nat.Prime 1233) (hm : 1233 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1233 + q ^ 2 - 1) ∧ Nat.Prime (1233 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1234 (hp : Nat.Prime 1234) (hm : 1234 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1234 + q ^ 2 - 1) ∧ Nat.Prime (1234 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1235 (hp : Nat.Prime 1235) (hm : 1235 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1235 + q ^ 2 - 1) ∧ Nat.Prime (1235 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1236 (hp : Nat.Prime 1236) (hm : 1236 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1236 + q ^ 2 - 1) ∧ Nat.Prime (1236 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1237 (hp : Nat.Prime 1237) (hm : 1237 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1237 + q ^ 2 - 1) ∧ Nat.Prime (1237 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1238 (hp : Nat.Prime 1238) (hm : 1238 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1238 + q ^ 2 - 1) ∧ Nat.Prime (1238 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1239 (hp : Nat.Prime 1239) (hm : 1239 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1239 + q ^ 2 - 1) ∧ Nat.Prime (1239 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1240 (hp : Nat.Prime 1240) (hm : 1240 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1240 + q ^ 2 - 1) ∧ Nat.Prime (1240 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1241 (hp : Nat.Prime 1241) (hm : 1241 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1241 + q ^ 2 - 1) ∧ Nat.Prime (1241 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1242 (hp : Nat.Prime 1242) (hm : 1242 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1242 + q ^ 2 - 1) ∧ Nat.Prime (1242 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1243 (hp : Nat.Prime 1243) (hm : 1243 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1243 + q ^ 2 - 1) ∧ Nat.Prime (1243 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1244 (hp : Nat.Prime 1244) (hm : 1244 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1244 + q ^ 2 - 1) ∧ Nat.Prime (1244 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1245 (hp : Nat.Prime 1245) (hm : 1245 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1245 + q ^ 2 - 1) ∧ Nat.Prime (1245 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1246 (hp : Nat.Prime 1246) (hm : 1246 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1246 + q ^ 2 - 1) ∧ Nat.Prime (1246 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1247 (hp : Nat.Prime 1247) (hm : 1247 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1247 + q ^ 2 - 1) ∧ Nat.Prime (1247 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1248 (hp : Nat.Prime 1248) (hm : 1248 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1248 + q ^ 2 - 1) ∧ Nat.Prime (1248 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1249 (hp : Nat.Prime 1249) (hm : 1249 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1249 + q ^ 2 - 1) ∧ Nat.Prime (1249 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1250 (hp : Nat.Prime 1250) (hm : 1250 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1250 + q ^ 2 - 1) ∧ Nat.Prime (1250 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1251 (hp : Nat.Prime 1251) (hm : 1251 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1251 + q ^ 2 - 1) ∧ Nat.Prime (1251 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1252 (hp : Nat.Prime 1252) (hm : 1252 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1252 + q ^ 2 - 1) ∧ Nat.Prime (1252 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1253 (hp : Nat.Prime 1253) (hm : 1253 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1253 + q ^ 2 - 1) ∧ Nat.Prime (1253 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1254 (hp : Nat.Prime 1254) (hm : 1254 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1254 + q ^ 2 - 1) ∧ Nat.Prime (1254 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1255 (hp : Nat.Prime 1255) (hm : 1255 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1255 + q ^ 2 - 1) ∧ Nat.Prime (1255 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1256 (hp : Nat.Prime 1256) (hm : 1256 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1256 + q ^ 2 - 1) ∧ Nat.Prime (1256 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1257 (hp : Nat.Prime 1257) (hm : 1257 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1257 + q ^ 2 - 1) ∧ Nat.Prime (1257 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1258 (hp : Nat.Prime 1258) (hm : 1258 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1258 + q ^ 2 - 1) ∧ Nat.Prime (1258 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1259 (hp : Nat.Prime 1259) (hm : 1259 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1259 + q ^ 2 - 1) ∧ Nat.Prime (1259 + q ^ 2 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (hp : Nat.Prime 1260) (hm : 1260 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1260 + q ^ 2 - 1) ∧ Nat.Prime (1260 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1261 (hp : Nat.Prime 1261) (hm : 1261 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1261 + q ^ 2 - 1) ∧ Nat.Prime (1261 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1262 (hp : Nat.Prime 1262) (hm : 1262 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1262 + q ^ 2 - 1) ∧ Nat.Prime (1262 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1263 (hp : Nat.Prime 1263) (hm : 1263 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1263 + q ^ 2 - 1) ∧ Nat.Prime (1263 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1264 (hp : Nat.Prime 1264) (hm : 1264 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1264 + q ^ 2 - 1) ∧ Nat.Prime (1264 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1265 (hp : Nat.Prime 1265) (hm : 1265 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1265 + q ^ 2 - 1) ∧ Nat.Prime (1265 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1266 (hp : Nat.Prime 1266) (hm : 1266 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1266 + q ^ 2 - 1) ∧ Nat.Prime (1266 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1267 (hp : Nat.Prime 1267) (hm : 1267 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1267 + q ^ 2 - 1) ∧ Nat.Prime (1267 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1268 (hp : Nat.Prime 1268) (hm : 1268 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1268 + q ^ 2 - 1) ∧ Nat.Prime (1268 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1269 (hp : Nat.Prime 1269) (hm : 1269 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1269 + q ^ 2 - 1) ∧ Nat.Prime (1269 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1270 (hp : Nat.Prime 1270) (hm : 1270 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1270 + q ^ 2 - 1) ∧ Nat.Prime (1270 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1271 (hp : Nat.Prime 1271) (hm : 1271 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1271 + q ^ 2 - 1) ∧ Nat.Prime (1271 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1272 (hp : Nat.Prime 1272) (hm : 1272 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1272 + q ^ 2 - 1) ∧ Nat.Prime (1272 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1273 (hp : Nat.Prime 1273) (hm : 1273 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1273 + q ^ 2 - 1) ∧ Nat.Prime (1273 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1274 (hp : Nat.Prime 1274) (hm : 1274 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1274 + q ^ 2 - 1) ∧ Nat.Prime (1274 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1275 (hp : Nat.Prime 1275) (hm : 1275 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1275 + q ^ 2 - 1) ∧ Nat.Prime (1275 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1276 (hp : Nat.Prime 1276) (hm : 1276 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1276 + q ^ 2 - 1) ∧ Nat.Prime (1276 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1277 (hp : Nat.Prime 1277) (hm : 1277 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1277 + q ^ 2 - 1) ∧ Nat.Prime (1277 + q ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (hp : Nat.Prime 1278) (hm : 1278 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1278 + q ^ 2 - 1) ∧ Nat.Prime (1278 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1279 (hp : Nat.Prime 1279) (hm : 1279 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1279 + q ^ 2 - 1) ∧ Nat.Prime (1279 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1280 (hp : Nat.Prime 1280) (hm : 1280 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1280 + q ^ 2 - 1) ∧ Nat.Prime (1280 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1281 (hp : Nat.Prime 1281) (hm : 1281 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1281 + q ^ 2 - 1) ∧ Nat.Prime (1281 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1282 (hp : Nat.Prime 1282) (hm : 1282 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1282 + q ^ 2 - 1) ∧ Nat.Prime (1282 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1283 (hp : Nat.Prime 1283) (hm : 1283 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1283 + q ^ 2 - 1) ∧ Nat.Prime (1283 + q ^ 2 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (hp : Nat.Prime 1284) (hm : 1284 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1284 + q ^ 2 - 1) ∧ Nat.Prime (1284 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1285 (hp : Nat.Prime 1285) (hm : 1285 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1285 + q ^ 2 - 1) ∧ Nat.Prime (1285 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1286 (hp : Nat.Prime 1286) (hm : 1286 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1286 + q ^ 2 - 1) ∧ Nat.Prime (1286 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1287 (hp : Nat.Prime 1287) (hm : 1287 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1287 + q ^ 2 - 1) ∧ Nat.Prime (1287 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1288 (hp : Nat.Prime 1288) (hm : 1288 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1288 + q ^ 2 - 1) ∧ Nat.Prime (1288 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1289 (hp : Nat.Prime 1289) (hm : 1289 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1289 + q ^ 2 - 1) ∧ Nat.Prime (1289 + q ^ 2 + 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (hp : Nat.Prime 1290) (hm : 1290 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1290 + q ^ 2 - 1) ∧ Nat.Prime (1290 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1291 (hp : Nat.Prime 1291) (hm : 1291 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1291 + q ^ 2 - 1) ∧ Nat.Prime (1291 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1292 (hp : Nat.Prime 1292) (hm : 1292 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1292 + q ^ 2 - 1) ∧ Nat.Prime (1292 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1293 (hp : Nat.Prime 1293) (hm : 1293 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1293 + q ^ 2 - 1) ∧ Nat.Prime (1293 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1294 (hp : Nat.Prime 1294) (hm : 1294 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1294 + q ^ 2 - 1) ∧ Nat.Prime (1294 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1295 (hp : Nat.Prime 1295) (hm : 1295 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1295 + q ^ 2 - 1) ∧ Nat.Prime (1295 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1296 (hp : Nat.Prime 1296) (hm : 1296 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1296 + q ^ 2 - 1) ∧ Nat.Prime (1296 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1297 (hp : Nat.Prime 1297) (hm : 1297 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1297 + q ^ 2 - 1) ∧ Nat.Prime (1297 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1298 (hp : Nat.Prime 1298) (hm : 1298 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1298 + q ^ 2 - 1) ∧ Nat.Prime (1298 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1299 (hp : Nat.Prime 1299) (hm : 1299 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1299 + q ^ 2 - 1) ∧ Nat.Prime (1299 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1300 (hp : Nat.Prime 1300) (hm : 1300 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1300 + q ^ 2 - 1) ∧ Nat.Prime (1300 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_block_1151_1170 (p : ℕ) (hlo : 1151 ≤ p) (hhi : p ≤ 1170) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1151 hp hm
  · exact exists_1152 hp hm
  · exact exists_1153 hp hm
  · exact exists_1154 hp hm
  · exact exists_1155 hp hm
  · exact exists_1156 hp hm
  · exact exists_1157 hp hm
  · exact exists_1158 hp hm
  · exact exists_1159 hp hm
  · exact exists_1160 hp hm
  · exact exists_1161 hp hm
  · exact exists_1162 hp hm
  · exact exists_1163 hp hm
  · exact exists_1164 hp hm
  · exact exists_1165 hp hm
  · exact exists_1166 hp hm
  · exact exists_1167 hp hm
  · exact exists_1168 hp hm
  · exact exists_1169 hp hm
  · exact exists_1170 hp hm
private theorem exists_block_1171_1190 (p : ℕ) (hlo : 1171 ≤ p) (hhi : p ≤ 1190) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1171 hp hm
  · exact exists_1172 hp hm
  · exact exists_1173 hp hm
  · exact exists_1174 hp hm
  · exact exists_1175 hp hm
  · exact exists_1176 hp hm
  · exact exists_1177 hp hm
  · exact exists_1178 hp hm
  · exact exists_1179 hp hm
  · exact exists_1180 hp hm
  · exact exists_1181 hp hm
  · exact exists_1182 hp hm
  · exact exists_1183 hp hm
  · exact exists_1184 hp hm
  · exact exists_1185 hp hm
  · exact exists_1186 hp hm
  · exact exists_1187 hp hm
  · exact exists_1188 hp hm
  · exact exists_1189 hp hm
  · exact exists_1190 hp hm
private theorem exists_block_1191_1210 (p : ℕ) (hlo : 1191 ≤ p) (hhi : p ≤ 1210) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1191 hp hm
  · exact exists_1192 hp hm
  · exact exists_1193 hp hm
  · exact exists_1194 hp hm
  · exact exists_1195 hp hm
  · exact exists_1196 hp hm
  · exact exists_1197 hp hm
  · exact exists_1198 hp hm
  · exact exists_1199 hp hm
  · exact exists_1200 hp hm
  · exact exists_1201 hp hm
  · exact exists_1202 hp hm
  · exact exists_1203 hp hm
  · exact exists_1204 hp hm
  · exact exists_1205 hp hm
  · exact exists_1206 hp hm
  · exact exists_1207 hp hm
  · exact exists_1208 hp hm
  · exact exists_1209 hp hm
  · exact exists_1210 hp hm
private theorem exists_block_1211_1230 (p : ℕ) (hlo : 1211 ≤ p) (hhi : p ≤ 1230) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1211 hp hm
  · exact exists_1212 hp hm
  · exact exists_1213 hp hm
  · exact exists_1214 hp hm
  · exact exists_1215 hp hm
  · exact exists_1216 hp hm
  · exact exists_1217 hp hm
  · exact exists_1218 hp hm
  · exact exists_1219 hp hm
  · exact exists_1220 hp hm
  · exact exists_1221 hp hm
  · exact exists_1222 hp hm
  · exact exists_1223 hp hm
  · exact exists_1224 hp hm
  · exact exists_1225 hp hm
  · exact exists_1226 hp hm
  · exact exists_1227 hp hm
  · exact exists_1228 hp hm
  · exact exists_1229 hp hm
  · exact exists_1230 hp hm
private theorem exists_block_1231_1250 (p : ℕ) (hlo : 1231 ≤ p) (hhi : p ≤ 1250) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1231 hp hm
  · exact exists_1232 hp hm
  · exact exists_1233 hp hm
  · exact exists_1234 hp hm
  · exact exists_1235 hp hm
  · exact exists_1236 hp hm
  · exact exists_1237 hp hm
  · exact exists_1238 hp hm
  · exact exists_1239 hp hm
  · exact exists_1240 hp hm
  · exact exists_1241 hp hm
  · exact exists_1242 hp hm
  · exact exists_1243 hp hm
  · exact exists_1244 hp hm
  · exact exists_1245 hp hm
  · exact exists_1246 hp hm
  · exact exists_1247 hp hm
  · exact exists_1248 hp hm
  · exact exists_1249 hp hm
  · exact exists_1250 hp hm
private theorem exists_block_1251_1270 (p : ℕ) (hlo : 1251 ≤ p) (hhi : p ≤ 1270) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1251 hp hm
  · exact exists_1252 hp hm
  · exact exists_1253 hp hm
  · exact exists_1254 hp hm
  · exact exists_1255 hp hm
  · exact exists_1256 hp hm
  · exact exists_1257 hp hm
  · exact exists_1258 hp hm
  · exact exists_1259 hp hm
  · exact exists_1260 hp hm
  · exact exists_1261 hp hm
  · exact exists_1262 hp hm
  · exact exists_1263 hp hm
  · exact exists_1264 hp hm
  · exact exists_1265 hp hm
  · exact exists_1266 hp hm
  · exact exists_1267 hp hm
  · exact exists_1268 hp hm
  · exact exists_1269 hp hm
  · exact exists_1270 hp hm
private theorem exists_block_1271_1290 (p : ℕ) (hlo : 1271 ≤ p) (hhi : p ≤ 1290) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1271 hp hm
  · exact exists_1272 hp hm
  · exact exists_1273 hp hm
  · exact exists_1274 hp hm
  · exact exists_1275 hp hm
  · exact exists_1276 hp hm
  · exact exists_1277 hp hm
  · exact exists_1278 hp hm
  · exact exists_1279 hp hm
  · exact exists_1280 hp hm
  · exact exists_1281 hp hm
  · exact exists_1282 hp hm
  · exact exists_1283 hp hm
  · exact exists_1284 hp hm
  · exact exists_1285 hp hm
  · exact exists_1286 hp hm
  · exact exists_1287 hp hm
  · exact exists_1288 hp hm
  · exact exists_1289 hp hm
  · exact exists_1290 hp hm
private theorem exists_block_1291_1300 (p : ℕ) (hlo : 1291 ≤ p) (hhi : p ≤ 1300) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1291 hp hm
  · exact exists_1292 hp hm
  · exact exists_1293 hp hm
  · exact exists_1294 hp hm
  · exact exists_1295 hp hm
  · exact exists_1296 hp hm
  · exact exists_1297 hp hm
  · exact exists_1298 hp hm
  · exact exists_1299 hp hm
  · exact exists_1300 hp hm

private theorem exists_of_range (p : ℕ) (hn : 1150 < p) (hN : p ≤ 1300) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  rcases Nat.lt_or_ge p 1171 with h1171 | h1171
  · exact exists_block_1151_1170 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1171) hp hm
  rcases Nat.lt_or_ge p 1191 with h1191 | h1191
  · exact exists_block_1171_1190 p h1171 (Nat.lt_succ_iff.mp h1191) hp hm
  rcases Nat.lt_or_ge p 1211 with h1211 | h1211
  · exact exists_block_1191_1210 p h1191 (Nat.lt_succ_iff.mp h1211) hp hm
  rcases Nat.lt_or_ge p 1231 with h1231 | h1231
  · exact exists_block_1211_1230 p h1211 (Nat.lt_succ_iff.mp h1231) hp hm
  rcases Nat.lt_or_ge p 1251 with h1251 | h1251
  · exact exists_block_1231_1250 p h1231 (Nat.lt_succ_iff.mp h1251) hp hm
  rcases Nat.lt_or_ge p 1271 with h1271 | h1271
  · exact exists_block_1251_1270 p h1251 (Nat.lt_succ_iff.mp h1271) hp hm
  rcases Nat.lt_or_ge p 1291 with h1291 | h1291
  · exact exists_block_1271_1290 p h1271 (Nat.lt_succ_iff.mp h1291) hp hm
  exact exists_block_1291_1300 p h1291 hN hp hm

def H1 : Prop :=
  ∀ p : ℕ, 1150 < p → p ≤ 1300 → Nat.Prime p → p % 6 = 5 → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)

def H2 : Prop :=
  ∀ p : ℕ, 1300 < p → Nat.Prime p → p % 6 = 5 → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)

theorem H1_holds : H1 := by
  intro p hn hN hp hm
  exact exists_of_range p hn hN hp hm

theorem main : H1 → H2 → OMA.R_oeis_a306400_R1_H2_R1.H2 := by
  intro h1 h2 p hl hp hm
  rcases Nat.lt_or_ge 1300 p with h | h
  · exact h2 p h hp hm
  · exact h1 p hl h hp hm

end OMA.R_oeis_a306400_R1_H2_R1_H2_R1
