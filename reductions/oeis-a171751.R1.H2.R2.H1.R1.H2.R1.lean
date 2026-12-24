import OMAReductions.R_oeis_a171751_R1_H2_R2_H1_R1
import Mathlib

/-
  Explicit witnesses for 1151 ≤ m ≤ 1300 of H2 of oeis-a171751.R1.H2.R2.H1.R1; even m are contradictory.
  The leftover is the same statement for m > 1300.
-/

namespace OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1

private theorem exists_1151 (hm : 1151 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1151 ∧ (1151 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hm : 1152 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1152 ∧ (1152 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1153 (hm : 1153 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1153 ∧ (1153 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (hm : 1154 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1154 ∧ (1154 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1155 (hm : 1155 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1155 ∧ (1155 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (hm : 1156 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1156 ∧ (1156 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1157 (hm : 1157 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1157 ∧ (1157 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (hm : 1158 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1158 ∧ (1158 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1159 (hm : 1159 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1159 ∧ (1159 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (hm : 1160 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1160 ∧ (1160 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1161 (hm : 1161 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1161 ∧ (1161 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (hm : 1162 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1162 ∧ (1162 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1163 (hm : 1163 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1163 ∧ (1163 * k + 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hm : 1164 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1164 ∧ (1164 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1165 (hm : 1165 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1165 ∧ (1165 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (hm : 1166 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1166 ∧ (1166 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1167 (hm : 1167 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1167 ∧ (1167 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (hm : 1168 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1168 ∧ (1168 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1169 (hm : 1169 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1169 ∧ (1169 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (hm : 1170 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1170 ∧ (1170 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1171 (hm : 1171 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1171 ∧ (1171 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (hm : 1172 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1172 ∧ (1172 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1173 (hm : 1173 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1173 ∧ (1173 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (hm : 1174 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1174 ∧ (1174 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1175 (hm : 1175 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1175 ∧ (1175 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (hm : 1176 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1176 ∧ (1176 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1177 (hm : 1177 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1177 ∧ (1177 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 (hm : 1178 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1178 ∧ (1178 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1179 (hm : 1179 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1179 ∧ (1179 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (hm : 1180 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1180 ∧ (1180 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1181 (hm : 1181 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1181 ∧ (1181 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hm : 1182 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1182 ∧ (1182 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1183 (hm : 1183 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1183 ∧ (1183 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (hm : 1184 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1184 ∧ (1184 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1185 (hm : 1185 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1185 ∧ (1185 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 (hm : 1186 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1186 ∧ (1186 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1187 (hm : 1187 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1187 ∧ (1187 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (hm : 1188 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1188 ∧ (1188 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1189 (hm : 1189 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1189 ∧ (1189 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (hm : 1190 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1190 ∧ (1190 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1191 (hm : 1191 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1191 ∧ (1191 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (hm : 1192 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1192 ∧ (1192 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1193 (hm : 1193 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1193 ∧ (1193 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hm : 1194 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1194 ∧ (1194 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1195 (hm : 1195 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1195 ∧ (1195 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (hm : 1196 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1196 ∧ (1196 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1197 (hm : 1197 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1197 ∧ (1197 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (hm : 1198 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1198 ∧ (1198 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1199 (hm : 1199 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1199 ∧ (1199 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (hm : 1200 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1200 ∧ (1200 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1201 (hm : 1201 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1201 ∧ (1201 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (hm : 1202 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1202 ∧ (1202 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1203 (hm : 1203 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1203 ∧ (1203 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (hm : 1204 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1204 ∧ (1204 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1205 (hm : 1205 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1205 ∧ (1205 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 (hm : 1206 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1206 ∧ (1206 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1207 (hm : 1207 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1207 ∧ (1207 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 (hm : 1208 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1208 ∧ (1208 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1209 (hm : 1209 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1209 ∧ (1209 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 (hm : 1210 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1210 ∧ (1210 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1211 (hm : 1211 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1211 ∧ (1211 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (hm : 1212 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1212 ∧ (1212 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1213 (hm : 1213 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1213 ∧ (1213 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (hm : 1214 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1214 ∧ (1214 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1215 (hm : 1215 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1215 ∧ (1215 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 (hm : 1216 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1216 ∧ (1216 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1217 (hm : 1217 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1217 ∧ (1217 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (hm : 1218 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1218 ∧ (1218 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1219 (hm : 1219 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1219 ∧ (1219 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 (hm : 1220 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1220 ∧ (1220 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1221 (hm : 1221 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1221 ∧ (1221 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 (hm : 1222 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1222 ∧ (1222 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1223 (hm : 1223 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1223 ∧ (1223 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hm : 1224 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1224 ∧ (1224 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1225 (hm : 1225 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1225 ∧ (1225 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 (hm : 1226 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1226 ∧ (1226 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1227 (hm : 1227 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1227 ∧ (1227 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 (hm : 1228 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1228 ∧ (1228 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1229 (hm : 1229 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1229 ∧ (1229 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hm : 1230 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1230 ∧ (1230 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1231 (hm : 1231 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1231 ∧ (1231 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (hm : 1232 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1232 ∧ (1232 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1233 (hm : 1233 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1233 ∧ (1233 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 (hm : 1234 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1234 ∧ (1234 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1235 (hm : 1235 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1235 ∧ (1235 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 (hm : 1236 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1236 ∧ (1236 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1237 (hm : 1237 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1237 ∧ (1237 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (hm : 1238 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1238 ∧ (1238 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1239 (hm : 1239 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1239 ∧ (1239 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 (hm : 1240 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1240 ∧ (1240 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1241 (hm : 1241 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1241 ∧ (1241 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (hm : 1242 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1242 ∧ (1242 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1243 (hm : 1243 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1243 ∧ (1243 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 (hm : 1244 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1244 ∧ (1244 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1245 (hm : 1245 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1245 ∧ (1245 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 (hm : 1246 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1246 ∧ (1246 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1247 (hm : 1247 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1247 ∧ (1247 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 (hm : 1248 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1248 ∧ (1248 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1249 (hm : 1249 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1249 ∧ (1249 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (hm : 1250 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1250 ∧ (1250 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1251 (hm : 1251 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1251 ∧ (1251 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (hm : 1252 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1252 ∧ (1252 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1253 (hm : 1253 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1253 ∧ (1253 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 (hm : 1254 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1254 ∧ (1254 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1255 (hm : 1255 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1255 ∧ (1255 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 (hm : 1256 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1256 ∧ (1256 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1257 (hm : 1257 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1257 ∧ (1257 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 (hm : 1258 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1258 ∧ (1258 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1259 (hm : 1259 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1259 ∧ (1259 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (hm : 1260 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1260 ∧ (1260 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1261 (hm : 1261 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1261 ∧ (1261 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (hm : 1262 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1262 ∧ (1262 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1263 (hm : 1263 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1263 ∧ (1263 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 (hm : 1264 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1264 ∧ (1264 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1265 (hm : 1265 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1265 ∧ (1265 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 (hm : 1266 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1266 ∧ (1266 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1267 (hm : 1267 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1267 ∧ (1267 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 (hm : 1268 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1268 ∧ (1268 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1269 (hm : 1269 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1269 ∧ (1269 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (hm : 1270 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1270 ∧ (1270 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1271 (hm : 1271 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1271 ∧ (1271 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (hm : 1272 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1272 ∧ (1272 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1273 (hm : 1273 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1273 ∧ (1273 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (hm : 1274 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1274 ∧ (1274 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1275 (hm : 1275 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1275 ∧ (1275 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (hm : 1276 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1276 ∧ (1276 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1277 (hm : 1277 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1277 ∧ (1277 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (hm : 1278 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1278 ∧ (1278 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1279 (hm : 1279 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1279 ∧ (1279 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (hm : 1280 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1280 ∧ (1280 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1281 (hm : 1281 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1281 ∧ (1281 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (hm : 1282 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1282 ∧ (1282 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1283 (hm : 1283 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1283 ∧ (1283 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (hm : 1284 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1284 ∧ (1284 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1285 (hm : 1285 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1285 ∧ (1285 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (hm : 1286 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1286 ∧ (1286 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1287 (hm : 1287 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1287 ∧ (1287 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (hm : 1288 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1288 ∧ (1288 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1289 (hm : 1289 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1289 ∧ (1289 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (hm : 1290 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1290 ∧ (1290 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1291 (hm : 1291 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1291 ∧ (1291 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (hm : 1292 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1292 ∧ (1292 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1293 (hm : 1293 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1293 ∧ (1293 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (hm : 1294 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1294 ∧ (1294 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1295 (hm : 1295 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1295 ∧ (1295 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (hm : 1296 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1296 ∧ (1296 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1297 (hm : 1297 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1297 ∧ (1297 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (hm : 1298 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1298 ∧ (1298 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1299 (hm : 1299 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1299 ∧ (1299 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (hm : 1300 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1300 ∧ (1300 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_block_1151_1170 (m : ℕ) (hlo : 1151 ≤ m) (hhi : m ≤ 1170) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1151 hm
  · exact exists_1152 hm
  · exact exists_1153 hm
  · exact exists_1154 hm
  · exact exists_1155 hm
  · exact exists_1156 hm
  · exact exists_1157 hm
  · exact exists_1158 hm
  · exact exists_1159 hm
  · exact exists_1160 hm
  · exact exists_1161 hm
  · exact exists_1162 hm
  · exact exists_1163 hm
  · exact exists_1164 hm
  · exact exists_1165 hm
  · exact exists_1166 hm
  · exact exists_1167 hm
  · exact exists_1168 hm
  · exact exists_1169 hm
  · exact exists_1170 hm
private theorem exists_block_1171_1190 (m : ℕ) (hlo : 1171 ≤ m) (hhi : m ≤ 1190) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1171 hm
  · exact exists_1172 hm
  · exact exists_1173 hm
  · exact exists_1174 hm
  · exact exists_1175 hm
  · exact exists_1176 hm
  · exact exists_1177 hm
  · exact exists_1178 hm
  · exact exists_1179 hm
  · exact exists_1180 hm
  · exact exists_1181 hm
  · exact exists_1182 hm
  · exact exists_1183 hm
  · exact exists_1184 hm
  · exact exists_1185 hm
  · exact exists_1186 hm
  · exact exists_1187 hm
  · exact exists_1188 hm
  · exact exists_1189 hm
  · exact exists_1190 hm
private theorem exists_block_1191_1210 (m : ℕ) (hlo : 1191 ≤ m) (hhi : m ≤ 1210) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1191 hm
  · exact exists_1192 hm
  · exact exists_1193 hm
  · exact exists_1194 hm
  · exact exists_1195 hm
  · exact exists_1196 hm
  · exact exists_1197 hm
  · exact exists_1198 hm
  · exact exists_1199 hm
  · exact exists_1200 hm
  · exact exists_1201 hm
  · exact exists_1202 hm
  · exact exists_1203 hm
  · exact exists_1204 hm
  · exact exists_1205 hm
  · exact exists_1206 hm
  · exact exists_1207 hm
  · exact exists_1208 hm
  · exact exists_1209 hm
  · exact exists_1210 hm
private theorem exists_block_1211_1230 (m : ℕ) (hlo : 1211 ≤ m) (hhi : m ≤ 1230) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1211 hm
  · exact exists_1212 hm
  · exact exists_1213 hm
  · exact exists_1214 hm
  · exact exists_1215 hm
  · exact exists_1216 hm
  · exact exists_1217 hm
  · exact exists_1218 hm
  · exact exists_1219 hm
  · exact exists_1220 hm
  · exact exists_1221 hm
  · exact exists_1222 hm
  · exact exists_1223 hm
  · exact exists_1224 hm
  · exact exists_1225 hm
  · exact exists_1226 hm
  · exact exists_1227 hm
  · exact exists_1228 hm
  · exact exists_1229 hm
  · exact exists_1230 hm
private theorem exists_block_1231_1250 (m : ℕ) (hlo : 1231 ≤ m) (hhi : m ≤ 1250) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1231 hm
  · exact exists_1232 hm
  · exact exists_1233 hm
  · exact exists_1234 hm
  · exact exists_1235 hm
  · exact exists_1236 hm
  · exact exists_1237 hm
  · exact exists_1238 hm
  · exact exists_1239 hm
  · exact exists_1240 hm
  · exact exists_1241 hm
  · exact exists_1242 hm
  · exact exists_1243 hm
  · exact exists_1244 hm
  · exact exists_1245 hm
  · exact exists_1246 hm
  · exact exists_1247 hm
  · exact exists_1248 hm
  · exact exists_1249 hm
  · exact exists_1250 hm
private theorem exists_block_1251_1270 (m : ℕ) (hlo : 1251 ≤ m) (hhi : m ≤ 1270) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1251 hm
  · exact exists_1252 hm
  · exact exists_1253 hm
  · exact exists_1254 hm
  · exact exists_1255 hm
  · exact exists_1256 hm
  · exact exists_1257 hm
  · exact exists_1258 hm
  · exact exists_1259 hm
  · exact exists_1260 hm
  · exact exists_1261 hm
  · exact exists_1262 hm
  · exact exists_1263 hm
  · exact exists_1264 hm
  · exact exists_1265 hm
  · exact exists_1266 hm
  · exact exists_1267 hm
  · exact exists_1268 hm
  · exact exists_1269 hm
  · exact exists_1270 hm
private theorem exists_block_1271_1290 (m : ℕ) (hlo : 1271 ≤ m) (hhi : m ≤ 1290) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1271 hm
  · exact exists_1272 hm
  · exact exists_1273 hm
  · exact exists_1274 hm
  · exact exists_1275 hm
  · exact exists_1276 hm
  · exact exists_1277 hm
  · exact exists_1278 hm
  · exact exists_1279 hm
  · exact exists_1280 hm
  · exact exists_1281 hm
  · exact exists_1282 hm
  · exact exists_1283 hm
  · exact exists_1284 hm
  · exact exists_1285 hm
  · exact exists_1286 hm
  · exact exists_1287 hm
  · exact exists_1288 hm
  · exact exists_1289 hm
  · exact exists_1290 hm
private theorem exists_block_1291_1300 (m : ℕ) (hlo : 1291 ≤ m) (hhi : m ≤ 1300) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1291 hm
  · exact exists_1292 hm
  · exact exists_1293 hm
  · exact exists_1294 hm
  · exact exists_1295 hm
  · exact exists_1296 hm
  · exact exists_1297 hm
  · exact exists_1298 hm
  · exact exists_1299 hm
  · exact exists_1300 hm

private theorem exists_of_range (m : ℕ) (hlo : 1151 ≤ m) (hN : m ≤ 1300) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  rcases Nat.lt_or_ge m 1171 with h1171 | h1171
  · exact exists_block_1151_1170 m hlo (Nat.lt_succ_iff.mp h1171) hm
  rcases Nat.lt_or_ge m 1191 with h1191 | h1191
  · exact exists_block_1171_1190 m h1171 (Nat.lt_succ_iff.mp h1191) hm
  rcases Nat.lt_or_ge m 1211 with h1211 | h1211
  · exact exists_block_1191_1210 m h1191 (Nat.lt_succ_iff.mp h1211) hm
  rcases Nat.lt_or_ge m 1231 with h1231 | h1231
  · exact exists_block_1211_1230 m h1211 (Nat.lt_succ_iff.mp h1231) hm
  rcases Nat.lt_or_ge m 1251 with h1251 | h1251
  · exact exists_block_1231_1250 m h1231 (Nat.lt_succ_iff.mp h1251) hm
  rcases Nat.lt_or_ge m 1271 with h1271 | h1271
  · exact exists_block_1251_1270 m h1251 (Nat.lt_succ_iff.mp h1271) hm
  rcases Nat.lt_or_ge m 1291 with h1291 | h1291
  · exact exists_block_1271_1290 m h1271 (Nat.lt_succ_iff.mp h1291) hm
  exact exists_block_1291_1300 m h1291 hN hm

def H1 : Prop :=
  ∀ m : ℕ, 1150 < m → m ≤ 1300 → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 1300 < m → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hn hN hm
  exact exists_of_range m (by omega) hN hm

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 m hl hm
  rcases Nat.lt_or_ge 1300 m with h | h
  · exact h2 m h hm
  · exact h1 m hl h hm

end OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1
