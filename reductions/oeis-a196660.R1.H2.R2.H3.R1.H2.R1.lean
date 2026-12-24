import OMAReductions.R_oeis_a196660_R1_H2_R2_H3_R1
import Mathlib

/-
  Every n with 1151 < n ≤ 1301 satisfies the leftover claim of oeis-a196660.R1.H2.R2.H3.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (1001 < n ≤ 1151).
  The leftover is every n > 1301.
-/

namespace OMA.R_oeis_a196660_R1_H2_R2_H3_R1_H2_R1

private theorem exists_1152 (hp : Nat.Prime (1152 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1152 ∣ p + 1 ∧ 1152 ∣ q + 1 ∧ p < q ∧ q < 1152 * 1152 :=
  ⟨1151, 6911, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1153 (hp : Nat.Prime (1153 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1153 ∣ p + 1 ∧ 1153 ∣ q + 1 ∧ p < q ∧ q < 1153 * 1153 :=
  absurd hp (by norm_num)
private theorem exists_1154 (hp : Nat.Prime (1154 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1154 ∣ p + 1 ∧ 1154 ∣ q + 1 ∧ p < q ∧ q < 1154 * 1154 :=
  ⟨1153, 3461, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1155 (hp : Nat.Prime (1155 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1155 ∣ p + 1 ∧ 1155 ∣ q + 1 ∧ p < q ∧ q < 1155 * 1155 :=
  absurd hp (by norm_num)
private theorem exists_1156 (hp : Nat.Prime (1156 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1156 ∣ p + 1 ∧ 1156 ∣ q + 1 ∧ p < q ∧ q < 1156 * 1156 :=
  absurd hp (by norm_num)
private theorem exists_1157 (hp : Nat.Prime (1157 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1157 ∣ p + 1 ∧ 1157 ∣ q + 1 ∧ p < q ∧ q < 1157 * 1157 :=
  absurd hp (by norm_num)
private theorem exists_1158 (hp : Nat.Prime (1158 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1158 ∣ p + 1 ∧ 1158 ∣ q + 1 ∧ p < q ∧ q < 1158 * 1158 :=
  absurd hp (by norm_num)
private theorem exists_1159 (hp : Nat.Prime (1159 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1159 ∣ p + 1 ∧ 1159 ∣ q + 1 ∧ p < q ∧ q < 1159 * 1159 :=
  absurd hp (by norm_num)
private theorem exists_1160 (hp : Nat.Prime (1160 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1160 ∣ p + 1 ∧ 1160 ∣ q + 1 ∧ p < q ∧ q < 1160 * 1160 :=
  absurd hp (by norm_num)
private theorem exists_1161 (hp : Nat.Prime (1161 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1161 ∣ p + 1 ∧ 1161 ∣ q + 1 ∧ p < q ∧ q < 1161 * 1161 :=
  absurd hp (by norm_num)
private theorem exists_1162 (hp : Nat.Prime (1162 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1162 ∣ p + 1 ∧ 1162 ∣ q + 1 ∧ p < q ∧ q < 1162 * 1162 :=
  absurd hp (by norm_num)
private theorem exists_1163 (hp : Nat.Prime (1163 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1163 ∣ p + 1 ∧ 1163 ∣ q + 1 ∧ p < q ∧ q < 1163 * 1163 :=
  absurd hp (by norm_num)
private theorem exists_1164 (hp : Nat.Prime (1164 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1164 ∣ p + 1 ∧ 1164 ∣ q + 1 ∧ p < q ∧ q < 1164 * 1164 :=
  ⟨1163, 3491, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1165 (hp : Nat.Prime (1165 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1165 ∣ p + 1 ∧ 1165 ∣ q + 1 ∧ p < q ∧ q < 1165 * 1165 :=
  absurd hp (by norm_num)
private theorem exists_1166 (hp : Nat.Prime (1166 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1166 ∣ p + 1 ∧ 1166 ∣ q + 1 ∧ p < q ∧ q < 1166 * 1166 :=
  absurd hp (by norm_num)
private theorem exists_1167 (hp : Nat.Prime (1167 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1167 ∣ p + 1 ∧ 1167 ∣ q + 1 ∧ p < q ∧ q < 1167 * 1167 :=
  absurd hp (by norm_num)
private theorem exists_1168 (hp : Nat.Prime (1168 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1168 ∣ p + 1 ∧ 1168 ∣ q + 1 ∧ p < q ∧ q < 1168 * 1168 :=
  absurd hp (by norm_num)
private theorem exists_1169 (hp : Nat.Prime (1169 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1169 ∣ p + 1 ∧ 1169 ∣ q + 1 ∧ p < q ∧ q < 1169 * 1169 :=
  absurd hp (by norm_num)
private theorem exists_1170 (hp : Nat.Prime (1170 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1170 ∣ p + 1 ∧ 1170 ∣ q + 1 ∧ p < q ∧ q < 1170 * 1170 :=
  absurd hp (by norm_num)
private theorem exists_1171 (hp : Nat.Prime (1171 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1171 ∣ p + 1 ∧ 1171 ∣ q + 1 ∧ p < q ∧ q < 1171 * 1171 :=
  absurd hp (by norm_num)
private theorem exists_1172 (hp : Nat.Prime (1172 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1172 ∣ p + 1 ∧ 1172 ∣ q + 1 ∧ p < q ∧ q < 1172 * 1172 :=
  ⟨1171, 11719, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨10, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1173 (hp : Nat.Prime (1173 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1173 ∣ p + 1 ∧ 1173 ∣ q + 1 ∧ p < q ∧ q < 1173 * 1173 :=
  absurd hp (by norm_num)
private theorem exists_1174 (hp : Nat.Prime (1174 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1174 ∣ p + 1 ∧ 1174 ∣ q + 1 ∧ p < q ∧ q < 1174 * 1174 :=
  absurd hp (by norm_num)
private theorem exists_1175 (hp : Nat.Prime (1175 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1175 ∣ p + 1 ∧ 1175 ∣ q + 1 ∧ p < q ∧ q < 1175 * 1175 :=
  absurd hp (by norm_num)
private theorem exists_1176 (hp : Nat.Prime (1176 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1176 ∣ p + 1 ∧ 1176 ∣ q + 1 ∧ p < q ∧ q < 1176 * 1176 :=
  absurd hp (by norm_num)
private theorem exists_1177 (hp : Nat.Prime (1177 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1177 ∣ p + 1 ∧ 1177 ∣ q + 1 ∧ p < q ∧ q < 1177 * 1177 :=
  absurd hp (by norm_num)
private theorem exists_1178 (hp : Nat.Prime (1178 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1178 ∣ p + 1 ∧ 1178 ∣ q + 1 ∧ p < q ∧ q < 1178 * 1178 :=
  absurd hp (by norm_num)
private theorem exists_1179 (hp : Nat.Prime (1179 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1179 ∣ p + 1 ∧ 1179 ∣ q + 1 ∧ p < q ∧ q < 1179 * 1179 :=
  absurd hp (by norm_num)
private theorem exists_1180 (hp : Nat.Prime (1180 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1180 ∣ p + 1 ∧ 1180 ∣ q + 1 ∧ p < q ∧ q < 1180 * 1180 :=
  absurd hp (by norm_num)
private theorem exists_1181 (hp : Nat.Prime (1181 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1181 ∣ p + 1 ∧ 1181 ∣ q + 1 ∧ p < q ∧ q < 1181 * 1181 :=
  absurd hp (by norm_num)
private theorem exists_1182 (hp : Nat.Prime (1182 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1182 ∣ p + 1 ∧ 1182 ∣ q + 1 ∧ p < q ∧ q < 1182 * 1182 :=
  ⟨1181, 8273, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1183 (hp : Nat.Prime (1183 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1183 ∣ p + 1 ∧ 1183 ∣ q + 1 ∧ p < q ∧ q < 1183 * 1183 :=
  absurd hp (by norm_num)
private theorem exists_1184 (hp : Nat.Prime (1184 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1184 ∣ p + 1 ∧ 1184 ∣ q + 1 ∧ p < q ∧ q < 1184 * 1184 :=
  absurd hp (by norm_num)
private theorem exists_1185 (hp : Nat.Prime (1185 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1185 ∣ p + 1 ∧ 1185 ∣ q + 1 ∧ p < q ∧ q < 1185 * 1185 :=
  absurd hp (by norm_num)
private theorem exists_1186 (hp : Nat.Prime (1186 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1186 ∣ p + 1 ∧ 1186 ∣ q + 1 ∧ p < q ∧ q < 1186 * 1186 :=
  absurd hp (by norm_num)
private theorem exists_1187 (hp : Nat.Prime (1187 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1187 ∣ p + 1 ∧ 1187 ∣ q + 1 ∧ p < q ∧ q < 1187 * 1187 :=
  absurd hp (by norm_num)
private theorem exists_1188 (hp : Nat.Prime (1188 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1188 ∣ p + 1 ∧ 1188 ∣ q + 1 ∧ p < q ∧ q < 1188 * 1188 :=
  ⟨1187, 4751, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1189 (hp : Nat.Prime (1189 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1189 ∣ p + 1 ∧ 1189 ∣ q + 1 ∧ p < q ∧ q < 1189 * 1189 :=
  absurd hp (by norm_num)
private theorem exists_1190 (hp : Nat.Prime (1190 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1190 ∣ p + 1 ∧ 1190 ∣ q + 1 ∧ p < q ∧ q < 1190 * 1190 :=
  absurd hp (by norm_num)
private theorem exists_1191 (hp : Nat.Prime (1191 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1191 ∣ p + 1 ∧ 1191 ∣ q + 1 ∧ p < q ∧ q < 1191 * 1191 :=
  absurd hp (by norm_num)
private theorem exists_1192 (hp : Nat.Prime (1192 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1192 ∣ p + 1 ∧ 1192 ∣ q + 1 ∧ p < q ∧ q < 1192 * 1192 :=
  absurd hp (by norm_num)
private theorem exists_1193 (hp : Nat.Prime (1193 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1193 ∣ p + 1 ∧ 1193 ∣ q + 1 ∧ p < q ∧ q < 1193 * 1193 :=
  absurd hp (by norm_num)
private theorem exists_1194 (hp : Nat.Prime (1194 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1194 ∣ p + 1 ∧ 1194 ∣ q + 1 ∧ p < q ∧ q < 1194 * 1194 :=
  ⟨1193, 3581, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1195 (hp : Nat.Prime (1195 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1195 ∣ p + 1 ∧ 1195 ∣ q + 1 ∧ p < q ∧ q < 1195 * 1195 :=
  absurd hp (by norm_num)
private theorem exists_1196 (hp : Nat.Prime (1196 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1196 ∣ p + 1 ∧ 1196 ∣ q + 1 ∧ p < q ∧ q < 1196 * 1196 :=
  absurd hp (by norm_num)
private theorem exists_1197 (hp : Nat.Prime (1197 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1197 ∣ p + 1 ∧ 1197 ∣ q + 1 ∧ p < q ∧ q < 1197 * 1197 :=
  absurd hp (by norm_num)
private theorem exists_1198 (hp : Nat.Prime (1198 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1198 ∣ p + 1 ∧ 1198 ∣ q + 1 ∧ p < q ∧ q < 1198 * 1198 :=
  absurd hp (by norm_num)
private theorem exists_1199 (hp : Nat.Prime (1199 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1199 ∣ p + 1 ∧ 1199 ∣ q + 1 ∧ p < q ∧ q < 1199 * 1199 :=
  absurd hp (by norm_num)
private theorem exists_1200 (hp : Nat.Prime (1200 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1200 ∣ p + 1 ∧ 1200 ∣ q + 1 ∧ p < q ∧ q < 1200 * 1200 :=
  absurd hp (by norm_num)
private theorem exists_1201 (hp : Nat.Prime (1201 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1201 ∣ p + 1 ∧ 1201 ∣ q + 1 ∧ p < q ∧ q < 1201 * 1201 :=
  absurd hp (by norm_num)
private theorem exists_1202 (hp : Nat.Prime (1202 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1202 ∣ p + 1 ∧ 1202 ∣ q + 1 ∧ p < q ∧ q < 1202 * 1202 :=
  ⟨1201, 7211, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1203 (hp : Nat.Prime (1203 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1203 ∣ p + 1 ∧ 1203 ∣ q + 1 ∧ p < q ∧ q < 1203 * 1203 :=
  absurd hp (by norm_num)
private theorem exists_1204 (hp : Nat.Prime (1204 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1204 ∣ p + 1 ∧ 1204 ∣ q + 1 ∧ p < q ∧ q < 1204 * 1204 :=
  absurd hp (by norm_num)
private theorem exists_1205 (hp : Nat.Prime (1205 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1205 ∣ p + 1 ∧ 1205 ∣ q + 1 ∧ p < q ∧ q < 1205 * 1205 :=
  absurd hp (by norm_num)
private theorem exists_1206 (hp : Nat.Prime (1206 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1206 ∣ p + 1 ∧ 1206 ∣ q + 1 ∧ p < q ∧ q < 1206 * 1206 :=
  absurd hp (by norm_num)
private theorem exists_1207 (hp : Nat.Prime (1207 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1207 ∣ p + 1 ∧ 1207 ∣ q + 1 ∧ p < q ∧ q < 1207 * 1207 :=
  absurd hp (by norm_num)
private theorem exists_1208 (hp : Nat.Prime (1208 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1208 ∣ p + 1 ∧ 1208 ∣ q + 1 ∧ p < q ∧ q < 1208 * 1208 :=
  absurd hp (by norm_num)
private theorem exists_1209 (hp : Nat.Prime (1209 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1209 ∣ p + 1 ∧ 1209 ∣ q + 1 ∧ p < q ∧ q < 1209 * 1209 :=
  absurd hp (by norm_num)
private theorem exists_1210 (hp : Nat.Prime (1210 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1210 ∣ p + 1 ∧ 1210 ∣ q + 1 ∧ p < q ∧ q < 1210 * 1210 :=
  absurd hp (by norm_num)
private theorem exists_1211 (hp : Nat.Prime (1211 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1211 ∣ p + 1 ∧ 1211 ∣ q + 1 ∧ p < q ∧ q < 1211 * 1211 :=
  absurd hp (by norm_num)
private theorem exists_1212 (hp : Nat.Prime (1212 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1212 ∣ p + 1 ∧ 1212 ∣ q + 1 ∧ p < q ∧ q < 1212 * 1212 :=
  absurd hp (by norm_num)
private theorem exists_1213 (hp : Nat.Prime (1213 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1213 ∣ p + 1 ∧ 1213 ∣ q + 1 ∧ p < q ∧ q < 1213 * 1213 :=
  absurd hp (by norm_num)
private theorem exists_1214 (hp : Nat.Prime (1214 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1214 ∣ p + 1 ∧ 1214 ∣ q + 1 ∧ p < q ∧ q < 1214 * 1214 :=
  ⟨1213, 7283, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1215 (hp : Nat.Prime (1215 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1215 ∣ p + 1 ∧ 1215 ∣ q + 1 ∧ p < q ∧ q < 1215 * 1215 :=
  absurd hp (by norm_num)
private theorem exists_1216 (hp : Nat.Prime (1216 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1216 ∣ p + 1 ∧ 1216 ∣ q + 1 ∧ p < q ∧ q < 1216 * 1216 :=
  absurd hp (by norm_num)
private theorem exists_1217 (hp : Nat.Prime (1217 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1217 ∣ p + 1 ∧ 1217 ∣ q + 1 ∧ p < q ∧ q < 1217 * 1217 :=
  absurd hp (by norm_num)
private theorem exists_1218 (hp : Nat.Prime (1218 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1218 ∣ p + 1 ∧ 1218 ∣ q + 1 ∧ p < q ∧ q < 1218 * 1218 :=
  ⟨1217, 4871, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1219 (hp : Nat.Prime (1219 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1219 ∣ p + 1 ∧ 1219 ∣ q + 1 ∧ p < q ∧ q < 1219 * 1219 :=
  absurd hp (by norm_num)
private theorem exists_1220 (hp : Nat.Prime (1220 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1220 ∣ p + 1 ∧ 1220 ∣ q + 1 ∧ p < q ∧ q < 1220 * 1220 :=
  absurd hp (by norm_num)
private theorem exists_1221 (hp : Nat.Prime (1221 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1221 ∣ p + 1 ∧ 1221 ∣ q + 1 ∧ p < q ∧ q < 1221 * 1221 :=
  absurd hp (by norm_num)
private theorem exists_1222 (hp : Nat.Prime (1222 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1222 ∣ p + 1 ∧ 1222 ∣ q + 1 ∧ p < q ∧ q < 1222 * 1222 :=
  absurd hp (by norm_num)
private theorem exists_1223 (hp : Nat.Prime (1223 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1223 ∣ p + 1 ∧ 1223 ∣ q + 1 ∧ p < q ∧ q < 1223 * 1223 :=
  absurd hp (by norm_num)
private theorem exists_1224 (hp : Nat.Prime (1224 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1224 ∣ p + 1 ∧ 1224 ∣ q + 1 ∧ p < q ∧ q < 1224 * 1224 :=
  ⟨1223, 2447, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1225 (hp : Nat.Prime (1225 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1225 ∣ p + 1 ∧ 1225 ∣ q + 1 ∧ p < q ∧ q < 1225 * 1225 :=
  absurd hp (by norm_num)
private theorem exists_1226 (hp : Nat.Prime (1226 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1226 ∣ p + 1 ∧ 1226 ∣ q + 1 ∧ p < q ∧ q < 1226 * 1226 :=
  absurd hp (by norm_num)
private theorem exists_1227 (hp : Nat.Prime (1227 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1227 ∣ p + 1 ∧ 1227 ∣ q + 1 ∧ p < q ∧ q < 1227 * 1227 :=
  absurd hp (by norm_num)
private theorem exists_1228 (hp : Nat.Prime (1228 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1228 ∣ p + 1 ∧ 1228 ∣ q + 1 ∧ p < q ∧ q < 1228 * 1228 :=
  absurd hp (by norm_num)
private theorem exists_1229 (hp : Nat.Prime (1229 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1229 ∣ p + 1 ∧ 1229 ∣ q + 1 ∧ p < q ∧ q < 1229 * 1229 :=
  absurd hp (by norm_num)
private theorem exists_1230 (hp : Nat.Prime (1230 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1230 ∣ p + 1 ∧ 1230 ∣ q + 1 ∧ p < q ∧ q < 1230 * 1230 :=
  ⟨1229, 2459, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1231 (hp : Nat.Prime (1231 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1231 ∣ p + 1 ∧ 1231 ∣ q + 1 ∧ p < q ∧ q < 1231 * 1231 :=
  absurd hp (by norm_num)
private theorem exists_1232 (hp : Nat.Prime (1232 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1232 ∣ p + 1 ∧ 1232 ∣ q + 1 ∧ p < q ∧ q < 1232 * 1232 :=
  ⟨1231, 8623, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1233 (hp : Nat.Prime (1233 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1233 ∣ p + 1 ∧ 1233 ∣ q + 1 ∧ p < q ∧ q < 1233 * 1233 :=
  absurd hp (by norm_num)
private theorem exists_1234 (hp : Nat.Prime (1234 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1234 ∣ p + 1 ∧ 1234 ∣ q + 1 ∧ p < q ∧ q < 1234 * 1234 :=
  absurd hp (by norm_num)
private theorem exists_1235 (hp : Nat.Prime (1235 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1235 ∣ p + 1 ∧ 1235 ∣ q + 1 ∧ p < q ∧ q < 1235 * 1235 :=
  absurd hp (by norm_num)
private theorem exists_1236 (hp : Nat.Prime (1236 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1236 ∣ p + 1 ∧ 1236 ∣ q + 1 ∧ p < q ∧ q < 1236 * 1236 :=
  absurd hp (by norm_num)
private theorem exists_1237 (hp : Nat.Prime (1237 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1237 ∣ p + 1 ∧ 1237 ∣ q + 1 ∧ p < q ∧ q < 1237 * 1237 :=
  absurd hp (by norm_num)
private theorem exists_1238 (hp : Nat.Prime (1238 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1238 ∣ p + 1 ∧ 1238 ∣ q + 1 ∧ p < q ∧ q < 1238 * 1238 :=
  ⟨1237, 4951, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1239 (hp : Nat.Prime (1239 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1239 ∣ p + 1 ∧ 1239 ∣ q + 1 ∧ p < q ∧ q < 1239 * 1239 :=
  absurd hp (by norm_num)
private theorem exists_1240 (hp : Nat.Prime (1240 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1240 ∣ p + 1 ∧ 1240 ∣ q + 1 ∧ p < q ∧ q < 1240 * 1240 :=
  absurd hp (by norm_num)
private theorem exists_1241 (hp : Nat.Prime (1241 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1241 ∣ p + 1 ∧ 1241 ∣ q + 1 ∧ p < q ∧ q < 1241 * 1241 :=
  absurd hp (by norm_num)
private theorem exists_1242 (hp : Nat.Prime (1242 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1242 ∣ p + 1 ∧ 1242 ∣ q + 1 ∧ p < q ∧ q < 1242 * 1242 :=
  absurd hp (by norm_num)
private theorem exists_1243 (hp : Nat.Prime (1243 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1243 ∣ p + 1 ∧ 1243 ∣ q + 1 ∧ p < q ∧ q < 1243 * 1243 :=
  absurd hp (by norm_num)
private theorem exists_1244 (hp : Nat.Prime (1244 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1244 ∣ p + 1 ∧ 1244 ∣ q + 1 ∧ p < q ∧ q < 1244 * 1244 :=
  absurd hp (by norm_num)
private theorem exists_1245 (hp : Nat.Prime (1245 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1245 ∣ p + 1 ∧ 1245 ∣ q + 1 ∧ p < q ∧ q < 1245 * 1245 :=
  absurd hp (by norm_num)
private theorem exists_1246 (hp : Nat.Prime (1246 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1246 ∣ p + 1 ∧ 1246 ∣ q + 1 ∧ p < q ∧ q < 1246 * 1246 :=
  absurd hp (by norm_num)
private theorem exists_1247 (hp : Nat.Prime (1247 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1247 ∣ p + 1 ∧ 1247 ∣ q + 1 ∧ p < q ∧ q < 1247 * 1247 :=
  absurd hp (by norm_num)
private theorem exists_1248 (hp : Nat.Prime (1248 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1248 ∣ p + 1 ∧ 1248 ∣ q + 1 ∧ p < q ∧ q < 1248 * 1248 :=
  absurd hp (by norm_num)
private theorem exists_1249 (hp : Nat.Prime (1249 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1249 ∣ p + 1 ∧ 1249 ∣ q + 1 ∧ p < q ∧ q < 1249 * 1249 :=
  absurd hp (by norm_num)
private theorem exists_1250 (hp : Nat.Prime (1250 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1250 ∣ p + 1 ∧ 1250 ∣ q + 1 ∧ p < q ∧ q < 1250 * 1250 :=
  ⟨1249, 4999, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1251 (hp : Nat.Prime (1251 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1251 ∣ p + 1 ∧ 1251 ∣ q + 1 ∧ p < q ∧ q < 1251 * 1251 :=
  absurd hp (by norm_num)
private theorem exists_1252 (hp : Nat.Prime (1252 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1252 ∣ p + 1 ∧ 1252 ∣ q + 1 ∧ p < q ∧ q < 1252 * 1252 :=
  absurd hp (by norm_num)
private theorem exists_1253 (hp : Nat.Prime (1253 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1253 ∣ p + 1 ∧ 1253 ∣ q + 1 ∧ p < q ∧ q < 1253 * 1253 :=
  absurd hp (by norm_num)
private theorem exists_1254 (hp : Nat.Prime (1254 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1254 ∣ p + 1 ∧ 1254 ∣ q + 1 ∧ p < q ∧ q < 1254 * 1254 :=
  absurd hp (by norm_num)
private theorem exists_1255 (hp : Nat.Prime (1255 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1255 ∣ p + 1 ∧ 1255 ∣ q + 1 ∧ p < q ∧ q < 1255 * 1255 :=
  absurd hp (by norm_num)
private theorem exists_1256 (hp : Nat.Prime (1256 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1256 ∣ p + 1 ∧ 1256 ∣ q + 1 ∧ p < q ∧ q < 1256 * 1256 :=
  absurd hp (by norm_num)
private theorem exists_1257 (hp : Nat.Prime (1257 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1257 ∣ p + 1 ∧ 1257 ∣ q + 1 ∧ p < q ∧ q < 1257 * 1257 :=
  absurd hp (by norm_num)
private theorem exists_1258 (hp : Nat.Prime (1258 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1258 ∣ p + 1 ∧ 1258 ∣ q + 1 ∧ p < q ∧ q < 1258 * 1258 :=
  absurd hp (by norm_num)
private theorem exists_1259 (hp : Nat.Prime (1259 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1259 ∣ p + 1 ∧ 1259 ∣ q + 1 ∧ p < q ∧ q < 1259 * 1259 :=
  absurd hp (by norm_num)
private theorem exists_1260 (hp : Nat.Prime (1260 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1260 ∣ p + 1 ∧ 1260 ∣ q + 1 ∧ p < q ∧ q < 1260 * 1260 :=
  ⟨1259, 3779, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1261 (hp : Nat.Prime (1261 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1261 ∣ p + 1 ∧ 1261 ∣ q + 1 ∧ p < q ∧ q < 1261 * 1261 :=
  absurd hp (by norm_num)
private theorem exists_1262 (hp : Nat.Prime (1262 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1262 ∣ p + 1 ∧ 1262 ∣ q + 1 ∧ p < q ∧ q < 1262 * 1262 :=
  absurd hp (by norm_num)
private theorem exists_1263 (hp : Nat.Prime (1263 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1263 ∣ p + 1 ∧ 1263 ∣ q + 1 ∧ p < q ∧ q < 1263 * 1263 :=
  absurd hp (by norm_num)
private theorem exists_1264 (hp : Nat.Prime (1264 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1264 ∣ p + 1 ∧ 1264 ∣ q + 1 ∧ p < q ∧ q < 1264 * 1264 :=
  absurd hp (by norm_num)
private theorem exists_1265 (hp : Nat.Prime (1265 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1265 ∣ p + 1 ∧ 1265 ∣ q + 1 ∧ p < q ∧ q < 1265 * 1265 :=
  absurd hp (by norm_num)
private theorem exists_1266 (hp : Nat.Prime (1266 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1266 ∣ p + 1 ∧ 1266 ∣ q + 1 ∧ p < q ∧ q < 1266 * 1266 :=
  absurd hp (by norm_num)
private theorem exists_1267 (hp : Nat.Prime (1267 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1267 ∣ p + 1 ∧ 1267 ∣ q + 1 ∧ p < q ∧ q < 1267 * 1267 :=
  absurd hp (by norm_num)
private theorem exists_1268 (hp : Nat.Prime (1268 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1268 ∣ p + 1 ∧ 1268 ∣ q + 1 ∧ p < q ∧ q < 1268 * 1268 :=
  absurd hp (by norm_num)
private theorem exists_1269 (hp : Nat.Prime (1269 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1269 ∣ p + 1 ∧ 1269 ∣ q + 1 ∧ p < q ∧ q < 1269 * 1269 :=
  absurd hp (by norm_num)
private theorem exists_1270 (hp : Nat.Prime (1270 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1270 ∣ p + 1 ∧ 1270 ∣ q + 1 ∧ p < q ∧ q < 1270 * 1270 :=
  absurd hp (by norm_num)
private theorem exists_1271 (hp : Nat.Prime (1271 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1271 ∣ p + 1 ∧ 1271 ∣ q + 1 ∧ p < q ∧ q < 1271 * 1271 :=
  absurd hp (by norm_num)
private theorem exists_1272 (hp : Nat.Prime (1272 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1272 ∣ p + 1 ∧ 1272 ∣ q + 1 ∧ p < q ∧ q < 1272 * 1272 :=
  absurd hp (by norm_num)
private theorem exists_1273 (hp : Nat.Prime (1273 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1273 ∣ p + 1 ∧ 1273 ∣ q + 1 ∧ p < q ∧ q < 1273 * 1273 :=
  absurd hp (by norm_num)
private theorem exists_1274 (hp : Nat.Prime (1274 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1274 ∣ p + 1 ∧ 1274 ∣ q + 1 ∧ p < q ∧ q < 1274 * 1274 :=
  absurd hp (by norm_num)
private theorem exists_1275 (hp : Nat.Prime (1275 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1275 ∣ p + 1 ∧ 1275 ∣ q + 1 ∧ p < q ∧ q < 1275 * 1275 :=
  absurd hp (by norm_num)
private theorem exists_1276 (hp : Nat.Prime (1276 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1276 ∣ p + 1 ∧ 1276 ∣ q + 1 ∧ p < q ∧ q < 1276 * 1276 :=
  absurd hp (by norm_num)
private theorem exists_1277 (hp : Nat.Prime (1277 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1277 ∣ p + 1 ∧ 1277 ∣ q + 1 ∧ p < q ∧ q < 1277 * 1277 :=
  absurd hp (by norm_num)
private theorem exists_1278 (hp : Nat.Prime (1278 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1278 ∣ p + 1 ∧ 1278 ∣ q + 1 ∧ p < q ∧ q < 1278 * 1278 :=
  ⟨1277, 3833, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1279 (hp : Nat.Prime (1279 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1279 ∣ p + 1 ∧ 1279 ∣ q + 1 ∧ p < q ∧ q < 1279 * 1279 :=
  absurd hp (by norm_num)
private theorem exists_1280 (hp : Nat.Prime (1280 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1280 ∣ p + 1 ∧ 1280 ∣ q + 1 ∧ p < q ∧ q < 1280 * 1280 :=
  ⟨1279, 5119, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1281 (hp : Nat.Prime (1281 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1281 ∣ p + 1 ∧ 1281 ∣ q + 1 ∧ p < q ∧ q < 1281 * 1281 :=
  absurd hp (by norm_num)
private theorem exists_1282 (hp : Nat.Prime (1282 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1282 ∣ p + 1 ∧ 1282 ∣ q + 1 ∧ p < q ∧ q < 1282 * 1282 :=
  absurd hp (by norm_num)
private theorem exists_1283 (hp : Nat.Prime (1283 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1283 ∣ p + 1 ∧ 1283 ∣ q + 1 ∧ p < q ∧ q < 1283 * 1283 :=
  absurd hp (by norm_num)
private theorem exists_1284 (hp : Nat.Prime (1284 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1284 ∣ p + 1 ∧ 1284 ∣ q + 1 ∧ p < q ∧ q < 1284 * 1284 :=
  ⟨1283, 3851, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1285 (hp : Nat.Prime (1285 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1285 ∣ p + 1 ∧ 1285 ∣ q + 1 ∧ p < q ∧ q < 1285 * 1285 :=
  absurd hp (by norm_num)
private theorem exists_1286 (hp : Nat.Prime (1286 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1286 ∣ p + 1 ∧ 1286 ∣ q + 1 ∧ p < q ∧ q < 1286 * 1286 :=
  absurd hp (by norm_num)
private theorem exists_1287 (hp : Nat.Prime (1287 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1287 ∣ p + 1 ∧ 1287 ∣ q + 1 ∧ p < q ∧ q < 1287 * 1287 :=
  absurd hp (by norm_num)
private theorem exists_1288 (hp : Nat.Prime (1288 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1288 ∣ p + 1 ∧ 1288 ∣ q + 1 ∧ p < q ∧ q < 1288 * 1288 :=
  absurd hp (by norm_num)
private theorem exists_1289 (hp : Nat.Prime (1289 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1289 ∣ p + 1 ∧ 1289 ∣ q + 1 ∧ p < q ∧ q < 1289 * 1289 :=
  absurd hp (by norm_num)
private theorem exists_1290 (hp : Nat.Prime (1290 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1290 ∣ p + 1 ∧ 1290 ∣ q + 1 ∧ p < q ∧ q < 1290 * 1290 :=
  ⟨1289, 2579, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1291 (hp : Nat.Prime (1291 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1291 ∣ p + 1 ∧ 1291 ∣ q + 1 ∧ p < q ∧ q < 1291 * 1291 :=
  absurd hp (by norm_num)
private theorem exists_1292 (hp : Nat.Prime (1292 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1292 ∣ p + 1 ∧ 1292 ∣ q + 1 ∧ p < q ∧ q < 1292 * 1292 :=
  ⟨1291, 5167, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1293 (hp : Nat.Prime (1293 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1293 ∣ p + 1 ∧ 1293 ∣ q + 1 ∧ p < q ∧ q < 1293 * 1293 :=
  absurd hp (by norm_num)
private theorem exists_1294 (hp : Nat.Prime (1294 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1294 ∣ p + 1 ∧ 1294 ∣ q + 1 ∧ p < q ∧ q < 1294 * 1294 :=
  absurd hp (by norm_num)
private theorem exists_1295 (hp : Nat.Prime (1295 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1295 ∣ p + 1 ∧ 1295 ∣ q + 1 ∧ p < q ∧ q < 1295 * 1295 :=
  absurd hp (by norm_num)
private theorem exists_1296 (hp : Nat.Prime (1296 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1296 ∣ p + 1 ∧ 1296 ∣ q + 1 ∧ p < q ∧ q < 1296 * 1296 :=
  absurd hp (by norm_num)
private theorem exists_1297 (hp : Nat.Prime (1297 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1297 ∣ p + 1 ∧ 1297 ∣ q + 1 ∧ p < q ∧ q < 1297 * 1297 :=
  absurd hp (by norm_num)
private theorem exists_1298 (hp : Nat.Prime (1298 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1298 ∣ p + 1 ∧ 1298 ∣ q + 1 ∧ p < q ∧ q < 1298 * 1298 :=
  ⟨1297, 11681, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1299 (hp : Nat.Prime (1299 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1299 ∣ p + 1 ∧ 1299 ∣ q + 1 ∧ p < q ∧ q < 1299 * 1299 :=
  absurd hp (by norm_num)
private theorem exists_1300 (hp : Nat.Prime (1300 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1300 ∣ p + 1 ∧ 1300 ∣ q + 1 ∧ p < q ∧ q < 1300 * 1300 :=
  absurd hp (by norm_num)
private theorem exists_1301 (hp : Nat.Prime (1301 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1301 ∣ p + 1 ∧ 1301 ∣ q + 1 ∧ p < q ∧ q < 1301 * 1301 :=
  absurd hp (by norm_num)
private theorem exists_block_1152_1171 (n : ℕ) (hlo : 1152 ≤ n) (hhi : n ≤ 1171) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1152 hp
  · exact exists_1153 hp
  · exact exists_1154 hp
  · exact exists_1155 hp
  · exact exists_1156 hp
  · exact exists_1157 hp
  · exact exists_1158 hp
  · exact exists_1159 hp
  · exact exists_1160 hp
  · exact exists_1161 hp
  · exact exists_1162 hp
  · exact exists_1163 hp
  · exact exists_1164 hp
  · exact exists_1165 hp
  · exact exists_1166 hp
  · exact exists_1167 hp
  · exact exists_1168 hp
  · exact exists_1169 hp
  · exact exists_1170 hp
  · exact exists_1171 hp
private theorem exists_block_1172_1191 (n : ℕ) (hlo : 1172 ≤ n) (hhi : n ≤ 1191) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1172 hp
  · exact exists_1173 hp
  · exact exists_1174 hp
  · exact exists_1175 hp
  · exact exists_1176 hp
  · exact exists_1177 hp
  · exact exists_1178 hp
  · exact exists_1179 hp
  · exact exists_1180 hp
  · exact exists_1181 hp
  · exact exists_1182 hp
  · exact exists_1183 hp
  · exact exists_1184 hp
  · exact exists_1185 hp
  · exact exists_1186 hp
  · exact exists_1187 hp
  · exact exists_1188 hp
  · exact exists_1189 hp
  · exact exists_1190 hp
  · exact exists_1191 hp
private theorem exists_block_1192_1211 (n : ℕ) (hlo : 1192 ≤ n) (hhi : n ≤ 1211) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1192 hp
  · exact exists_1193 hp
  · exact exists_1194 hp
  · exact exists_1195 hp
  · exact exists_1196 hp
  · exact exists_1197 hp
  · exact exists_1198 hp
  · exact exists_1199 hp
  · exact exists_1200 hp
  · exact exists_1201 hp
  · exact exists_1202 hp
  · exact exists_1203 hp
  · exact exists_1204 hp
  · exact exists_1205 hp
  · exact exists_1206 hp
  · exact exists_1207 hp
  · exact exists_1208 hp
  · exact exists_1209 hp
  · exact exists_1210 hp
  · exact exists_1211 hp
private theorem exists_block_1212_1231 (n : ℕ) (hlo : 1212 ≤ n) (hhi : n ≤ 1231) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1212 hp
  · exact exists_1213 hp
  · exact exists_1214 hp
  · exact exists_1215 hp
  · exact exists_1216 hp
  · exact exists_1217 hp
  · exact exists_1218 hp
  · exact exists_1219 hp
  · exact exists_1220 hp
  · exact exists_1221 hp
  · exact exists_1222 hp
  · exact exists_1223 hp
  · exact exists_1224 hp
  · exact exists_1225 hp
  · exact exists_1226 hp
  · exact exists_1227 hp
  · exact exists_1228 hp
  · exact exists_1229 hp
  · exact exists_1230 hp
  · exact exists_1231 hp
private theorem exists_block_1232_1251 (n : ℕ) (hlo : 1232 ≤ n) (hhi : n ≤ 1251) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1232 hp
  · exact exists_1233 hp
  · exact exists_1234 hp
  · exact exists_1235 hp
  · exact exists_1236 hp
  · exact exists_1237 hp
  · exact exists_1238 hp
  · exact exists_1239 hp
  · exact exists_1240 hp
  · exact exists_1241 hp
  · exact exists_1242 hp
  · exact exists_1243 hp
  · exact exists_1244 hp
  · exact exists_1245 hp
  · exact exists_1246 hp
  · exact exists_1247 hp
  · exact exists_1248 hp
  · exact exists_1249 hp
  · exact exists_1250 hp
  · exact exists_1251 hp
private theorem exists_block_1252_1271 (n : ℕ) (hlo : 1252 ≤ n) (hhi : n ≤ 1271) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1252 hp
  · exact exists_1253 hp
  · exact exists_1254 hp
  · exact exists_1255 hp
  · exact exists_1256 hp
  · exact exists_1257 hp
  · exact exists_1258 hp
  · exact exists_1259 hp
  · exact exists_1260 hp
  · exact exists_1261 hp
  · exact exists_1262 hp
  · exact exists_1263 hp
  · exact exists_1264 hp
  · exact exists_1265 hp
  · exact exists_1266 hp
  · exact exists_1267 hp
  · exact exists_1268 hp
  · exact exists_1269 hp
  · exact exists_1270 hp
  · exact exists_1271 hp
private theorem exists_block_1272_1291 (n : ℕ) (hlo : 1272 ≤ n) (hhi : n ≤ 1291) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1272 hp
  · exact exists_1273 hp
  · exact exists_1274 hp
  · exact exists_1275 hp
  · exact exists_1276 hp
  · exact exists_1277 hp
  · exact exists_1278 hp
  · exact exists_1279 hp
  · exact exists_1280 hp
  · exact exists_1281 hp
  · exact exists_1282 hp
  · exact exists_1283 hp
  · exact exists_1284 hp
  · exact exists_1285 hp
  · exact exists_1286 hp
  · exact exists_1287 hp
  · exact exists_1288 hp
  · exact exists_1289 hp
  · exact exists_1290 hp
  · exact exists_1291 hp
private theorem exists_block_1292_1301 (n : ℕ) (hlo : 1292 ≤ n) (hhi : n ≤ 1301) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1292 hp
  · exact exists_1293 hp
  · exact exists_1294 hp
  · exact exists_1295 hp
  · exact exists_1296 hp
  · exact exists_1297 hp
  · exact exists_1298 hp
  · exact exists_1299 hp
  · exact exists_1300 hp
  · exact exists_1301 hp

private theorem exists_of_range (n : ℕ) (hn : 1151 < n) (hN : n ≤ 1301) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  rcases Nat.lt_or_ge n 1172 with h1172 | h1172
  · exact exists_block_1152_1171 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1172) hp
  rcases Nat.lt_or_ge n 1192 with h1192 | h1192
  · exact exists_block_1172_1191 n h1172 (Nat.lt_succ_iff.mp h1192) hp
  rcases Nat.lt_or_ge n 1212 with h1212 | h1212
  · exact exists_block_1192_1211 n h1192 (Nat.lt_succ_iff.mp h1212) hp
  rcases Nat.lt_or_ge n 1232 with h1232 | h1232
  · exact exists_block_1212_1231 n h1212 (Nat.lt_succ_iff.mp h1232) hp
  rcases Nat.lt_or_ge n 1252 with h1252 | h1252
  · exact exists_block_1232_1251 n h1232 (Nat.lt_succ_iff.mp h1252) hp
  rcases Nat.lt_or_ge n 1272 with h1272 | h1272
  · exact exists_block_1252_1271 n h1252 (Nat.lt_succ_iff.mp h1272) hp
  rcases Nat.lt_or_ge n 1292 with h1292 | h1292
  · exact exists_block_1272_1291 n h1272 (Nat.lt_succ_iff.mp h1292) hp
  exact exists_block_1292_1301 n h1292 hN hp

def H1 : Prop :=
  ∀ n : ℕ, 1151 < n → n ≤ 1301 → Nat.Prime (n - 1) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n

def H2 : Prop :=
  ∀ n : ℕ, 1301 < n → Nat.Prime (n - 1) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n

theorem H1_holds : H1 := by
  intro n hn hN hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 n hl hp
  rcases Nat.lt_or_ge 1301 n with h | h
  · exact h2 n h hp
  · exact h1 n hl h hp

end OMA.R_oeis_a196660_R1_H2_R2_H3_R1_H2_R1
